import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2102202402803004)) (.fork (leaf 0x13224444809) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd212423809) (leaf 0x101dfc260)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc7d8830e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13666527e)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da394668c5)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11862926c)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x128820)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x14785e)) (leaf 0x1ee3cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xee1cc1b833)) (.fork (leaf 0x16625c49883) (leaf 0x2b5))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10d613424)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd7da8248)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x142e7e284)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb7d68236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13b8c6)) (leaf 0x2023846e8d1))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12c8a8)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x161ebc296)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 121 [123, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 50 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xda1341680d)) (.fork (leaf 0x15e27c4788b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x107607262)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x122814)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13b66f4dc)) (leaf 0x1f63bc768eb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3cc738e3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x139842)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xeb5cf252)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15aeae292)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xea1cc32863)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x14968b514)) (leaf 0x1fe3bc758af)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc0d7a2f2)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12fe5827a)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef3dc)) (leaf 0x1da3446684d)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1696cb594)) (leaf 0x2023fc7d8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 52 7 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14620c11803)) (.fork (leaf 0x19a2444688b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x103e003fe)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xcbd9031e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1386694d0)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63ac6d8cb)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11c63126e)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe75c738c)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1566a5290)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xba16c2684b)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x110619268)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x146685286)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbcd722e2)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12be50278)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xf75e725a)) (leaf 0x1ba3346584d)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x1656c3298)) (leaf 0x1f63cc758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 47 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xda19416825)) (.fork (leaf 0x1a224447889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10a60d418)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x123896)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13f677282)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x11a804)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a8c4)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x12b826)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15e6b5568)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3545a895)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11562326a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe25bd24e)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x14d69328a)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc4581300)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x16fed829e)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 44 7 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19226444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x102dfe3fa)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc9d8c240)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1376674cc)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee39c6b8c7)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a62d26e)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe65c5388)) (leaf 0x388390660c818a30842044)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x153ea028e)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xda19426845)) (.fork (leaf 0x16a25449815) (leaf 0x2bd))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10e615428)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd9dac248)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x145683286)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb9d6c236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x129e4c276)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xf55e3258)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x14c868)) (leaf 0x1fe3ec798eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 46 6 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xba1540e815)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10960b414)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xd1d9c244)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1418d2)) (leaf 0x1f63bc7586b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb1d5c2b6)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12263d272)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xed5d3254)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15d6b3294)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2023f44087d)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x10d1bf)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14be9028a)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc2d7e23c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13e84c)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xfcdf225c)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x16c6d129c)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 49 4 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15222414809)) (.fork (leaf 0x15e2444788b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105e04262)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xcdd94242)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13a66d4d8)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c728e3)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11e635270)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe95cb252)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x149862)) (leaf 0x1f23d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xba16c2a853)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11161b268)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x148689288)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x11d88a)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12de54278)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xf95eb25a)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14d86a)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 52 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16228448889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10c611266)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd5da4246)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x141e7c284)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb5d64234)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x125e44274)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf15db256)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14b8e6)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3ac578ab)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x116e2626c)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe35bf37c)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14f69728c)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc658523e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xffdf83ee)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x172ede2a0)) (leaf 0x6b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 42 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2402803004003004)) (.fork (leaf 0x19224444809) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x120810)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xd619431823) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be35c678c7)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13783e)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe5dc4250)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x152e9e28e)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x20230440841)) (.fork (leaf 0x16a2644a893) (leaf 0x2b9))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd8daa248)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x143856)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb8d6a236)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x128e4a276)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf45e1258)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1626bd296)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 46 4 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 34 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x108e0a264)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xd0d9a244)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xea19422825) (leaf 0x13be704de)) (leaf 0x1f63b4758cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xb0d5a2b2)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12163b272)) (leaf 0x3b83f0700dd1b43304e05c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12a8a4)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14a864)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023c440871)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x149e8c516)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x130e5a27a)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xfbdf03de)) (leaf 0x1da3746684d)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x14e8ec)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x12222408809)) (.fork (leaf 0x11718d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1318b2)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x121892)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1408d0)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc6a8d3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea15429815) (leaf 0x1388c0)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x129822)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1576a7290)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xf61ac2d84b)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x110e1a268)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdc5b1360)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x144858)) (leaf 0x1181ed)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xbdd742e6)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12ce52278)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xf85e925a)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x165ec4298)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 5 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 43 0 (by decide))⟩,(bitC h 53 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xde19c17827)) (.fork (leaf 0x16224446889) (leaf 0x15787e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x10ae0e41a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd4da2246)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1428d4)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb4d62234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x125643274)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf05d9256)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x15eeb656a)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3945a8a5)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13683c)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe2dbe37a)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14685c)) (leaf 0x1f63dc7a8f3)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11f80e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x133e604be)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xff5f73ec)) (leaf 0x1a233c6588f)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x150870)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x11620c05803)) (.fork (leaf 0x11e23445883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1035ff3fc)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xcad8e240)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3ac668cb)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11b62f26e)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xe6dc638a)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x148860)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44a815) (leaf 0x63e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1348b8)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x145e84286)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0xbbd702de)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13c848)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x12d82a)) (leaf 0x19a32c6284d)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x164ec2298)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(finish h)⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13e25c0f817)) (.fork (leaf 0x14224447889) (leaf 0x15687c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x109e0c416)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd2d9e33a)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13e675282)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12363f272)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee5d53a8)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15deb4566)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2bc4f88f)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe214427811) (leaf 0x114e2226a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x12781e)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14ce9228a)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc357f2fc)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x132e5e27c)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x14f8ee)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 44 6 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19e27c4888f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x106605262)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xced96242)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13ae6e4da)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc728e3)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11f637270)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea5cd252)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x159eac292)) (leaf 0x1fa3d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xf61cc2d853)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x111e1c268)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12689c)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x148e8a512)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xbfd782ee)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13d8ca)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xfadee25c)) (leaf 0x1ba3446684d)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x168eca29a)) (leaf 0x2023f4768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 52 6 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a22c448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10ce12422)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x124818)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14267d284)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb6d66234)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x126e46274)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf25dd256)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1616bb296)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3cc5a8b3)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11762744c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe45c124e)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x15069928c)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc758723e)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xce19431843) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x130830)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x173ee02a0)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x610a212422843084)) (.fork (leaf 0x15224444809) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc8589310)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x136e6627e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3946a8c5)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe615429843) (leaf 0x118e2a26c)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1288a0)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1478de)) (leaf 0x1ee3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xf61cc1d833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10de14266)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd85a9248)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb8569236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x128649276)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf3de0258)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x161ebc576)) (leaf 0x1fa3ec798eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19e27c4788b) (leaf 0x15587a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x132834)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x122894)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13be70280)) (leaf 0x1da3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63cc758e3)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1398c2)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12a824)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15b6af292)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xee1cc33863)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11361f26a)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x149e8c288)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc157b2f4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13065927a)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xfbdf025c)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14e86c)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18620c21803)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x153876))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x131832)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x121812)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x140850)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x138840)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe7dc838e)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x156ea6290)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xbe16c2784b)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x110619430)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x146685508)) (leaf 0x3d83f0780ed1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xbd5732e4)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12c651278)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf7de825a)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x1656c3584)) (leaf 0x1f63cc7587b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 42 7 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 51 6 (by decide))⟩,(up h 125 [121, 117, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7e0dc17827)) (.fork (leaf 0x14224446889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x10ae0e264)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd45a1246)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x142854)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb4561234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x124e42274)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12b8a6)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15eeb6294)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c4f897)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x115623444)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe2dbe24e)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14d693524)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc4d82302)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x133e6027c)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xff5f725e)) (leaf 0x1de344678cb)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1706d929e)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 44 7 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1922a444809) (leaf 0x152874))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1035ff260)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xca58d240)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c668cb)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11ae2e26e)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe6dc6250)) (leaf 0x10e1c5)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1546a128e)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x134838)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12581a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x145683504)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xba56d236)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12a64d276)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xf5de4258)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14c8e8)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x12223c46889) (leaf 0x185703604))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x109e0c264)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xd259d338)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13de74282)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122e3e272)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xeddd4254)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15deb4294)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023fc4087f)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x114621440)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe0dba24c)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14c69128a)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13e8cc)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x12f82e)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x16ced229c)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 44 5 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19222424809)) (.fork (leaf 0x15e27c4888f) (leaf 0x154878))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x105e04406)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xce595242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13ae6e280)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da3ac728e3)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xb215422815) (leaf 0x11ee36270)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe9dcc252)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x1498e2)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xea1cc2a853)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11161b434)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdd5b324a)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbf57723a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13d84a)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x12e8ac)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x1686c929a)) (leaf 0x2023f47d8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 52 5 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1a228448889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10ce12266)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd65a5348)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x141e7c4f6)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb6565234)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x126645274)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf1ddc256)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x160eba296)) (leaf 0x1ee3cc6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63ac5d8ab)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11762726c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14fe9828c)) (leaf 0x1ea3cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc6d8623e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1736df2a0)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 1 6 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x640a813024043084)) (.fork (leaf 0x15226444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x102dfe260)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x120890)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13766727e)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de39c678c7)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1378be)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe65c5250)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x15369f28e)) (leaf 0x1e638c698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2bb))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x10e615266)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd95ab248)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x144e82286)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb956b236)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12964b276)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xf4de2258)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1626bd578)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 50 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x420740c815)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10960b264)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xd159b244)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x141852)) (leaf 0x1de3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xb155b2b4)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121e3c272)) (leaf 0x10e1dd))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xecdd2254)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14a8e4)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x2023e440879)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x113e2043e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xe05b924c)) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1458da)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13165b27a)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xfc5f13e0)) (leaf 0x1ba3344684d)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x16bed029c)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 0 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 13 6 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 53 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1322240c809)) (.fork (leaf 0x13e2444788b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105603262)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13a66d280)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11de34270)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1298a2)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x157ea8290)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c2884f)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x110e1a432)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdcdb224a)) (leaf 0x10e1bd)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x1448d8)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11d80a)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d653278)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xf8dea25a)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x165ec4586)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 51 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xee19c1b827)) (.fork (leaf 0x1a224446889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1338b6)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd55a3246)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14167b284)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb5563234)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x125643484)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf0dda256)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x14b866)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de39c578a7)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1368bc)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe35bf24e)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1468dc)) (leaf 0x1ee3d4798e3)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11f88e)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13466127c)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x18e19c23843) (leaf 0xffdf825e)) (leaf 0x1be3446784f)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1508f0)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [122, 123, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x12620c09803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x103e00260)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13866927e)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3ac678cb)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xba15429845) (leaf 0x11be3026e)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe75c7250)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1488e0)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xa213c2684b)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdbdb024a)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x145e84506)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0xbc5712e0)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13c8c8)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x12d8aa)) (leaf 0x1da374668cb)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x164ec2582)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 51 5 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14227c1081f)) (.fork (leaf 0x16224447889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10a60d264)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x123816)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13ee76282)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb355f2bc)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a844)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xeedd63aa)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x15e6b5294)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de33c5788f)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x114e22442)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12789e)) (leaf 0x2023045e8b9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14ce92522)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc3d802fe)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13365f27c)) (leaf 0x1da394628a5))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xfedf625e)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16f6d729e)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 44 6 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xba1340e80d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x106e06262)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xcf597242)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13b66f280)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1de3ac738e3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11fe38270)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeadce252)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x15a6ad292)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x20238440861)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x111e1c436)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdedb624c)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x14968b288)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc05792f0)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12f65727a)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xfb5ef25c)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x1696cb29a)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 52 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b3))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10d613266)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x124898)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14267d4f8)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x11b806)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13b846)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12c828)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1616bb574)) (leaf 0x1ee39c6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba354668c5)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x117e2826c)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xe45c1380)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x150e9a28c)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc758730c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13f84e)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1308b0)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x151872)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 50 5 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147470a4e1b8bfa221c3004e198f4a1ea41534e178dc21b8c6a64e158c1a181c6a84e138b8e1d6c2fc4e11861a383e1e183a09c1b1aa4358880a9c170f143f94e018cda3802704c69b0d2a202a703c2df0592381614382891a95380e698864b1c0319c46a84dff8fea37846f28dfd8432352a6fdc7f3078601bc0b84df9896e1b8c2534df789da21dc2734df5889a1fb404b8df3816602d46a74df18f661e941d44def8afe1c4437a4ded8c3e188c6a64deb8fe605ec41b81769bd301bc3f94de79b0201bc1e481709a631fdc3238d310c9537963fa87ed1bc20b9c6a581db0471378e13f827b1a9537863f682e71bbf01840474ddd896e1fcc6edc3c30ff9366610d8d989bb31fb41738065011d375e14282831a95375613082671a9d374e61e8c4c9adf35bc5564dd19ade2aaa6e7cd6f155137366b78aa69b9735bc5524d8d9b1a272a6e4cd8d1391371e6c689c69b8b36344e24dc39b1a270a6b9cd73137937066b989ba9b7f35cc4dc4dbd9ae626da6ddcd73136935de6bb89a09b7335dc4cf4db79aee26726dacd77133536ce6bb89989afb35f44a34db19afa25126d7cd7d128536b66be89409b1336244944d839b0624626d5cd83122d36166c2890a9af336144844d7591f635d46bc88ec9b5335d44744da78fce16226d2c7eb0975368e3f384129b431f940334d9f83d6161c3fd4d9d8ffa1ee46cdc59b0e05366616c82c89b2f13b443784ea9b2b11cc3ea854c9b2712d42754d91892e12644054d8f81521fba6b7caa11ab22a8a6b8c06100b535fe37286e71a9935ee22a87f89aef26546ab89969ae726c44d98d8189721fcc07387fc9b0f273408689ce9b1b26fc6af89c099c7252c6718d8b1afa25f46c68939128e255c671897f12ba259a6c6c96f12da24bc416893099c7338c6c68d7d1292362c49d8d87125a360c48f8d811ae635dc6bd8d7f1ae235bc6258c49115d35be6b788bc9ae335c44654d7f9afe23526bdcd7b11c535de6bb88f29ae735cc4814d819b0224426c6c94b12b5338e4ae896a9aeb35d446b8d5311b135d66ba88da9afb24f46ae893e9b1736246c3892a9b1336246c58d7d1af235d447e88ff11ee23ac47688e711b6338c46c4d8b9b0a24326c4cd831235361e6c38d851b02243a6c3cd83123936164828d5b120d360e4898d55122936066b98d7d120135ce6bb8d7311e135de6bd8d7711c135ee6bf8d7b11a535fe6bf8d811892311c4564d819ade22ea6bfcd71119135f66b98d7911dd35ce6bb8d7311bd35de6bd8d7711a135ee6bd8d7d188e31144554d7d9ade22e26bdcd71118d35e66b98d7511b935ce6bb8d73119d35de6bb8d79188a310c4544d799ade22da6bbcd71118935d66b988cd1aea35dc6208c3f114935de6b788b29aeb35c44604d739ae635d46218c41114d35d66b788b49ae7230c6b8c7e9117d35be3f288b09adb0024435800a9ad70024434800a9ad30024433800a9acf0024432800a9acb002442f800a9ac70024422800a9ac3001440d80069abf001440c80069abb001440b80069ab7001440a80069ab3000440980029aaf000440880029aab000440780029aa7000440680029aa31fac3f388069a9f1fa43f288049a9b1f9c3f588029a971f943f488009a931f840054d478fba002a6a2c7db0015350e3b9800a9a831dc40054d3f8ede002a69ec76d001534ee3b5800a9a731b0c0054d378d82002a69ac5a9000d34ce2d380069a6316940034d2f8b46001a696c5a1000d34ae2cf80069a5315c40014d278ade002a692c56d0015348e26780069a4313340034d1f8996001a68ec4c9000d346e26380069a3313140034d178986001a68ac4c1000d344e25f80069a2312940014d0f8946000a686c4a10005342e23380069a1311940034d0788c6001a682c461000d340e22f80069a0311740034cff88b6001a67ec459000d33ee22b800699f311040014cf7887a001a67ac43b000d33ce21c800699e310dc0034cef886a001a676c433000d33ae218800699d310bc0034ce7885a001a672c42b000d338e206800299c3001c205800499bf001c204800499bb001c203800499b7001c202800499b3001c201800499af001c200800499ab000c1ff800099a7000c1fe800099a3000c1fd8000999f000c1fc8000999b000c1fb80009997000c1fa800099930fc40044cc787da0022662c3d70011330e1ea800899830f4c0044cbf87a2002265ec3cf001132ee1e6800899730bdc0044cb78416001265ac209000932ce1038004996308140024caf84060012656c201000932ae0ff8004995307f40024ca783f60012652c1d10001328e0e78000994307340004c9f8396000264ec1c90011326e0e38008993303dc0024c9781ea001264ac0f30009324e0788004992303bc0024c8f81da0012646c0eb0009322e0748004991302140024c8781060012642c0810009320e03f8004990301f40024c7f80f6001263ec079000931ee03b800498f301d40024c7780e6001263ac059000131ce02a800498e3014c0024c6f80a20012636c04f000931ae026800498d3012c0024c6780920012632c0230001318e0028021000d3186002801f000d317e002801d000d3176002801b000d316e0028019000d31660028017000d315e00080150005315600080130005314e000801100053146000800f0005313e000800d0005) (q (ReplayFast.packedGroup 6 0x1ffa7d3c78d0ffd3e9605387ee9f470e8c3ff4fa189121fba711ce230ff13e7e6aa84429f3b12343f74f9b89061fba7ccc4850fdd3cde24387ee9b0735b41f94db79b6e360c4c5898d130626044ae87ed017625b44b9896112963cda6c1cd8312ba25844a58f369f2f06f40d14f9596aa3abc5ab4f93844a08ac6a54f9185ca1a641654e399c721fea7c7c3051a9538f66398c6b1c793e3605587ee9f1731c46a74f898eba3e1e39f888d0e6d3cce79988f89cbb39746084f859cba303a6c1cd8312f13cae79589249e473c8c4994f838fea00cc639823a9f03086c10f87630e6d3dfe3fb85810d46191a7bec5ed0fe93dee1c7838110113de63fb82df05ca1fd47bbc5810c9d3dd6589826916293dce5aa867316ad32be3fa8239195e08ea7b8c4fb02a635447b7cd611a9d3db65438f4515093dae52d8a37147d3da6589860f16293d9e3ff87270e521e327b2c23d0fe93d8e04787ec9ec31d9c1c587fc9ebf039419e4f5d8fea090440f823c9eb7079c3fb4f598fe605e4793833d18f63b5a70dc6011c360cec2ce87f89eaf0f940d14f558f3e1e6c4054f53888e11243fb87ed05ba023a7a8c2cd10a20b1a7a7c7631db21cda7a6c66f0cd6202a7a5c6210c4a383e70787fe9e931fb404b881f01253d1e1c6810106c53d160e087f29e8706a40cd4f4182c605846a54f3f8eba389279ec2b10ce61fda79dc4dd09be353279cc7fb06020da41944ce386721ff26d8cd53081d35f626c84d31a9935de3f8851910ea14526b9c4ab0a21363631586271a9935d6589826f16293cd679a8d751b1a35cc6dc89af1aee35f44a58db112a625744b24d7d92ba35f44b3897b19c6264a6bacd8713b13cd64ed89e89b0b361c4eb4db99b7236146c1897b1e6a35f44b44d859322360c4bb896d12de263c4c1882f1301360e79a895d12c93cde6d7894e9e6b36bc6d889549b5f36bc79a8f371b0636147998d749e6f3cac4934f359e4624d2799c8f5085223da6b1ca931ac62a52798cacd1ac22b3a6c4cadb1b122b6c10f8adc9b131fd42d98adc9ce339c43f78b8105ea2e0a738cb811ce22e0a797cf2f1b121fec5f2875117c53cbe3fa8be306f62f926c4cbe31d7e2f9272ece5d181a3b846054e5d8ff639746068eef1815397672e87fe9e5b30b46b58c2e9b1730d46b68c369afb36c44ac8d7d1e46362c49c4db19b623cb47958d889e5b3c8c49b4f2b92421fc44918e2f0fd93ca63fc8abf0b3a2b02793c1710fe53c963fd82f91c593c8e4978e3312613c866a88f1f9aba353a78ec6a10d3e202a78dc73f111e1ce278cc5170fe13c5e3098d509e173b8c7854f158ff615fc37d8d2d1a6a17ea789cd811c6605c2788c5af0e961cf2787c2770c1e1fd2786ce251a993c2e2e085c705913c263f887a50a253c1e3f88cf71aa2346468f85129e0b139c77d8cf71aa13c0e3fd86f711061be2685c7ef1a02342c2424f019df2147c7234eff8c8a1fda77ec50f0fe13bee2718d1309cd3be629185271c293bde13c82731a9d369627184e71b02344c6d24ef58ffe1e2c44a87929de705ec3f94ef18e7221e43a04eef876a3b843fd4eed874e1ffa775c55f09053ba63ff87b90db21e2a773c10b06de04c2772c6d10da63532771c5af05be1fd2770c7b10fe13b7e1f482ca9dbb154c3f6803501213b6e2cd86689db316fc2e28d4c9daf0d141a38d4e9dab0d9c1b688089da739c43f74ed18c32186c6a84ecf8fee160434c86290f423b3267ec7ef090e33f42414ecd8c8e1fda765c3b306020eb2764c6f30ff53b1e5e4871517953b1633f86811aa13b0e27a880a9d831d2c2db87389d7f0ddc3a787f49d7b035c7204ebb8ff60d1c06b832c9d731fec1a380d7065d3ade099883902593ad619f883506713ace5258189149939766058c0d1cba1e9c3fb4eb189d621b42744eaf8cf619dc6a84ead9c961e2a755c0270fd93aa633187f89d4f1b7436d8d4c9d4b280c50c4ea38cd221cc3314ea1815a1fba74fc64f0fed3a762cd87651c753a6e25b87029d332fd46b38bf69d2f33ec681848e9d2b20fc0cd4e938fde06f40574e9197922f2c38c871b1aa13a3e3f781c5015d3a3605787ee9d1735442bd864e9d131fe43598e229d0f0bec3fd4e858fde20ac0544d7b859621641634e339c6635ec3f74e8396622d02740cb8d1aca2e3a73fc7630e8539ce60b8e729cfb1fbc0e180a89cf71ae43fc4e79861a0e8273bc85b075139d618083a29cb339646104e739cb2307a732ce650fed39c635f87f89cdf1c243fe4e6d891221b42454e6b83da16143fd4e698b1a199a733c4ff094d3996155884b0559398e3b1873a9cc31cf4451873a9cbf2f241a48bca9cbb302c1dd8c0c9cb7180c43786009cb3306c6b48c1c9caf173c2ec85fc9cab14342858d4c9c9718e47254e538f921f8a728c5931a99393e3fe86d91b3939363fc86af0ccd392e31b8d4c9c93342468d8d509c8f1824305880a9c8b1ed43db880a9c87164c2fc4e41865a212c1974e3f949606045264e3d81ca0e2409f4e3b8bf6222c2fc4e398b021e843794e039c061fda71bc5af0e7538d66b483d89c6701c43f94e31842a083c6a54e2f80ca11343fb4e2d8ff60ca41988c93068a353a6fec2211bf938ae07283349c531ffc2838e278f4a1e32712c4b709c5388e33388890cc938860af87f29c3f191444986469c3b) (ReplayFast.packedGroup 6 0x43362358f9ea1970ba435187f6a19308b41178d4aa18f1b5436b8d4ca18b1b54861c5932061367e6cf85830fe943063fb86991d993fe63f68ff910523fd285fc063204142f65d48bbea1772ea45dd4f2b973a2de479550b996b22da285bcb37169542d659b8b46a1672c5c59550b19b122c0a857caef16053cc65778b089ac7358c798506f94a22992839ca5114d541b68368a3aa0ef289c51d4dcb944e29026d9cdb31431361e6c389f49b8f277c4fa4dcd93be27ba7b6cf291eda2c62794cd891e522c126c4cd891b9a371c6e58ab69b1336245784dcda0ea373483b8a7ca0eb41c483a8a66a0e341c48398a52a0e341b48388a3ca0db41b48378a28a0db36cc8368a1a9b6736ec6d98a049b77361c6dd89f09ae335546298dd71ae1361e6e18d8713c142b66aa806102ae016a790c2790c22185c1398f209ee313cc0a68f709ccf13443658d57096e12ac733507b8ad6105272ec7d90b153cb63ec85569e5f1f643534f23879601a26dccdb912e63c8c79789889b8736e46e18f2d12e939c67388e5c9d333a6483d50ab9ce241ea854cbc717ad429e5e28bd6a14b2f1c5ea50a3978a2f52850cba31769427e5d18bb2a13b2dc46bc509b96a62d9284ccb5116c9425e5a98b62a12b2d445b1509396622d0a848cb0f1645423e5888b22a11b2c44592508b9b6a2bea6b7ca711add42265398d6ea10f292452e5085948e2972841ca4914bd42065108a329e6b3cd45084daf9e6a283a6dccdb91b5e25426dcc94d12c5374e6128dd29b6f308c6e94dc1984a30a26e4cc23185141fe83f89f89b0b41fc4fb4f35a0fe3cd44fd4dc59b8a278a83fd07f1b0a37246e08db71b7226b283fcdc513cd41f66e289e49ba7309c6e94e599832396272ecc091cb941ee6038e5c9f0b30147c2507998063e1274ccbe11d3139c65ef8e989e672f747994da997b636a26bccb7f1af136ae5be8daa9d032dec7408e71170d3a067408b929edb2c04794cd8915d936d655e8db49b7b2aec6de4dbf957236fa798cab51b8d36266e58d891e622acc7948ac29e633cc45684d899b122b7a6b7ca831add37465408dd09b9f29fc6e74d6394f637326e5d0771b96358c53c8f6d1511358e6b18a96a0ef298c83aca4f20e728e4838ca2520df285c836ca011b6727b46ddcd8713b9370e4c38f229b0f3cbc6c38dc31b76269c4c28db29b0f361c4e84f2f92e23cb64a6895e9b5b239c6d64d8b91ca36b26e9cdd31b163cb46194d8b9b1630ea6e9cdd31e5e3cb46184f2f9b1630e274cce9917e63cbc5f54e999d322ff2799cf3317e23cbc5f44f339d322fea6d4cda917de3cbc5f34da99d322fe26bccd791ce22e2a6bcce81172d36ae6d58e71171136ae7408b949e573cac7388b849e573a045c84db59b6a3cac7948aca9e573cc456c4db59b122b9a6decdbd1b6a3ca45644db59e622b5a6decd8915c936fe6df8dbd1e522b1a6decf3115a936fe6c48ae29b8f371c6df8f29158936fe7988ad29b8f36245704d6f9ade371c7b68a909b8f358c54f4dd19ba2371c7b68a8e9b8f358c54e4dcf9b9e371c7b68a8c9b8f358c54d4dcd9b9a371c7b68a8a9b8f358c54c4dc59b8a371c6db89ab1b7d37166c389d49e473c8c6e28dbd1b6a26a2791cd8713a536b66d68f231e5636ac6bc8da91e6541ae25787f0a0d300dc3f6506786221ff418386cd0ff5419636b84ab0a0e3f4a831cb7705c22dd2830c6bb0ff1417e3fa87ed006a02440478237104e3bda761c66f0cd63b0c7004edb87860f1476d87fca0bb042c7a14f7985ba3de2769c2dd0fee1e847bc4f5b8f461fec3d487a51eb60cc282dd05b05ea3b4a82dc683059941666ab82ff01a6034282bcd5500de016a82ac155037a0fa408d81a29d7b1fec1a38ebca0a735640ee82fd03a535966b2867d0d89394e35786bb059d35b66b68e52a0a31ee43fe87bb1c561fca827cf450acd38863dc87ff0f7e38841d0504d8ffe1e8c36a878c9bf3355c6fc4e119c221ffa825c19b1076067a824c7f10a3221c428b50479abe0d1c06d814101ae03e2822c7ff075221741d24e859d0a3a82720ce410ff5410e6ae8086a0830ea43ff503f87421ffa81ec3ab0ffd40ee19a87fca07314543f850378a261fc281ac5190fe140ce15387f6a06335642b9502f8dea1fea816c7050ff940ae38687fca0531c1c3fe4d699ad21f02813c7030ff9409638587fca04735ac1f7502181261fb280fcd5d08d1407632687f6a037199c3fc50198cc21fe280bc6690ff1405632487f6a02735640e950118c961fda807cd5b087d40366b286c4a01717c43fa50098bde1fd2803c3290ff540166ab80d0a0070a943fb500185521fda7ffc2af0fed3ff615687f69ff7355402d4ff9812e1fb27fbc08f0fd93fd604887ec9fe702543f64ff184721fd27f7cd5300493fb611b87f49fd735841064fe986621fea7f3c3270ff53f9619687fa9fc70cac3fd4fe1866e1ff27efc33f0ff93f7619e87fc9fb70cec3fe4fd99abe03e27ebcd67072d3f566ad80569fa7355c2534fd182ea1fca7e7c1770fe53f360b987f29f9705e43f94fc984821fd27e3c23f0fe93f1611d87f49f871be43fd4fc18df61fea7dfc5eb0fe93ef66b587de9f7719943fc4fb98cbe1fe27dbc78f0ffd3ed63c987fe9f6735b43f14fb18f161ffa7d7c5110fe13eb637887fa9f571e543ff4fa98f22))) (q (q (ReplayFast.packedGroup 6 0xb7c3fa860d083e1d8c30286571db61fca89ccddd1a9941765a68b5e999333dc67584eca29301747fd5129963e2ebc5978ba1167a36ac5a68b5f16d944764d280d91345450666d8cd719d63c128a2d14322ca335c8a282df059a41848a081a92095450620f911f0ec643f28a2d1650ff245144429140a28b45943fa860d2289359e55791111561450e3ff81590fe5437e02290dea27b0b7c164821d042e3d028b2c7f122ca44f481f8fa30ff21ffc705914322360b7c3fa90cb05ba1fdc7708e8b0fe6383c3fe84b51f463b8488f875d09d6359c69087ef223a40928b2d13d0352412a89ed13d0ffd450e3ff914305be0b341649061043a085c7a09165223e1d8c3fc87ff207e44a48a490fd084e359c3f751438ff21fd48a18cc920ba418435c9137059a1fc43b1911f0fde44e43f98efb037a10a48b5819ea0bb33248a1903f0ff21ffc8949149223e1d8c87e84270fe641743f74cbb99761fe26b3d05d0fe532ee2c690171a66180a8b5c08d1b1d41760de91309993450c0d4904aa2871ffc0ac87f2a29b38546a8858d0c0544be16e82c8a2bf457c16f82cd0592446c830912ea2bf457c3f8512f8ff21ffc10e82171e8240fc8b2911f0ec644a48a490fd084e44bc3f751658ffe3d040d4904aa2bf1fe48af9165226245340de87f2a29b1ae43f75165a2ca446c16e87f70fea432c8af903f0ffe382c8a68cd92286459c0d4904b0336067c81f8cc909b6446c16e87f705c60b5c82e916b207e3e8c65d87f90ffe382c23c87f31c1e44643fe88090eba3e246fb8d671f661cec271874d0dfe3b0c80b516b8fde06f43f951678ff23eec3379167223e45a489881bd0fe545a63f7841b19ea3e628b3c1a9209545968a687f922ca22148a051658fea18348a25163975e45865e08bd0a2831fd43069140a2bf1ffc0ac87f2a2bb166c3ad86029e7b3cf46a7515ba1563ccc72c90791b9239cc6db51598e9a202a8abc3411011455612b825f058d45363fa87f90ffe453489b906122aa1ffc0ac87f2a2ab40fc7d191291c1643a48a487f31f463b8470791130ff9454e0ac87f2a24f340c7cc512d9b0240ea8a6d14d0fea44b489387ff02b21fca893c1a9209544e67d18ee10ff21ffc81f8e0b0fee380474590cb10fe416c80a912919f644e289fd13f0ff944b63fc912d20c2449c166512d8ff21ffc89e903f22523d0c898914909b61d8c87e87f3084e44d60de87eea29b446c16e87f5229a446c89387f8a29b1ffc69f87f2a24f1ffc89e87f320ba3d0c89881bd09b61fbc8658fa31dc23a2c3fb91270ffa383c3f9511b859a214c1645143a2861fd488d860d0ff245344429140a29b18348a2511ba236450c8a6913510a644da8a6c2c9229a0b7482e912ca2a328ac51f514fa28a22148a0514d858e418417887f50c1a45128a0c41f0ec617fa8a2c41f0ec617f28a1c7f50ff21ffc8a1913720c245143ff81590fe5451681f8fa32252382c8a48ee121d21fcc70791130ff9450e3f987ff0fea450c8659145207e416c3fb87f91db6380469f9140a297109c74e51499a023b6c3f951298ff21ffc81f8e0b1f721fcc2cd9128a28f112c328514582b21fca8a1c7f50ff2450c89e87fea2873e8c7708e8b228206a482551418ff21ffc81f8e0b0fee1fcc70787fd096a1d942cd902d1a46348468e84e5084e41243f781af037a067a89fc34107063f7289ec1590fe544ee6ac8d4ca2731fe47008d510b1a405a89bc2dd059944d63f68853059a1fc411487ff04463d04113912d0ffe3d0489751339d9234747e05131833220e40cf4f9d882236c267ac41b0fea33b46798cf509ce3df43ab87610e9a3642897c7f3037a06a40cf512da25a06a4825512d8fde1fd43fc911f225a106c89788731f3a33cc6fb87fd1c1e1fca897c7ef08363cdc6798df722521fca896c7ef1f463b8486587f70ff23a2c3f98e0f224e1ff2895cf9d10e63cda894ce0f0ff933c63fa874b0b023efe7df8cf12015449e88e8f889d171fdc7018e0108963a2a80ece011aa215ec80e51138ff61d2c36391129e8f0dac7a351258fee16043d78ecca247114c7cf512186fe0d8a88fc4db1e8544763f8889f1df612d421084eb1d4e346468f8447206d446e3ff81590fe544660d381b7033d445e3fb8d511c02112c80e51158fde06f47d24ee18f663b843fb4d059f5e341478c51138ff6439c8774f7f8fee1ebc7bf51119b3e07a43fb4f179e2e149429491109e2f1484294852b0a4a3c5c40551118c2a3542887cc8519023fca886c7f506de00d47f8510b9fa220cc7e751099a9a44046d85107895a1c7c7d651058dca35fc79d8db09a6f34dc69d880a9a7f05648684d3b9a7634fc39d50e38766438a881c131106204da880c4d509a2353287fc1071a9543f62fc85fd1a563c1287dc2ff05fa352a87cc6e90ffe0c5c36f87fca1ef135c3b18736a1eb3f144248fc6a1e71fdc22387af21e31fdc2c090c0a1df1fec7e08fc30afa43b62568d50a1d715dc81850e99dc20ecc7d450e78e221c4c6a85067a0ce0be418687fb21cb1e8c7d350e39dc23e9a7c7c3031f1d43860ed9012a1bf00a407f8feea1bb057c0ae8d4aa1b71fd401690d2a1b3037c80250d7862a0c4c6a550d5828205146a750d38fea079c1ba8ff0a1a306ec0d480fd03453ad675a87fc9dc33b841dd87faa19f1ffc3d086cf1f4d) (ReplayFast.packedGroup 6 0x1fe48af918b0db21ee43cb87c90f8644ec77d84e722ee13e4761859b1d45464e6ad8d4f021245246a550879c5e3c22769cd550212352a8a1cd7f228545a616f87f521960b743fb87fb22d233c47008ed29d5f12d48128d2109d53a8e75187f8a2771ee416e87f705be1fd420d842122ee12d42758d211a3e34643878f091bf2165c89c518b833e06fc16f82dd0fea432c64f911f22321fdc17182d70ffa35948c587fd1aca067c0de87ef037e066c16f82dd0fea327c88f91190fee0b8c16b841b084245dc8b49157021204148c68d8102d613ac68f8d191e1211342238ffb1afe352c7e9913aa3173bec27191771b0233c48c691570ff535968bf83c322d546363fe8ce3109a3f7264fc1bb1a89449e16e87f722be449c3d287f0a24f0b7c3fa87f305ba432c8ba81a90ff2412c0cf81bd223e1d8c3f786b9084e17f487e8efb0c1a11448938e0298cb109c3fc86b921fa461e33884511f7542165d58bbca23b27f427d89fe9efb1e0c3bf8736a2b300a48814cc9816a1fba8aac6e522a93b165aa8ec516ad45c62ea8ecca2831d7c6b64cf59d3e341c76651698ff61b3c8b7c5810e9644ca8aac575206145d68af87f922ea446c16f82dd05ae0b8c3fa87f7219645543f9815502ae44a4163906105e20bbc3f787f10f4a20fc0ac8d5b0fea33c48b587fb0f721ed43db917f22de1ff420d81a9033a136c8b48cf51c6619648a08757072a45c46c08cc909da403467784f522b23df28a0c7f52282139c8068cef09f213d47be874d1c8945568ba911b05be1fd486582dd0fee1fe48af87f302b220fc0aa81570fe244a43d28e8b22d60b1c17887ef22aa06a412e819d20a21d8c21384db1df545c63fe8fcd1fba0d0c76b834102fe20228b7c7b90ffa45fc41f839301ca41447ee913f03ea0d0c8c7916f022a0672894c2290446352a8bad17505be0b2410e8217231e1fca8bac7f522ea18348a787f8a31f05540ab8d4aa08701b482151898bfa22142ff5137883a17f26a2c1a901fa06728bac7f522fa3da45748aff168a1fe48af8b99142a2d9c5948a6122ea27ac3b18bed1a8a2ffc3f9883f02aa055c3f88a23226e1fc43b187f922be45fc60991890eea1ddc3d287f705ba0b24864873709b6463a8c4d15f0ff228dc3dc87fd0f6e1ed451187f10ec62fb44f587f522fa3da45748aff168a2e6450a8b67165229848c487f9146e1ee451187f10ec62fb44f587f522fa3da45748aff168a28545b38a6122e606a453a819d09b644a416e9181059243245ec91710e961fec5d389db223a37146c289f31e6a28348408a1f210a28bc6b78a43211629648488a6d1ba236f457b8b0b163e2cbc8499185140e28745158a3f14aa29a46e78dbf15e62c1c58d8b2d167e2d3484d909d213e460c5d78ba11b56461c5b651899f2a45dc16682c920c243248a68bd9231246044ed81a914ea067426d8c6522e2352c3a5874d0e8e327c3fd8ba71d7e44746e28d8513e63cd45069081143e28bc52190831ade422c848918d0ff635746b280d9200e39041518ed7005e462c096518d966a3a0c84a909d213e460c5d78ba11b562db45af8b4d167a2cbc58f8b0b15ee36f46e88a6d14b246345255137982a45ac3d28ee10f461e7c3cd87f7166a1fec5d3913705ba460483082c91ada43245ec89db0352447453a819d1b8a361426d8c6513e63cd46a58a0d2102327c50f8fff145e3abc51187f117da1fd48be8f6915d22bfc5a287f914c245cc8c29087140e35bc50e908b145642445228f6b1d0629b46e88dbd15ee2c2c58f8b2f167a2d3484d909d213e464c5a28a6116c22d2459c8b2d16362c1c51b9190a3272db46d58ba1175e460c2cd84b50c06464c6cb4eaf9f2a453475790171f76166c67f8a37149a290c8428a591ade29b48458dd1212236f47418af7212a2c2c84e8b1f213e2cbc8c18b3d175e2d345d08b5f2289464e2778e46a3232bcc51f8dbf14aa29a46e7518f835206728c6c5291499462e63780989acb1fc42258d051e1234246938f0110163c746b251898fee3a2c700844b10fe40528c3cb5f16c23dcc5a48b35167146164fe84f313fd44a626d87f122e61fe451b87b914462fb44f58b45142a29843fb8b331ee638e48bd810b17b245c43a58ba713b644746e28d8513e63cd45069081143e42145178d6f1486422c52c909114da3a0c6e890951b7a427457b909f161644a48c1c7fd1772397c8518bc117a2456a8c0caaf1cd62ac28bfc7b907921ff28becb7521962dda8bdcaaf1b3e2ac28b8d1710e7545d63f9883f22e9455e1a19156a2f3405c6808fb8a2ef0b748658e8aa2eb03f40d4819ca2e7292c2928a4ca2e31df439e4e398ff61b3c3a584ad1c7145be0d681a7101145b66f98ff4a2d73ea44518fb69a8b05643f95139888e3532804ce2f1fed33964c18981018603246a74d499fa635328b3cd1d1e3145165b68daaa28735342548fd2a2cb0e0c404515f8ffe1fe48af9165228640fc7d1914522360b7c16e87f50fee432c8b39061058e08a411187f11dc235240d4904a9a93447c2fb8f43020a352c6aa8d490fea339467484191efa40243908575227213aa6a4cd490eba1ff470787f29a9344c43f88d490fee33642738cef09f23df46a28ec3202238bc7fd816f0fe5459e3fc91652286451488d82df0fea432c16e87f7207e1ffc70591672236)) (q (ReplayFast.packedGroup 6 0x28fc52a4dc38fda25746e151639e6639ac8b14d6d8aca35b2759ceb31c7e2022821cdf3208532b681d8cad1fb9491e3ab87611e99491631886351a99465e14181db041e465a921c02b1fe139b673687eea4833fbc6a5523f949647cc526523d835204c27b2c7f51eca211c7e2523b829e0544404522b8f4a48aa7c1ccaf1f06353a91ccb5f17a22db45e08dab246f39ac5d75235a36a439c3fe923381c64632918c7fd071240ea917c7fd07123f72916c34b0e2a1ff2843c47708ea35326cfce010ff141ae3fd906b1f5944468888d9f0fe940063fb8fff10524002915c7f72456079c84387faa4571fdc1738ffea0531ff48158877205148a601e8e849c5f38bc3f6522386de488a913d1b51ab6353a912c5030f4a1e5a911c035025d48863d28fae9a2b3454274521f8b2e40c290ec7f31f9620ac7e8521b8fea0b9c8864d9d8eca367290cc5970b323f7a90bcd4d1c2e165c2da9030a42b1b243dc8796999311cc66487eca4271fc406a80d31f5e1e8c3fd4d8f9b1e31e47d2521181b241ac3fd520f95fe2c6c58e8f6915d642ba699c2dd0502446a805d00b1f7e34cc6a8520d88da448a905c7ff22fe1fe43198fa8a413056c3f94d899fee31fc7fa512186ca4482795c9fd13fe05340a98d4e991f04bc64781309b67109c79b4d8b816e02e4404515b996e353a73ac7ff076639d28e0cbb9214642ac72c918317822f4479990791ce61f4c8e051db805a04240974dc39b72370c8d7896ca2eb378c89751819abe3542854d0a9230245d2854c7fb23022f0c85491db22b545f68be89eb0fda362c4ae89db1b65460e8c09182a13b46048ad4e71a30239c2831d0632139470e8e190631e5536a68c08da89d03418c740507da2fa41f26b1d17b1ac5359e8be917b1ace36245844dbfa2f636fa838d17d1ace41c45354dbda2f636f2845d17b211537168be8dc49b0f359c8be8d86a0ff45f483f4f29a2fa45ec6b38f28a163359c8be917b216141b68be8d6720d93db66b3917d22f63db45955075a2fa359c83a52079ace45f48388a64a40b45f46b38db29b7745f46b38dba9b8745f46b38dc29b7345f46b38db8a10336bc84050aba30242aa74cd1811d313cce8c08f32a143470c850509fa386427a6d5d0631b5535e68318b731af1480e8e18b9e9cd7470c5d04d9f9b3e39ac3fb520181c640128ffc3591d7e39828fec111022a352a8fdc359233a39828bfd17f0ff147e63fb8d4d23d615d476651f789b63d3a8facf6b144628aa8f9c5290a4a35428f8c1a9021604ba8f7c55f09ae15327f9cff3103a40828f6d01510fe40428f5c62d0c5e35328f4cb131e422c528f3c4270eca17e2717ce2f0fe1479610b821d1a95478e0828f42a3c31f4487b51df8fee0b747324d9987d236628eec55f09d9476e5e88bd31d8e2ee45de51d98afe35428ebc1bd033d475636787cf1f55474e1318265101147463578692a30f461c3fc51cf8a061fcc0ad81bb03413dd67ba8b0715d22bca8e6ce5920f239cc8e051cb9e761cda8e4c5ab0b62353269ecd3d1a8640928e3c5af0e79471638a834d0ff93cd63a587409b0b41843578d7a9b5f45f46d78d85193e27aa6c2cd851e69470e5cc90f9173545f64d1917d134603644d2517d8ff641ac4d251818ec62fb26b3cd8b0fd945ee8bd87f71ace46043fa50638fda418c8be87f4a38330ac6e9501da03a1fda8dfc109235146f608591bb870e0d8a8dcc7ed035200a47fb51b78212468a755c0391d563fba8dac71f0e3a35428d9cd4d1afa46c2883d1070ff546c623884211b6146be4c180bb130134b66969024a35b0b7416851ab88da11c46a651a98086468a8d3d013232e07dc3b185f8a34b0a7c1519020a34700a47f74d3599d233cc7cc4fa19f42339c7cd50ef8ff61fd46a890ef0afa34d48054d2f9a6634bc80a51a18ec6109c6be90fca33f0e241b1519d8ea23afc3fd519b83be465a8ccc763084e17e28a1cd4d1afa12c48a14d1b9f5e346c81c519783ea404a813c02d1fdd34b66969026a32b0ebc1d65145892612444054d9786d61fea7b0cf610bf936b61358d4ea0970f0c1d64d0180de42b28a4c06b2291405e10d87f499ff33fc6848f98a2831edc8a04cbb9f7232ec80b8d011aa1457e0d4915ea2eb2f0c854915b17a22f4c72f8bb71779449e10e8217231d457e8af912722360b348ba904b033e447c3f981bd1b5933ee6818cfb1f3136b63b187ef084e138c6c0906121fa342c6ae85f90ff236b42ce859b08a21ff47dd83c919c600bc76b51918772408a89dcb4916b536e64ae8db8a2bf06a489382c90ff6457c36791752096066c26d911b06c21d8c78887f5006a067c16687f91b5a06f43f950878f461fc26d6d0610fde109c87e84511f3212547fa4d8b9b1600dc6d64ed395e62c1a8bbc0fd22d1464e5e4871f1795462e8108c6d1fed327e4fe814913fd45a66a790d5005e440a8a7c60d229d449e16e87f722be449c3d287f0a01b3b0c806880a9c471fe47008ea31c4616442288d50a24f06a43f887f3224e45d40cf81bd0fde06fc0cd915f0ff245a416f82dd0fea327c88f91190fee0b8c16b918b0eba1ff46b29157072a46347ef8d8101c603740b581f503e607e48aa919322ee1fdc76991431aa610846a584ed1ff6347c68c9086a3171fcc8939175033e06f43f782df05ba1fd464f911f0fee) (ReplayFast.packedGroup 6 0x4dae0c387f29c933ebc7249038a6d3034c86c53679426482450a51f5946e290c8fa536585be0b2273ac7ff07c209f473a535d85be4d729b1cccd084a4ce2993c7ff264e40fa865d0cb0fe94d866378d4e9fff2ef45ad8ffea6bf0b7c99e535d9ea20b2488d90612496396a8b1cb5f22c54d6e91b8bc0a4870b9c92153598fae4d5e26b8f889f831fec3888fc0a1ff043c87f5355a15e4d4e8378d62a6a3163c2ff534f9496061452651cf81fa06a48e7534d830e288c5268a2b1c7d4d2e0de9130a6931fb403182e71fe54d1e0de810b03520f8c0d15345859e215416653438c421fe29a0c9831302127c24e880aa67f0bc4165533d85e20b3a99dc94b0fde25bc8d78dbaa6733b648c4533785160b1a6e1c94b1b854cd65168a3f25d54cce21386b90c094cc630e87f8a65f4a8c585532d87660c0473a88412079458e9459162a65716dc2de8d4ca6531fec3a58fc0a64f2184776532589fe14046a64fa19c02194c32c8fa0a6471cfc448873ca04b1d74363873c9fa713747e94e6f9cde222481253218fde106c79f8df71a9a114c69a531f82260464702531d85d60b5c165531b8ff6353c0f28e2ca6331fb405a92fca62f2c4c77b8b14a62b373c52a8a68a6272c4c8c08b149fff480c5d5530da61a3ec2641d03319063ffa988c0e320b1373e83f8dce9ac741fc6b14dd1a0fe3742844d07f211135be83f8d6e9e5341fc79450b1a0fe42c27b6d07f1ed945b63f68c8f22d94c3e3fb87a51d994c3643e8faaa617175481853098ff6352c0699306a33b46741bd87f4a60f1fec87d8ed71c814c1626b855f09cd3d861c38f60a6071fbc05d8f8ca6031b643ad87409fdf01047f74e0b8ff2382c6cd52ff8d6a43f297ec7ed005e3fe2926c76324994bee3ff87a50c423eda713c7ff0c52389a97cc7ff0faa18cc7d852f7806a47c297accd519a2109c9554d079a0e190c320900aa45b48b48e28d4ea5e747cc3f852f1896a13bc2755173a2e61fc2977c4270abe3bea976cb130c2e2c52975ca57144641da974cba51755489e8e292269b5b170c21285f89aeb2c4c58a8d751b594b9e66d8cdf20394b962fa8f04a44f48b49134c8b8fe606f47e78c8b1e4d4b8e6468fdea5c3114c7cd52318ffa0394918526b80da49aa96fc3871e354b763a387570e854b6e28385091a994b662a785590a993b465898ed1162938ae3fe83931c554b5e3ff92a71f614b5677083b31f6941fe53b926114e94286850907f25a627ca83fd07f14154b4e4fe89ff107a27aa968c75b0ff94b3e1f092cd84fa44ba7d6cfad11323b22965c49509363542964c3e91af53ff636787fa9957329c6558ffc996f32dc6588ffc9bbf1fb46ef8d4aa58f07c48094e798a0614143f987ff078609f41f08e78a58b4aa40fa85f89c571ff41e18e2aa58716e4363875d0e961d0a8d4c10f23514b063f682e7006a3d8a95fc7fb205e22047e152bd88d611bc6a652bb828e050c40450198ff23ee44499018a5731a3492582c8a56f0fa408b81a2a56b276c6e38a071412327c4f58dcca56706a474ace9503394ac680891ed255f0b843fa52ad85e244a46bd52ab9afa138a954c59d0ff14a9e31d87f8a107420c51b8a429b6b1fec3d18ec89b7f1a6431486929a0b1fc43d18d049cd711ac2378d7ea4f349e43ff4f599eb21ff26bccd791cd5427e6bc909e9b9f373c6df50a1a0fe2832735ce6b214145ee7358bb09b7b36f48bd8db515f94a966de8af8a54736f457b4dab96de36aa950c3c90fe549860da87eca50333649404cd399a6498294fcccf1996172c927504398c2410a757ceaf0ff9483630e84472419466e111827b233549fe669927e9b37366c3fe4d6d8ec235b2915cee12455482e1e1920aa3ab47543ff51558b6e455289ec8432279447e26b911e9a7f0f9469f50c58c6e4312866c501088e43326f7cdef0ff535c66278d70a4df010493751978626465a94ec635241946063088ef70c2e46028f6d1ed0fed450635b9140996b1ff46548cb5066d4a6e280844f088a433287ad0f50fe93bbe1f38eef0ef23bb26d3d1111b4d36867178da09b8f41f46e350bfa17e1fb294cc7ef00da3e3294bcd811de606f43f952958b9617246a652938f723eaa948d0610d5e0b32947c7a51f514a362818fa6a5172db46d54e298ffe1b9c7145289884e138a943d0f90db23e8a942c75d1df54a0694087faa5071b3c3d08faaa503439c256902e9a5b34b46a8527f999e187c2cb9260a4f749ec8cc516ba2d61ffa93ecd53231d49ee2c991a09f7b1eb47de52799f463fec93a527782b2412a93ac3090616352a939c2f105a149c63f781bd05e23e32750c7ef1f1a208c7505063a0c6427a937c0ff23453b1e76387fca4db36ec9028ea5193e27aa934d2690ff23dcc3fb526b8fde3e344128e8c9d032d6c901d20316d63a0273ec7ef008e39f2885d10b0fe549a65aa82b516ad499e6308c5f19ca1fb2932ce5f1d221ff2787cb131e1e2c52931c69b1e99498677285792061497e58a8b1304ea49767b487f4a3872c4c42b8b14a17342e48e1525b884e17f292cc47708ea3a9a92bc4dd0dba1cda92ac5af233a1d02709c59b1c253b8677087f0a4a71ff41a380dd2319366e3ad8d9aa4a304140848d4a9fe73fcc3f6524f8eba49366be8736a497087c2d987f4a493455c06080c71dad32ce6598d4e9c7f)))) (q (q (ReplayFast.packedGroup 6 0x2d145a44dcf9abe3802838d0711b9d52260ac81bd1ead521e3fd874b0b023b22a42c3b31bae40f2a41c6af22b94f162cd93c4a9030b746f1911aa8ff1acc683547d8bd2174c730547b89f23b0aa3cc4b720c94f569ea92e6a8ef1b1c3fd83b31bae4a1aa3acd21205945868519160a8e74cac90f8d4ca8e349d481e546f9d4a372aa36d07727de3a926d6c6af1b593a2666e8e88a8d706f40ac9130a8d3288c90354678842138a7d5c7c30f3a3eaaa32d2db25f551861f29460a8c7106c7cc545f9db2517a93fc5c924fd51860ac934aa8bf166c7b6513ba27636aa8b8c5d922e1517618e832128b704d440e8132a56b4ad49d753b3963a4ecaa2cc7ed006a06a47fa5457a42240daa2ac7ff1afe3c7aa29d0f905f63c7aa28d2511f2d4e0e0d481052705513e16f8242a89b352c8c79200a8971fec1ba82df006a084475d94499baa090aa23d1e5204d51163fa8375035232cc9c191e4a8873aec6a754419d4a35849a68f2aa87f260c05e89809e6b1b3c79a540193062604a008ce4a87b1fec7f488311fc5408e1b983b105c606cc811536981f64da2a1dc03506ea0b7c8f28242a8733a9c7c34f1f8ffe1f449464d759abe35d2a16d42d1ac53a465e48bcb1d220d441a78f1ea04b1d2c81254379ac24b2a781d25103353c5e5258f1714993c0607d8f00a1db43b47815435838a3e92837cd631d6641baa19c7ff02b20f94993542b946e2954975942b247d3dbe5258a4d247e061c0c28f6ea8631704a08542f834a068aa16cf8520dd460e7f288611fcd4bb65898b1525da460aa15d11d1d4950a60d49380a41f4ecc8e1920ea84f2c1ca0354259306032c4c05423a33a3982a10c6b5235636faa0fc4f322054e0601a9380a83b0314924541b845246faa0ccd5f1a9d505e6bf8d7d1f0d47069459237238150565368dd099671fd401a93ca98e731cc6595413940e4ebaa08c73b11361cda75bc14d1d6d3ff68ce83751ffa1cfaa07c105262150360de81a0a8173dc44ff54098296474aa03cb1b276550163ff87a50a123e9aa01c035247950066af92caa7ff09847f553fd8e7a21ec3a0509d8e961b1c84e887b0e794fee6aa932aa7f34f8c5e5536f9d4a28b2739c55f25113e1675290769b5336a47c28e72a6ab4d549b753f795ea2c1a786cd7d1e194fd69c68fd0a7e72d249f8cb1b27662ce2687c7a11a1d4fbe4fe89ff1e56357468a53ed8f421e5a9f5ca691b9d4fa66a78dd51fd54f9e7528a2d147d4f963ff92db1c4d3f267e487f4a13b1b1c79a4fc99f9220847e35075a0ea358a696ceaf1a5945868b0909ca7c70d3c1a88d4ea7c343e49efcf110ff546d65e491b517954f7695e8d4d084636c29edc54f20714f462c0874b27a1444e88987faa7b312a42598fd29e0305749b44ef99df23c02889c7af2225341e34c85b90d253de63d687ab10153dfe16f874b0f5e3dfc7bc84472656341a9ebcd4d219b114c86652e18ff616043a587af1d9149b63f7926d084e1ae497053d590e23a2a9e9c6d90fa21ee491253d1895a1bf29e7d0af26dd487e2ba921e9d13335c3fc8e0108a23a229e6c67123d94f2e3fa82df1fe14f263e78e26a51b1ffc3d2928ca78f37cc74253c59db24e92996c7ff04fa4cb29b5ca4b26d629329e1d3631a994e767f48fe51dc24e729e0c5911d454efe2c08efea77b42548314d738f5e35ca9ddc1b70345430e2bc90c2a5eb276c9b34fb38d7a3eca687c5811d993f063fd857f1f81345627984fb1aa1347e68f8d1499f31fbc67c8d0f25e94ee68bf83c31f554ede359869299f31fbc35c84271f3633e4936ced924d94ed65258a549acf339c67984e6a1671cbc3998fa6a4db109c35c8cfd24f54ba61de9194a16342c49b751838c22354283cd0791ce542a63ff83af077a41028bdc3af07622022862ced921894dc69b8917b2152460c9745367a6ce252c93651c1a6e247028bec94b26ce45f284ed37121394dbe9b790b2a0ff4d9c4a5907f1acd41c64a5936720e1424e9b790929d074dbc7414d879296361a858c94b26ce42c2836c94b26ce41b283ac94b26ce41d2903c94b26ce481a902c94b26ce48126ddc94b1b7536e64a58db89d4b4d9c7525081a6ce42026d7d3671b5e288451a4e59a6e23962739d3711ce54ece9b78b2ca7634d9c50f53afa6ce28729d6d36f165d4eae26b874b0fa21b3c2d78e7ea7531cd4399854ca74f38548c453a58d72108c2fc53a39aae381270ec59b20553c067808e1d1c8d40f63ff903d10823e8a80cc7bf20314e8617882c6a73f1ff425a87131cdd401606990049fdf00b47f7539da4223eba7b6c6b9233144363fa82df22193ca69b3936f12963ca485993731ed947369b88e9923994e6e8c790d0a36b48b46ae91b4a733106c27d9304a72f12ac6da5395884e33f487e53938db23e229c8c4270ec6139a9c7c4171f3941ce8398dcea71b36042715383806a4e0a9c5d19d0e714e263ff87a325194e1e4278feca70b1fd46a78dd503aa3f1a9c1c0d327030dd4097537f8e961b3c39c537d990e31c4659537b9baa43d29bcc7f50b723bc297fccfd25fd4dde3fa83751fd94dd63ff8629251d4dce8e18afea6e31fe49b887fd18261efc60a537198264a8460a536f964e4dbc59387f90c4a2ca29b7c7f705022ca27b5ca451ed54db66c092a10e0246328b3d1010abe1532691cd2322cd) (q (ReplayFast.packedGroup 6 0x40caa49c1d7258d4f163ad93c49fc7077c7f154e98c3a53a292cc75b24b2524aaadd55b0e754b4687c830105f64b448e3533d85ba4cf2ac1c74b006a1fd2ac0c06129b155fe0fa9052aafb1f448f7557b969e426c83190a32156396483c8f3317a22f0491b928b29162d82abcc74b1de14b8e971903a9d371b743ae8e9aaaef19d433c880aa4671ff41e19232aaab1b1caaa55758eca4ccaa98c7fd2a62353aab9c50b1bf138b63fd8d4f03c638b2ab8c7ed006202d47fa55178ffa353c76b9516aadf2d74901556d838a49aa910d2210fe155ae21485f8aad31fb40a090d51be6559e0318ff2a42f18cc90b4f398ff6034c79c556580c23fcaa67c7ed005220246c594ceaac71fec1b58e2ca42b1e8c90a51018a06353486384ab220148563199214aac315642b08f4caabf12dc880555d8b5a36faaadc89f0e7155663f682e71b11555e26d95558eba4c8aaa9c6af0b82166c2fc4d7ba49616e46bd5551a0c21acc16652af8d464aba9eeced927b931fea5d8c7f29f94dfe925821126fe1fd2aa7cdc320fa27cca09948c9d333ccc74c554d85ba49caaa5ce2f00c247b289cc4ab2271552651b9206a86b1fbc0379434a39b2ba49e74e999d32473483c950b1b91521e87c82fb290d43ce3fb862b21e5551e1368fd6aa8b0b943f65361a206323c9b055438ffe1f3c3198ee8aa8348242818f42a5f31ffc3dc92f8a5b34b6440550198ff2166c80c530186ea4c043fa553f8ffa43ec75a519186e64642a9ec3dd07be2022a9dc27d25ad4c062d78ebf06d64c02a9cc1bd231e44c26b4cf551ad154de1b791bcaa6b0dac8de553387861fca669d32b19a63532a98ced703e63f7aa51c5ad294552ae6f694aaa76f18749db54b9838652e2a97c0e50fe537a66f48f26aa5b3a0c84a552b85be3814939552983e63f82a93d0d5027d54963d28e8aa7831fe470093c11aa1389e3ff85030faa389aa91c7ff0a0654863d29508a45f1ff4072922e9d931b3c764528f8ffe140c9474cb19962329ca905283a5061ffaa90c7fd01ca3f6a751d2a91d45547e30e9146aa3b05f48e94d699ad2202aa8dc31f1fbd4f5e6f693d6aa231fcc0e29510aa33327ca09551781b648baa8ac0db027d544e3eb92950d2554463f983c301ca3c9a71fca2b1c7e4faa935c7ef016649aaa87c7fd01b60d1c8c6550d8c421fe2a85c3e70fa21ffaa84cfa911423e9a94cc7ef01664a62a83ca551ba150e679d9438aa0b411c6a75503a1f21cdaa80c231046a0b22a50c7d10dca1b9ca5054c5a5465312a7fc5470a961cdaa7ec03505be3fd28f8d21123e153ee3c487850e6d53e662d8c5918ba45a2a7bcb1f27593cd62d78f34a9eb3da457553cf95fe3da49e754f38b5e535a886d10d0fd94f7e87c93dea9e30b5c17682cca0f741ec3aa54ef85ae455a9f0d32727c240fa9efc2fb27bd53b62c98f6ca983378ca6054eb9c0213e47a64dd38e82398426c8d7e9cb339646e94ea98b721f5c39d4fbb9f76221475454e98fae11cca3f54e79dc21e9481e514b8d72452aa72c7af2799479e2cd86b923cd538e1b7944ea9c328dc83854df9ba24222a27c035289d4f3622593cca017342c67d91ec99eb33d48058e9ea9bb2d6c6d552ff8fde157c35a92fea8cf157ca3354db82164aca768d2a5161535d66ba8ed0a9b3057c82b51478ce2451aa6bce15229a107c8c44d499cce3532880d1011a9153566a98e04a9a712ac76454d19e8206a40d153b5883e185c8c44db7991e353a886c7f5043644326e4cdc91b6d50aea1593b49acf359c6a854cf83623fe2a66c98325962602a65c4ef09e2202a7d1c8631f45430e36890c2a99336e46e654c7a5963fd2a62cb0b29872c7c9d854c185b20b22781c28705123c0aa5fce051c1d52f60378ffaa97700d416f8ff6a9733d047ab4d738fe213fc6b954b79b163fcaa5ac59322a94bae5a78b5ea88311d4a51501b8ce2406aa15ca370fe650aca2092eaa817502c4fe52279792489c5e55197a32e37846a5509393fa34544ff4dbd9d86106c27353d98dba13fc9ec5089a11236f26b7cd6f1b79422e844908a9b8335bc8454e599cb237026e4ce591b914eb69d69092a9674eb459f53b1a75a2cf2850d0a1276137465378dd0a75f28249d754218b5a5082a42d4850ffd5196a3287fea3674a548d95143a5b6450a7d5cfab0ffd343e68787f6a187187c8615243a4861fd29a3c159268d4d8e6659362a5cf33849734e0b8786382a940ccdd2501334e6678cd2a087317c82154b185f204041b5919ea95f49842aa4f0186163c02811c3db2045466e17e919aa2ab18b48aa54ad805e02d40a2803b1fa9358e9f19182a8d351a46b15163969a458aa55cea728e552a63f786b9084e4ccc9778cfd1c29529e93a9484a307460c3fd54a5a74a4f5aa28c15928a1528e34c91d0a9433cec995873aa93f1fbc6c58f8ca4531fbc05a9228a93b06a4a284ce58a461c5c6b44f9d88323e72a1bc983130250dc6724d1d84fa0b7488d4e6f8ffa12cc7378d1d1fa5526e0f79012a93352447f7c21d1fdd35ce6b987f0a92f05740af91e4a92b03fc07d8d4aa40f481c6b14ef39f9e3bcc6c08e0aa6bf084416f935f10ba4cfa7f7c0ff1fdd4fe69fc8bc8a9271f5c2e08736a9230a24a484c7b9e4e31ec7e554919c0a49d4780548f94aa41caa46ca372669393e25b8e4ea917) (ReplayFast.packedGroup 6 0xccc6ce4f398fda06a497c90171e721fe43fd86d906d633242a185330a8e152c08595732222077c6eb8c4f1aa600a496791f108ea485a6ebcdd71a963d046b881a31d9605bc3f955738ff60c041d9836b0f72401ca1e87f1242255cc81480291bae4004912863f244140a63fd83011fee3624030939d27c64b3c8148597210d3ce63fd83b306d61fd4173803503ce3ce486d8dfea02f4be43f687f9202e1fe42a1854b242a1fc280bd2cd202e06a40858d1d259a08b4117914b1e821fbc7cb87f2a5f31fe43dc85430a961b6497c92d71b321fb40d487f90a86152c08592f925ae3ec48978d33045a08bc8a587ef19061fca6fcd18f293947c68f88df8a4270794147956698cf1fb48dc8ff301664c22664c7f919921fb40d482dd2316018498c87ef0436089c86487f51aae1ae421392bd0b261d8c71d4cc98fda00bc0d492fd19920b743f8918b1c5e0fa46378c6726321fbc2a185330a96042cac592cd236e0a046f187ff1aae484c95e8139209a365a95bd0c719631e8c7da4e179c2e1fca867c2dd2acd3bd675e958ca4df08bc9374fd584364d92868cd1d0fd93e8e3ff8f411f45385e70b87fd0a86152c08581bb21a206540ac815502ae1ffc3f88fd5219252c43fd8ef521a205643ff81951c2e1ff40ab81550a96150c86494b10ff6433c31087f89deb1fdc77a86cf27113bd60ab8155219205643ff8195254e44bc3f64fd58fe21ffc23a84771faa11cc23b84750fe21ffc77a87fd0fde1fb471e87ff06d60be46bf87f91f6a18cc77087a31d7232c277ac7fb218e1e8c7da87f89fab1fdc6bf8e26a1a30fa48684cb18fda1fbc3fe838919620b74ab350d1a1a21fb271ec145007602d40178e3d1fa9385e70b83e30fe6056486887ec9c2f1ffc36c87f91c2e1fcc3ff85430a961ee477a92d70fee4adc3f64f8f9a963e3c8024e178a8611d43ff84771c2e4be43fc4dfd8282035c09c51378c1a44da90dc7d721ed4afe3f692bf205e1fd48888035243637846fe55a9a02a38bc7fb55a78ffa0f0c17d92529cff170473f4f43a4a23d0aad2c6d90eb61cda834c7f50bf218146d8826920d1472e36c875b2395568e3dc929310fa3ec274ec4251d39430e2df90c29f471ffc7d18eeca7db188436793ecab431fec17d958d8ff6353c76b958cab3f10a4813559d84fa5532ab1c4270eca3892aaec6b52ab945fe3fd836b1d79559e3f68df32ace353a658cc610ffa03946588cad0786482c8bf8ee12ac5436e3fa822121b5516e06b814128b5566e222844f1f3d5666080919ea5434a843fe87bf0ff14ac695891111fe1565e0168c8e9eab1fdc66b8cdd1c02188480a4fa799be33748d794cd0fdd4f166a68421221144d62148427226a3e92aa7d0a113b63712779c7ed0fea0b7c3524ebf8ff63afc3a94da38fda00dc6d14f7f9efe1fda8bfd17f0ffd557e666955eaa570844a9554418c465102838d20520e137ae6f58ef2a8e737b4a3953dd9e764f72902d2052a9d4b962f992e49e072174781547f8c3a51fa9e8c7af27a1563e357958e9997332c9e2556daada1fba9bfc22726fd555e0859556a9471874a5154fda9fa1fb29efc30d27bd52eea5d87eca9c7086ca7153cda79a1fdaa72d4e50fed3ff61b78ffca43f187c90f53d38c424f4a900c31502ba480273bc7ff1cee40fa7dac7ff1f6a225c7d35581850a5602abfc20f2afd55ce2689572a1bf08a486f51a9845646a2866c6232199416eaa2905a9e7b3cf45aa4d038fea0b6486d5293a5261ffa756cccf19aa1ffc3dc8eac9a13317462c8f2aab2b318c62f8f2aa55733f467f85310a8240e279fcaeb0bc22ba2982c0371fed39563f887fb095a4b6c8638d23257d4c6e1118229231e088c894925126214b563679578a68b1b3c9c44dab9b562d6c5ae8f73166a42d2ac3cd5f1f2931de3b4873ea2ff45fc905889d1f61564e9c487faaa1354243ff541d8c6e18e4a0e87f50fe618cc31087f7112e4a9c5ec87630b5e564c66686e718ee393c3f8850722861fb416e94db2b0e4d14ac787d127560bc4a6b87fb1aba4b5417c8ebd263606a498c4e4f8ec6393c3fe4c778fde225c35c8d6d084e564c3738ccd283a1fd42d7876318ee18dc31c8d7d0fe62f643f694db0fa24eac72a855f25de4c1496e87fb1e7e4aac3f887fd1a1a56543f786b90cb616347cc8d351aa23424681849109263d5481b5595aa6a38eaac9d41d0fea16bc3b18c770c6e18e46be87f30c6618843fb92a717b23534ac98d5317b20fa408587ed2b1606a41168c82ab271fbc35c87ed29b6157c95e8eeb0cb652a2ac8c7fd1fbe20dc7ed52b78376562c0d492b7045a08bc8c754db87d2536a967d0c9259d31de31986210fee1fcc5ec87ed254e562c3f68bd9045a08bc1af939aa28315848a0533d844e4cf27a3c3011e8d32066408c771f9932266448c7d1f99563e8309344ab1b0794a1e4f3d96ae49a479e4eeb8fde10842378eeaab170fa4897541d8c662f6410d92a707d24d943f64e9b9d361ff28adcef90bf941a68348fc4a73b1fec71780631dae4e72641d18f1f2d3fa614d829d1fd1400619180d706424004641915aa4934924a0e80bf1dad363e3f782f1008e363aac4c12b02523fdaac3cbd906ae0d548975585816642fa6cccd990fe954d617c83e9044e54d29d3c763274d471e65b8cab1fb540ce3fb82dd00c2))) (q (q (ReplayFast.packedGroup 6 0x492c34582cea5e7338497954bda31e52f2ad9c7ff0c424a3a824c30d1ca956c692582112af21fd2a76ced929d949866609538a51344447664de9a54237a2ad7c2df04224cfa73ac0fd024227ac4fe90daa36313642e591b0a37b042c74a52f7a3ea50529e4d3c90ffd34866908d1709d14116aa2911a9c9b38cc726510da1ba383a67cc7f9021633e47a281a303521fb267cc7ff06020dac67c85af0fea44343f983c3208a0c9497b87ec99f333e4a5887ff06020dac26b91bd1cea56bc23987ef0fda4d1c3f94e7599f252c43ff830106d6135c8de810b06c61da473a87f725121ffc180836b02160d8c1c2837d24c256c482083c30fe54a263f7842725121ae47b690fd0b2633f467f92bd0a66343482455b1a2f60bb476f82d70fd949860dc942eab5f042c3eb95af0a9a49847cb87f299f352c43ff830106d646f408583630ed214e42a187f919f21ffc3f993470fd956be3f7876325fd566e31e959aa5eb4bd483b55ad89ae1d743a15397a72e1feaad5c4d70fae4b0aac3d5871e79365e4b787ef0fda46bc8be5577aaee2d52847c7fd03e60d14ac8508da11a423c9b98b0aab3b44a4ace4db39b661fba826cdc31b99390e8668ed91c853ec62d794d69b3316bc8a64fa5808e0bc47d252159e563a926ffc7d7257d50aea1593eaa55b1f5c95650db93e6504a912d0f905920d6c3b193fca7734d0c9dc4f838fea1fb401a82e72ab23e0aad4c7f71d3e4abcad453f580c23feaad0cc6118c631743fd83b32b413e2e7fa8caf1f15442e88593f4a0030bec93b50298fa21b649ab4f418f7218843cb5217836e06fc4044fad9f5a1feaa77c2e329dd375e917959119c636046eb51f19fea36249b04d298d724f5c2c98d290bf1375e3b492889c871ae472193d6aae71fdc30e8e9e9b3b1d8c2e0873aa8631d8ca184e1b948629627d1c7ff04fa0ecc8cd8fa29ec315742b2880aa57f16e4abc55838e96560aa13caff1ed2509a832c763251153ce11394f2a1a31f4479d90d098cf153c63351018b7646c2ac1d583233a44043fa52cf807e051409f55a3ab461ffa991d19d06de4c8a675cceb0c054e1601a9384a2034e1c7f85467896a519a72ac7ff078639daa5fd4bf0ffd4e7e9cf87fca71743e41a9938aa1d714bc29a8f86a9e7492c10894f29fe34674ac18ff09d971d5c3a29322a437170490d52cd94465382895d12b0fdd3ece3de85630eb23eca658ccb10ffd55deabb8b56a73f1d749cf50d19db25692ac9d34f286d46ee3cd87b522d54ab626b875d0e6d4bfe21392fea24718e48914f938dce35fc7259122a73b3b841d98fb4a0e31fd4173803521a5400e3fb83b70566400aa4dc1d9293541ce9b38a2320ee370c95a948d0fe241cc838936b247e358479552138ffe1b649494c678ab636527acc7f301ca3d62ac5ce2927ad53ce84e87f4a5f30c3497c4d67a5de359a7b8c9ff13fa292c526936b0a523dc2994cd4f21aa00bc91e51c9a6d64722acbc7f5005a565c7c18130a45b3b5c91693289c2f3af477a938998c2559a964d21127014ade0878221204d438e3f784271a1555d695087b9264d472691f87f31ab64d3c6a74d338c4234cc3fb4fb98d72166c8bc8fb91c2a114c8e49574a35305643f94fcd8896407a642c6db243d31e663c8c851f994f962e485cb27c93e2e6c48f8b21e933260ac87f2998f48242818e0e998304249594fe58ff6034c17f8fe499631b3c65853498fda02cc9a44fbb9f761fe264dcc9b1982331c404500582c2401279cc10b1e72354c23784770fde1fb40d487f3202f0fa47cb905502ae43248ba4f398fe63ce43ff90170ff233242a1854b235211cc23a86330fde1fb416e90e3256e1fc2871c7fd0ff60dac17c8ebd2ace318477a8d7f21c546a679c90170ffa1fe42a1854b0fe246a43f681a907d2042c6aa846b0fde415486492c9271245d28d4d2b70ff60dac17c87ed05ba06a48d48f390ffe405c3fe87f91992385c2a185470a9653cc79c87ff2b161b3c13d827f0fda0b7480b87fd1992150c29987fb22fe319c79c8e6b0ffd319e3f78c6724264e72ac5c7ed03520fa479c87ff0216562c116822f231e3e5c73587eea9e73ed477087a31d723bd46308d5d00c61d8cab394bb0fde1fd435c92ef29e54e2601491a3013a3fe295bd2b70ffd46a679c87ff202e1ff42a587ed235211cc23583e92a6a34cc3fd90c727121fc28d4c7ed03521fbc8d483e9202e1ff479c87ff0ff2152c0858f970fe205540ab918f1f264ab418791bb08ea18cc1b58d7f2b253ce61f187f31e7211bc3f793470fd93ce679c90d10fda11cc6824f39a02e1ff418683e30fe605641e18e771e721fe466485430a66151c2a587ed03524d1c3f7847308d6109c35c92cd04fa492c7c092771d961fd477087fb21d61fec3f8827d0fda0c3431b8e4b1caa44046ab84ab259d43ae87587fb0fe209f43f6830d19aa355c25590651caa4b3a875d0eb1a9934169a387eea1d7164c87552cf9b024b3c68292bf229238549168f611c354be61b792f89e731fb480b87fd061a0f8c3f9934702b20f0c3f78e7708de11ac86387fb04fa3b2a80bc7f90fda405c3ff83e31e72405c3ff87ed08e61fbc9a387f29e733474966924b23ce1fbc9a387f2a5f3084c8dd501787d21fb416e87f9202e1fec36c92f906020dac0858f3902c240140698d811c82) (ReplayFast.packedGroup 6 0x57145758edf22fa1ffc2a4950b224a0424082819327be52fc3f95125ab8a2bac2d7803503523dac16f87f72012276cae28aeb1dbe45f46cb93a90ffe1f343e389eb0a8a14d42a4853d0a96542c892935f0422446c3f7896d050e0a243fc8db9256a3734adf8429084246dc9208fd51aae4e0c2f293d70ff61b449fe55bfaa9e28c4adf82cb20c2139c77d8f9b1e6e33f43f98a3723ea33cca998e331aa20564a6f910b1ac24cd49a69214a24b00d40d482df0fee40243ff93df224a3fd46c48faf0462540416582872b753ebe6478131025e31bc9088faf1dc21ebc71651258ffe4f7c01a81a905be40248928217043a3f5488687f2a24b00d40d482df20120b24165828b20c244943fd938327023814908959f22b640d2901c7ef295236cc213858d1acf33f46b34fd58516381489293830ff54ea63ff82df035200d42a285350a9214f42a5950b02164ea4394872d1faa480c10d827d05160a1c804921f25f256ec89287fb22a633e290fc03503520b7c3ff8fd504fa1fdc80487f924064184145810b0ffa1fcc9a387ef219a1fbc3fb921f1dce488c9cc92112abe51cc9e2842128ce179c67e901cab77418416f81a9006a1774add925b1fea567c3f780a129a13dae3eb917ca5ff4bfc3f7517da2fa365e76f87ff1a7e1fca922c6b3248a1a4a8becdc320fa428495a95bf22fa365c7b5948d29bd45f66e1907d214227ac95a8a312b7e3b7cae291f529be1fcca46917d0ffe2bac9a3935d08e652128bec96d22fa499c7d3940b1d4a276c6e651d18b5a4742821cdf11d1552163ff83e50ff216bc26b81a92912042408294a321ee50c43fb90f9290a1fea9aecaeb0ffe0f942d7815909ae4d7c3fc90f70ec643e4a08873b03521fec79f948927064d74084859b297e1ff29aec3e505be396c9ae90610512479416553458fa24d12644cc8920853b7e3f98edf0fde5714a2594e30f9e39fca7195c515d61f3ca258edf12da36e483e90a128920b9c95a8035035256fc5188d6f035200d4a2482e702160dbc7738c8f1b6d35be95f87fb27061f3c95f85b91ade1fec0f387cf1de20dec9568e312b721fb2718cd890ffa38c412182611baa47c475e810921f535be5308d6f23ea505273fce7f09ae4152a24d4e32b8a2baca2582df0f9e1fdc34c85b90c5200d40d4900928923b3c2f187fb1de254d4a6d95ad0ff95126804930e9cff2bac2dc8e7f084e1ad43b18f3f0bf94bde84192f69b6f084c1b794591b1231bc6db9448a9c7538ca258edf12da36e483e90a12b8a2bac95a95bf1462573c0d487ef0a063b040d4803502160dbc7739223191e4844ae54ec189ae1f44a5d8e2f1d82084416f93832ba2065c084911b1bc6381cae655d186ea06a401a94292206323c90895ca9d831fec96a874b1d8217342de9397257a353489187f8ab9f29846b791f5282957369538f1f0fed572e01a821105be53f46c48c6f1baa353ca2781e3222236d2a71cedf0fde5714575842720aa1fe49d585af0ec6135c3e887fb29c64622ae4c5af23c1415676f896d1b7241f485092b5146256fc5308d6f23ea50528dec1a92379512ea2587632b8a2bac2d78edf0fde109c36787fb114625b46dc907d21424ad482a95bf2112505453084d729c646243fc54e385be0dd40d4803515d63cfc307873b0216538c0f191f0a8971b3c3fd86d90ffa43e476f896d1b7241f485095c515d60b7c01a81a906ea4ad4adf90552112505453094fd29763624717944b2222079c0f181dd0fee4d843d2819724a2543463a90c1223541564b68db920fa428495a8a3123e951f6a0a8d6ea5ef4bdc6b74edf9dbe370c95a52b78ec63c4276fcedf14c2276c6e290a12b7e28c46b791f528293b7e3f995c515d63b7c4ed8dc5214225bc6dc92b5146256fc8d791f521123744a46895d26cd3b7e28181a905be52eca7e8e2f01463b7c0d494fd013e028ca5d8e2f05be4adc3fc84270ec6135c3e885af1f0e51f47358db11f253b7e3fb84272aba3b7c26b87d10ec616bc7c3873b28fa39ac88285e30bca18bc9874edf84363b7a95bd2b707d2415410d8de305a15716ae2908b13b637148508a23145e47d46e192b4ab8f135ca1855c593b637148508daf2106288c51755c39b7241f27b5ca31145a3daaae0c0b300c602627aec1e31eb956fe6d78a31210537f61ba8dfcab7b1fbc4b791af1b0d34b636c929e99d318843fc50cb843a432aab1c4d10abe558a82cc0e120b140860d494baa39b47343fa50cb85ba085c01a8dde9cd339a43fc4f498fda3d2486590209f1f1fbc1788f8e9c4b389425b84eb19d234b2901c2df04360b2a65dcceb19753e3e3f78047286936d63fd874b1b6943fe87f8f8e9fc73f8c3fd50af80be01ac13f81571ff547065a68b5f2381360e1e38d82ab271fbc0de926aa2e7485c0d053e58e5e4f929dfc7af277d557623987d52ab936de0f0836f1b6d412682487fea40f4d4c90391732b255596ab287ec98e31fbc210855f225533ae67585f8a36b16b4a6b551baa36404a9e4c7ff1afe4f22684c9fd13fe342427d91b4a41f483ca034cf5a26633d2635cc6b18e23a129d9d40727664dcc857537185be49ca715c7fd03ea38aa84dcbb9169a426c5b0906325164dc491b920322c22d6c8c98f94ab7717442ee85fcab7300d46f055b78ffa03741a38ce2a623463c9888d4aab6b)) (q (ReplayFast.packedGroup 6 0x2d7c5a4928b167248dca039161160e34245798f85291d4c4e5118b45292e087470291e519563dcc10d82111d261ff41e194611f021f4499387fb21ee2ccc3eb903f21f22e945b38c0110f61fc48be8bb922922f6457f9313244e4244741909520c6458491b928b16be2d34a618d3f13b636e45158dc5214247d457f89eb256e502ca648aeb28de4cbc7fe8dd0a557084410e8e051d261ff41e1949728c23e0416f87d7059a418477791e51aaa492c69f92aaa1ef087470282df28c23e043eb82cd20c23a4c3fe83c3292e3bbc8f28d550422492cac087f91a7e4aaa9f5d3eb1ffb28dc7c24caba3ca1fdcac0924b04223554a308f811d261ff41e1821d1c0a525c77782df0fae0b3483087f91a7e4aaa8b2c39122c94aae3f7855f084e4aac93d4f81a8c2135c7c04cb7996e32ac7f04f819d261ff41e19497043a38147c087f1006a518474987fd23ca525c10b821d1c0a45246aa821b0422492c16f85031ffa51842af87f128c2140c8f28d550436492c69f93910ec643dc2138e61282239ac8828d412afa17a467785511d7e41ec6d14ffd8fde560482b806f0fee38bc3fc8ce90f4a44943b190f71cc250447fe86e70dca35fc21293631a5e45c47828f451bf6360406e84e91dee3c1c7aa8fec9f0340fc87c8f809eab44447aa4f059e0a36947aa84bd1cba369aa30d497042e0f9488f82110ec6087470282df0ff24a448f28d5524964e6ca3091310fde3d147b6842724b649ec6958efb08a23e6496587ed035253f2749d1e5043a3814108949705be3a4c10d90310ff61b1c8f28d55043a3814108924b05be43dc90d83eb059a41843fc91e71c261fbc21295810fee1fc48618d489d270f9474987f8a06340c41f291e5043a3814108949705be1fe4749d24b2522479c70987ef0852475c82b806f01123a4a818d03123ca087470292b50422086c3ad8d5524960b7ca1c91e5043a381495a821104361d6c6aa949724960b7c6668ccf09be4344a859061057a4f8480c87f91c6645747fd8d710bc2175c2ee87f11c5e4b44a738e1eaa17086c26f82110eb6492ca8585e11b9a166c3fc550baab63aa4a8554399d4e4ff42f09439249641848ae87f8a8731fe4642915d28721abca85c3eb059940c681887f89b9b10942ff503186ea00d416f90311fda37348f2821d1c0a4ad4108821b0eb6525c8a48d552496166ca858375006a0b7c8188fed04221d6c8c19061084a384a8c1d18304e64d8a8c1c21b0422332c26f8375006a0b7c8188fed1b9a479410e8e05256a1d6ca4b9149249631ac6a78d5f01ae460c9f18c99191a38748f2821119961fbc037859b0eb608747029497249643e48038e2107323f42710ce211ea24cc465d4e1d9c3a1cdaa85cea723ce542c83082bd0fe2180c9e98ef704f24c9c06b8d631ca9542e2cd83750eb61fbc635806f2a163bdc06b918327c632646468e551fa1542e8ae86af059a542c87b4cbb8d5e32ea818d1e5043a381495a82110436525c16f903107ca3554753875b1c0a1fe42cd8dad059a41842128e12a06338143ad8d55249640c41f587d10fae387499382cd0ff24a8470590610b36345c7098cbb0c3e109425b8d4ca06344443ad873724ae137c79d8595206237b43fc4dcda3ca087470292b504361d6ca4b8d5524961b1c9fe86ed1c3a1cdc79d90c30ff14ad63fb81e7076640ca72ad2a1078640aa70ec75b07d61f4499387f925420f0c70e53df877a0f048e94fd3806243d288bd3531e563e12737cc9f28254b9e72595a2a5931aac34b8692a6bf327c7c2501b8ff2114480d52038fee1ebc80a51258fe64374a88513d808e138aa75c66f299653aa846d2cd23e946d635791b49c6b060c71a53ff83c64ffa97fc7ef08e64bfa6dccdb928264ebc96994c8a5ef570c4f993af13b65322840d08125ed51f66e592cd210647d4a3e4f599eb21ff26c3d5c31b0d4ec659093b0a9672c84a5953ad96424eb2952d2a521194ae69528b0ca5474a8c84653a9a5462c326e8ca571ba14fae52b93eaaa9f553c5174f6baa9e28c26d7d54f1b5d42868508a2ea59b42845184dcba14236ba9b3d3671b9541de9b390769b8f4d9c5164dc39b86371a83ecdc320f936e66dc8dc699a3333466a8cd10eba3c327dccfb90ff13dfe16e8f7e9c4b38943fe532981fa4ca2902d2052599365e23d842708fa43f2955ccfb25554c469289310a97b313ca5e559f843a567a9e2d2bd2789538690294e0a88316b4a2053e591224f929dfd3bf0fed56c611395b0a6e308449b84fa59f4a1fbaacdc46d2b353fc63a58ff0ab0b56143f6500586164012699c6331a654d169a287fea0b303ec82c530da61a1ffa7d9c7cd1f6532162db8c849997333466552f399b24bcaae2c2c9059a525c0529510a2fb45f42a285490a7a542c76f87ff2b8a2bac01a81a91b2e3dac16f93a9257257145758edf22fa3daca858549227a449295cc7fd0eba1fe495c827d05160a1c14487f724a24024901935f04221fbc16590cd20c24b242db85cd0ba216f4395932b25ce4c847379116a59343340d49025190a1fec9648d532706381a964cea727ae4b2425b8fd2a4071ff48a587ef28a21fca95ccaeb2a16152c29e85490eba1fe416f81a925724d94166911b042e418474e915d24063cfc3f993fd28a23554753513d8ffe09f489e876327be39543f951258ec6) (ReplayFast.packedGroup 6 0x559c70c80612aca471c05b80b922c955ae94c8e8d20c255aa82cc7ff0ff2188482c4d0184fe340270cd1e51b654ef679e93bc98fb1ff47ee8f591dae062cac250598ffa1ffc3e887f92b66514c950950ea2b306a407e81e503be55a48ac9310a08f1fdc3fe919b07260b743ff90df208e4b3c82c8d4b00c24fd48ef8c7d1a9e07948e38e1921f23ed2819d0f921f64e748194f799ef2451464d504b8d724062a58c51f1ef148be3fe83c305f648bca58822f045a0d14825531f85121ff41e182fb245e4c7c18e919ea6671d8c9994c9185ba466c64850d99a7e1fca8cfc321233e4364864550f8ffa0e4ca87559986d64324acc529b8d7216bc89b958d1dea357c8ce92551b324a6ca505413a552338a944d0092511361e6c39412a19f1d7426b873e9913076cac150efa26643ba887cc81221e3222a2ece83212d3246ab28d4aa1ff097412a82cea17f1fe4a3a8d3f0fe53bbe1ba8eeea6ab0d2c38e91c526a936363fa8ae91b19453689b914c9c57437c7154e3b8d7238ea7c6c08b1f19412ea48904a9c7b04040e28e3ca47319c422594e5277e189482250039baa474c03190029c571ff486b8e2b1a954da60aa82ff26d137a68c78de8aa273834a89554786e2551a92ec7ff04fa49729fcc3e9296208bc9cd53bd974e422c951932f1d064ef45d387fb262e4fe491c4c7998f242fa825c2f90202039486e904b21fe3244a2e50ed9b5e420c511954e99eb154440554c595d21fd457f8f69298936365799426a1e71fd43fd90f30fee16043d786990e963b946c68cf4a0df497c787906e9c7f288c71f50e79e2e4d4a7e0c7fb0f5e3f0487390ecaa3b54746ea4c6198c2317c62c90cf0fd93bce82693eaa8035004a344e6389ae398a9a8ce1526a2354269cc2171a714d263fd837526923bd2797caff1da23b726d2d1111f9134e601a837503ba4f2a989c3e526253bf692585af20e135de2ee905e9bd728fc6e3943726dd483e57a8b07241d37f60d480351bf942c6a7a90b0a8033f3c6b9940098cf140c63352f3949a4bcc5254d7398c6318498b52ed99ae33649764fcf99be3384976516198b2316c98b4cad8fee380490e50678ffa1ffc7d49067254232b276ed4c329ea32aaa3ac7ff0a0651d2648d14921a950deaca9436992b1fd401a82e703ce41c442793769937147c7e64e77a1f21b3c73b521d888e188c8f655278fae421ca515447a88e435a63dcc7b2a4d43de87b82c8a6270bec989509b8ffe1ee497d52258f4a18843284d178ffe3ba42d786391a2d44969d98b389cdf27cc7374d9b8a8a14fcaad54758fa232c27f3c3b71fcd344e68994749a2f1ffc3e886d91d5a472a9f5ca3727d540ae3fe859b0eb640ac68b8d9a9fa71fd410882671fa550d678094351a95468629f85450e6d534ea699352ab8b1b6c9924dd1a6de37427a3c22707c23d1a989c27d076649da62bcc5718aa4794a604eeda80e52caa78ce4b1f5154963fb86212a4951c63ff83b328e1321e6438e64aa1f543ca9850e1842e43829aad1e926a9374651b8a3f29a637427baced11ee932ae5798caaaa2343dc70353eba6de4faaa37d36f28dd3a661588f2a9c9b4334a554e4982060404ad24caba57232aaa69ca231f0936363fd87af0c56363477294d2a473428ca61923899cf339c724543f92de36e45118a2b147e1fc43f79073291e50fc7b74e8d8fde01b40598e8c9d0b43e426d835d0e6d31a66348c6f1d0938de1ba919d1c6e1fd29aad1c926a9367e6cf8e4ca65b0f849964f75a9863dd49d85239969a48e474c53eb947e4faa82bc61d1d154aae9548e5a9ddf079c1214cc3ab021fbaa92d5250fed32fe65f8cc3287940fe1b5945aaaa71d6caa953a995e64ea292ec3b3207944f6214913c9e9338bc7a44f3195ea3cc265dccbb0ff13f6e3fe8fe110c63f6a810d0210fd9499e83b8f8524ce502a872d0e50ffd36ce6a58de3258d359e3f784271ace36ca98bd31724b93e063fa821b20e151863fa8d4f1baa3f4a749c7fd068e3a4aa4bc9db1b853f4e16f8fd29d2703747f0524383ce087492152f793d64bda655d4c327624dcc58352298fde0bc491452d3a91e3b4a7aec7f504c23d729d7cd7f23c1370e6e19413275e4b4c8264e2d87ca43da75cceb91c5943de87b87f8a7d7288c9f550f7a1ee32ac10e8e051d261ff41e1949728c2086c7c087d1207e43e499387fb05be085c3eb82cd1dde21ec3e387f123ca3554108924b21864aac82b806f1c5e54449558b45292e087470291e505be085c10d94611f021f5c16682f329e201bc6558f7304223a4c3fe83c30fa24c9c3fd90c321ee2ccc5d2903f1dda300443d87f122fa288c01a91491aaa2bfc9259313059a4184108924b08fe1144ae291a0a62725bc98989db1b7228ac6e290a123ea43e45b387fd07862f6466b8cdf247e28dc8928a3f13d6541c95b922529922bac8ce92a3265e3a0c84d8f0f262e037490e8c9b192a32440965511aa2219c48928763256e489476e80a1017645847e74edd9dba35cc6a6842526c637ac2948d77203e3bf429b8d390dde369477f84bd1e5e3bcaa88d49723ca4aac0378e930ffa54448f29497043a38141088cab28c23e043eb8e930ffa0f0c3e893270ff6430c16f82cd20c23554925853d262646844b74deb9bd63d1488551618a52407a84dd09520c62ee4a618b4d2136))))) (q (q (q (ReplayFast.packedGroup 6 0x4352ac2c7fb1c2e20c409281272b0a3d8c76b80611fc65252ad0ccc9217e1fec3fe87f72b42362c1b5917f2a5e316462e93289b171fdc3f78d8b21b21fe466487ef0faa1fdc16e85030ffa42fc7af88351fca1ff43fc90bf21b21fdc28186af0c660b743ea85c11ebe0e441c187690ff6318476b87f5273a1fd485f87fb0fee43643ea8c611dae0b7470b943d233a4954a508d5522b21fcaa97d0d90fde1f543fc8633217e1fdc16e850322fe1fec1b583891c2e559c770952f2a11362e05a81a925f94e7677083b9076e4e748748d8b0dca1b9c95087b70f6a3fcc8438eb51c5e1a4c954869d0c06391c77c93da9ebf1f543198c610ffa1fec76b8f5f1c2e467426b8d9c9ebf43a43f992a11ebd568685f87f70ffa56843fd956918b2316c7b355698fde42fc3fb87fd2b421fec1d982dd2ad2559c06b834701fa06a47f19103005252e286ad0d52a2a353a664c7ef038606a407e87ff19923d5a852d09f1672428c5a490ab29ba42926c3cb4925da4fc264fcc9f1b0d345e8538d16a2c7458c83c52cfa0f237228fed0a7246e472e72f8bb6a6df2eac9b74e4f95fe4244a7a92a2999742645a490632106428c94590ab214b4d6c72c8bd12149345e8558bd11b9242967999078a17742ec5e75237a46e42929b7d237178555665a78b60a1332d3484c5083969a2d826e5cdcb210536be6d79082a1572ffc855507997fe41e2ab5cc012155419e6009078a47348e43fb5509aa12419a935d26b2ad553ae33594ea98a7314c8ba52e7a5ce1ffa865d0cb0fd9412e82587f89bfb03f46fe521da43a1fda71bc36b1c6d438613d90e0a65b4cb43ff53679b8e4d9aacdc5092b35401608290049eeb3dd47974dc79b86371a86cd0d90ffe1fe4aac93d30fee1f442818ee9217e1fec9b78c951a660fa468b536f8ff243643ff87d12ab21b649b787f319964b9c72787f90ffe140c3e88ee90c721b6475693d30fee42fc3fd8efd27f2472aaacc7f30ffa55648fe839301ca06ec07e92ce9eb3437c0178f59035253e27acc2dd01f606a46ef51fd8ffa55641c9936f0fe643643ff87d1217e1fec3fc81bb23fa56cc310928d28a6433495090511afe3d640fa927ca3fb1fcc0dd87f90ffa55641c980e521b21ffc3e88503217e1fec3fb82dd233647f486f936926224e6c8c78c911bc642b4857806107be0f7482391df1dae331464e816719724aeca9e8fe1196e31ec1b882471fad47f68fe819704fe446aaacd0bf0ff606a4aac8c5918b631748bb55598fe64dbcaac90d90ffe1fe431087d11c524a343fe90bf0ff6514cad992a10dca566486693dd28aa3b64a7887f926de556486690d90ffe1f443108e29251a1b949ee80370fe606ec0d48ed92b664a843fe90bf0ff6514c07282df25ae36243b48ed728265292a78c7f50ec6374c2ef9362a3df0b7463c958d05463fdaaccc7f9219a3b64393923125525292aacd5590fea42fc3fd87f71dfa1fe49b786b90ffa1fcc86c87ff0fa2140c9fc95991cd61b9c26b842723de45043b1854f0aa2398492d85df1c8e36c43da879b29e156663fd87ff0fee3bf48f053f9a6d20be41f493f918aa5662aacd0d90fe64dbc3fe87f7217e1fec0f38375006a0b7407287ff0fa2140c3fc936901fa06a491e91f12ab23764a2d8de121960d14a1d8c7319523d6c87c8e6b1f26354c70c4f5b8ffa1ffc28190bf0ff61fe47da8f5b24560bf4a9d9241254204ec7f052d78ffa3f747ac8ed7031636227adc7ff0a063ed41ba8f5aa6df43643ff87d10a061fe43f7936f27a61ee436c8ee91d5a1fdc96b863905ba3ceca0e82f1267a56d43ad8736a83b43643fc87ff26de1b6428187d11d5a3ba431c8f3b27a61fdc16e941d0f724b5c85f87fb273a2cd44b795c31b961fcc3f781c517fe2d9c57f875b0b3628dc9808efd23961d0cab58e491f02563c5a2915d19d6276c81f8a230c0e183c79f8db9214228ac91f94ad211a420c51f95071a9e4ef40f28f25176d4dbe3f987ef038a42fc3fd87fd01ca4dbc9148f8f2ada0e4c7d290df1dae43ec7ee908f02ce54129b7d0bf0ff64dbc62e8c5b18b23d9e0d49176a6df1fcc3fe80e50fde071486c87ff0fa2140c85f87fb0ff24dbc17c83891ece1fbc9b7926f0202405c3f94f678fee56cc31087a52542414483390b31ece4aa4ab59516a02f06a480b536f8ff242fc3fd87f321b21ffc3e8936f2b6618843fe9453221e1fd45a28f6915d24a847b98bd915fe327c72f896f2b86372c3f78bff16ce2e9c4ae95bd2a324cec966908d1ba2420c845932f254653dc8e081a90ff61ff4072913f038a0b746308d0118fa3b5c8ac8391234a50f28e0d0951666418ca6291c0a34b0ee41db8d8b2349443e3f78fef006a0b7c85f87fb0fe61ff407290d90ffe1fe49b7862128a61f44ad992a1038a443c76b8eb526d203f46fe8d4f194e32a40f88de9287555ee3fd934907720edc15194b6a6df1fcc85f90d90ffe1f442818bff0ff22cd43fb8bd915fe327c51b87fd01ca1fec72f8bb912de570c6e587ef16ce2e9c4ae8c612b7a5464966908d21063f943fa8ae91ed24cec84590911ba24dbc74194c5147e55ec59c942715e62d149de934f291e288c9af533b93b64cea7f2c7fb0ffa1fdc6308ed703ce0dd47f78fe51bc640cc7f787f70ff61ff46308ed706ea079c7f28de305ba4d2475e83b9076e) (q (ReplayFast.packedGroup 6 0x49a43409226a1632bfc8588f28a72b4e543f74ec79cbe3b1a774c7d11dd151167b591f49a7f34fc3ff94450ff61b3c3d18d45239e3ed43fc54459a7e1ffca2286d9239e1fe484d87f32b423514ad1863929b63ab43fb8efd24995116ad087f3037606a407e81a102ae34fc3ff91cf1a8a1ff4a22839321be1fe48c790fb233607d43fb90510f4a18847d45445ab421fcc0dd81a901fa06840ab94450fe6568407e8a2313b637148508d3f0ffe473c6a287f919622e9c5a28aff0ffa397c5dc94db17b24acc0dd8a611ed2321c3fb8b330c423dcca5a8a371c52370c8408a2b23ea424451f94151d064254a7c936b262a3cbc82e909f214642ac72c90791e662f449ad928b16ce0afca109298a9f31fe464387f716663da457f87f32b4203f451189db1b8a42845308d3f0ffe35148e787a51f6a370c84090911d0647d4a0a8a37145628fc87c87fd0c4235949e685af035253e46588ba71cbe03945dc81bb0342055c0aa94db17b23b5c7ee8ce30ed2332c07e81a929f237f4a148eb922d20c94654943a99972ba48a7813d1ede440c98a80291996463c5b381f1283246d2a22c7f5288a00d416f837503c647c2643c7f90fe61ff407281bb035234fc3ff91cf05ba321c3d286211aca31e469f87ff0ff2321c31091cf0f4a35147da90f90ffa1fcc6b282dd0b5e568407e81a929f232c407281bb0342055476b8fdd19c61da48f78029231e07c46518d4f28b638dc9628de31ca54b163b484e1258947be07e81a929f21fcc07281bb220605048f74c8785ba1fccad080fd037606a40d08155190e2cd42d78f690fe6568407e8a2313b637148508dcb035253e469f87ff239e35143fc8cb1174e2d1457f87fd1cbe2ee4a6d8bd925660f7c1ee81bb0342298495d8ae91b8242447418dc3145647d4a0a94c5213228dc51f914f2b0e3dbc82e93151b194aee3fe80fd035253e476b82dd01ca055c01a91271bfa440c7779169195209c495d83bf196a54fc09d90269a8b56843f981bb07d635129c1d38323c9370e4ed8dc2a29b1ae48a64d8385de0f7c6c15243a4861fd268bcbd91a2d458e8b187fe9adb1edc6b64ccb95fe2d1466587f89e572d545ab9269056219dc795942ca6cf1fbc4b791af26cd36366c690a4a2c71f3c319930ca5db1ffc31987cf0db2568a665caf31e5e2c1c84c8ccb20c62ce48519407215645849768e592b0e458a747d1ab28fd436683c8e58a85b4724a164d919b22354271ecbd91e6554760c1951caa3707d4a8d4d3f9a7e1fca7a0c7a50db24b6c7a04e698ff219b47344cbb8ff2187465d50038fee079c1739002a22f2cd43fb8e812ade2d545ab9269216a0ac488b91ccab4356843fc8e3d219a436435984731d1e187485f87fb1c4e34fc3f94e278ffe389c3ea955d21f21fcca9195b30fea4a841b4821b05be48c495485c128aa1cc4393842320d138f674787f30ff2568471e93d3217e1fec99690d92a860f843f781c50602187435785c10b361d6c935926f1e8e5244a41955319d6539c2148f010d32549c9ec8e8a9c7b1fbc3fe8e8f0fe638f407281c50712568485f87fb21b21fe430e94530fae331c9f283e1245d4f963ff8e2727ca56cc3d28d6520a21c9ca849517255249aa663c7fd2412140c3ff87f307c20f0c663931f20813a3ead090d90ff23a3ca7487f5217e1fec69c803506ea1fcc16f90cd0c3a06a469f8dfd28aa354c7c582c527353fbe3ff87b52b653a3e74787ef1fde070c6c74e8f8fde43643fc95a10c3a1f5c7f780b3217e1fec3f9806d038a3a3c750842905760afc15b95531fe61ff4a2980e5198e539c9058c809fdf43643eb87f92b42187485f87fb1fde548c3f992af24524162957d5a10ff23fbc86c87d70c3a1fbc71387ff0dca38a484386af0b82528c34987f5255e327c0d49570993f43643eb95a10ff23fbc71387ff0dca1874714908729461fd44b795c30fde46bc4ae8c9f211a45f42e086af0d264abc5758aff217e1fec87c95b32542548c3f987fd01ca44fc72f8bb9146e2f647b98ba71dae3f7475a876907224aa45118ceb2af628ac7b78b33147e541c5a28e4f1d0642544ed9077291e2bcc7978b0720ba486c8524fef9a7e1fca780c7f5006a0dd42cd86af1e021fbc7168fef293234e416f943521ba3f1415f91812aea45e2a93cc852a4d486ea038dfd262d3ae63fd83751d7156863fc90d92b42550c69f87f2aa871ffc2819542ab4342fc3fd90d90ffa568417c90f9243556863fb90bf0ff656843fe90d90ff21f5c7d1850305ba466c86f87f301ca3d6471580fd03764da4988918f190e378c0308ffb208e059ca874e2ba1be1ff48cd839304fa569c1e18f0121ba54c48a48e2a9f4742fc3fb87fd0ff656843ff90df07ca3e8aad0c7fd2b4242fc3fd93f90fe5568685f87fb2b42316462d8c5d1ecd56863fe87f92b42436466487d50c661fcc2e087f705ba140c85f87fb26d2321c76b929b1dc2482c75a92a91ed94a6e3fe87fb0ff23bd41ba87f50ec64a6a643c7f700c6321c8dc8de2990f1fdc0318c871fe533263fb87ff0ffa42fc3fd93130fe556863fe90d9217e1fecad090f905f2486aad0d5a10fde332417887ef016a39f2664c7f705ba5684664850321b21fe431987d50fde1ff43fb90bf0ff64e24a8792a121d25614ac6538998be4e22ac6c0470ffa0e4cac68c630386) (ReplayFast.packedGroup 6 0x3dd2896c76304be09748968e72aadf2d2485a90a72add518692987f504223f4c9f394610ed2508c7ae53bb834e4eea906d20d27914f1e31993c69a2f2ee43fe87fb174e397c68b50b38ffe17142df90b29c1f056470753a38c3a1ebca0891d98fee38043438e032ae6112c8ec4d17a6b6345a6ccc5af229e1d8c3fb95250f4a18847c893cd20c23662859d2db2165535e3fb8ce90f4a4f3470a94d72312107c2129525195a35349d1905a992700dc70095a8a78f4a9c89753518fde35449a88d6108524f1a691c4b51a4539ee3f7855f1cf5449682b90452a49431e86393971a994fce67f8cfb0a355386a7093f2aa9b378caa6540192da1fbc51b93f128024492795cf2b239a49727edc7fd01ba323c26d94110ed23f6c6498c97025936468a28d909d33418c82e8e98a5834b0498c82a326913a6694592378ffa2ee472f9236a4cf530c93355499dda55247388e98a60b38bc9824eef806a0b9c3fd8fe71dde317c0319003017e02627f3c7fb03ce3bbc6ea80d70272052c64b8fe723a53e0e0d48c8f1f0648f2a01c7fb0d8e00d40d4855f0eba135c097940324224e646f78d511a2a364a8b6c23303c645b2877c15921dd465e01a81a9020a04248cb4c898d8e0b9c9288c892aad43be0d480351bc23d0a97aca3725ea1fcc4f590ef240d371e6c49596a0af415c3fb4f75a0c62e9c3fd8f751b8d41b63f7896f235e41b2841cb330fee41748418d871d8943ce3fa85b90ff643cc26c92c2a4cf55249f89266a7cf494ca985267a9163a627d3c0b501663bd2a6dc9eb25ea536a6dccdb9285552de1db83b905220a54a5b52f593d6532497a8fa724cd36e66dc918527cd41263ff815920913f3e3fa874b0b721ebc7e753d18d8e4f427e7c7f50d3216047df4deba8d23cc282bc69920ad547e3d786990b02547a9ead11d27aa424a6b8c7ff22623d0c6b8828502de4c9a6dcc96d1b7237ac3f7543792da1fbc7c2943725e9445e3fa8f69166a4fcc88b55218ffe18a4a904fb78ffe142431c8fb69e1f2bfc76894b2a61b4a84986525f944628dc8a88aff0fe61fc4a158ed324bd41be9f8906f241d4286a0a90a0a4bf4fc492f8f0f1f9e3acc90793f128da4d4a850cf2f2142359a6d7cf6b1b5d4686a4b8f6aab87570c7b5525d968a501a738d05d29163dcc7385407a80e522c5a48daaa70f079c1ba938721a55696a0895032b4a4972ae2d5c52341558eab193d6a9672bfca5994f729ea3b4a9d9caff27ee4eca967d063259d5476a8e8fca98a33144a9c4e99a0c64a2c91b50e7a7e2483c58a8fcf21cd497692e87faa4d33a0ca968cab16aa2d5c9348e9927d551963ff87b90db23214a3254c182aa449ca60502da05a1ffa83fcf3122493f063fd86c71f8142f685e8e3d20fe2f348e590baa46f4d6c91b90d89b8f3b4c82e928b1b8e4d6c74091fd169255ac9f88dc922c2419c7489094a41f2bfc9074dc78ff62e9c6e350d9a156425486c536fa6de47f48558dc9210a41e2967d05d21464a2c855935b212a4b3a6e3d36f23fa55ac6e49067210b425471e8e5f176e4212743c7af1d0e37c2913cdbb226206ec27352e5a5ca17ea84cc76325dd55beab79085213238f485c922720fd36ee7a2855f226153b626994ed1af94b3683e9497259a47d451b8dbb1b8e3dc66e88f712a0d4ece77694f5276539c659a93f0a133426471e8e711b9236a45e68ec7217541fe7388da91b9155265a293aca9c35384aa48af520fd360e1c781bf1b05313e6278c52ab874bdcae18e6e9c7b2f4c71e509597a238f284ccbad177942f65d590bca5732bd495c4da997b236a2ab5cbd92ad542ae5ec90aa9ce32f6473853ada75a4262741ce83213153dea7b9094a9674eb484a5097a75a425a9d9d3b32965501ea038b3aa60b4c143f64eaf9d5e1fe2a23c315288d38660f08e18a1ef0b7c87b52b1a3da4ac2a53d4a70ffd4ffe1f193fea07b40f43ff5293a5261ffa9bcc36b26f153e6a7c87f4a3230f748c8540f82aa503a6b6c6bd1ad934e669c87f498a3314462b54bd98aa52f272cd4152102393a9aac7990f6a1e5a684cd091f0a4d52756cead25154ffe1869536a6d74dac8e48ed703e64ffa80ac6530caa396a681c6530caa17e28ddd1bb0ffd53063b182d929820424681959f005a16bc8c4860f1ddd35a67a68e451ad13c563b184270d723c542c687252331473e10882d5239d4ac69589014a9f308746814c8799621fea816c62f28094d565e48bcb23264d52a9bc2132a6d3ba677487fe9a47348c81650a1a69e4c52828c425228531b65b3928aa617164c985933298df31bc63650df8ffe1f3c65852bf8d9e4afa756d58720b94fbe839911d2409485e17592169eef1fdc3d08f769ae7530c6558d731f9e4fbc9f54dc79b8e28faa3cc4d328f14afe3e792bea1df3dc49a94fbf9f7e43baa6dd3531ee251a2821c7f705f60f0c7a59042a3230b6c0d59190a7a31c4c9e8555993b63bcaa17d217285e2022763cec71749522ea4595589f13378c16c82d098db31b4881503d87c20c0481e55a185da5682949c62125253a9e7538f88ab430b4c16851cf85d60b2a757ceaf0ffa38946f693c0a6f30dd48ce93789a8b10a47864ea989ae1d1c3ab8ea8a8db35cca364f29a5ea523a6b3caff282a4cbc76e94c3262a4bcc8f44e7b9cf6359a907d20f1671489e5e68b5516ae))) (q (q (ReplayFast.packedGroup 6 0x2ccc3d286211e5e4f348b592650f722d145dc8b330fee3dcca2e87ff0f4a2e9c7b489eb20ba4b3c84f8b671a2e415ca6e895d25e64614a7054cd8ff234fc3b184270fe64acc26d94cd1df61ffc8418fb102ae494469c945f174e46f42d78e611ed235646608a611446553c0aa920921da28dc57f914b1c76453c35c9189274e1ff45dc8d2b1f2a395c79f85df1cbe43ec91f95251b82386c6f19091282a2d14997959b16ce457c3108b3529864b3aacdc7cf2b364404a0b54cda99a420c3f98fb102ae4acc9288d3909b61ffc3b191bd0b5e39843a6874728be2e9c7b48a611446553c90490ed146e2bfc2ae85650902466489b925b1a56182479f8e47247e370470d9091282a4cbc3fc8f690ffe452c8dd87fd1772188472f8b35298655daa66c7f914c234fc4f5896d25ee5114a0a8aff0fe646f48418fb102ae4acc9288d390b5e1ffc3b189db299228dc511915128563b44aa78e59084e136c730874d0e8e517c5d38f692412452c71d914f0d7235b48c487fd177234ac72b86091e7e175472f8ed31dda55dc77d93a71f2a533467d90e312ba536c9129437279e2cd4873925d25d6345c84b8d78aaef1ffc6b6855d1ec255dc8dd86330c422d9c59a8b45259d3ec67d887f8a0171fdc3d28e73084e140c87e9395201611bc29991eb1a1a4fca7d8cd3f223e420c87687f30ffe2bfc0d48fb10fde25bc8d791d71f2e4bdca3a87d1021651145d3930f0fea2ba47b485af2052422c84887fd1772276c72f8c8b1a7e27ac7d8896f0fe606a43f791d71f2e042c3b187ff0fa24c3c3fa89db2992420c81487fd0b5e453c97b944521da2ba48458aff1ed2424488f8e3728ea2e9c08491af146e34045a28a2322a23dc4997895d18c24c649f78f6f2b0e4c1c7698f0f023a3bb473889fd213e41d468b93cf24b9322e3fb8b330f4a18847b98fef279a398c4ae92cd298a4e9c21293af168a51045b392cea74f16bc3b18efb274d398e3fb87a50fa216bc731874d0e8e572437291410ec61564ab08e47243a4d8ca0b51d18c66421c8e851098e9a16bc3ff91410a061d8c8c485df1c8e442431c91baa61f447c3b190830ffe1fcc0d48fb10fde475c3e88e371f2e04140858035261e00d416f87ff0fa21fcc3b181a91aaa340403787f70f4a188480495b328aa4a849b185c5084a322c68195a9202244446bb530fa93a479469c81dd0b5e5724a278e851cc61b9c30785e30bca4d8c9d78e4b1ea64c3c6c292ab21c13ec669f911f21061fcc3ff87630352109c35c8dbb1df63ec469f911f0ec6109c6dd84e31b02420c3f987ff03520b7c9a587d128b2464c7cb81bd0136028c08281091e4e4a84ad987f721963e229a5c427223e420c3f987ff0ec646f49a592cb0b5e46242f08e60a59734fc0d487ff223e1d8c2138dbb1df64b2c1ba803505be4e4435c8fed23c6432c8384fed8fee1e94310900922d634d495895a9249644448c48fed1d6e3c827d8c7f51f6216bc71d91890b2647fc28187d123263e5c08595c91cc61b9c73585df1d2e448c9ee51ff9a7e452c3fe8763084e447c6dd8efb0d723ec42288d5d0b5e44dca2f81a9237a4acc660934b1cc247fc7cc8e57092a549497e82dd1ff255940919306a3271ae43ff8d3f0ec6464c3ff87d10a061e943108fb51c5239ac93651938fee3bf49ca8f391cd653fa75bc0d71d6d34d670086591a69420e84187f8a7574eaca2f84db2565517e3678763275646f478850838ffe1fec3d186cf0fe606a4a3a91bd2566330426d92b70fea420c97694790f723edca2f87ef23ae3144904909b0fed420e69f87ff0fe61feca3a91bd2566136c36792b70fea276c6e28edf15d604146608a610f462e9457f81a913d62ee48419185095a464c86d9445282a393c9978fc30fde25bc8eb94c92412449c511946f2856437c8ba8ed316ce2d143fb8b3327623dcc967508397721ff469f87ff0fe61feca3a91bd2566136c36792b70fea00d44ed82df15d604146608a61174a28dc57f81a913d6420c5dc87fd0ffe1fcc3fd9475237a4acc26d86cf256e1fd401a89db1b8a2bac0828cc114c21e8c5d28a3715fe489c904918f224e437c7da8a2326ca45d45b3954f168a32843fb8b3327963dcc78a8e75288a454472c90a12a5a4b3c82e906317922f2c94591c506964d6c8f491c9214e4c5485552279a7e109c3b187ff0fe61feca3a91bd2566136c36792b70fea276c76f8aeb020a33045308ba515fe06a44f5934b244e36ec4b692f729925114a0a8e4f265e4b2c86f8b67203e1ffc3fd86cf0f4634fc0d492b70fea36ec9658fb50f86437c6b686b9084e00d416f87631a863b0c86591749d871fdc31092fb20123c5476191bb240636443758f991cc2114432e92e4a03f2f2c80f87f716663dcc6b98b45259d420e3f7896f23ae54e497b95c3299248248938a23288a4544a1590df05964d948ba94151cb23b447698b67168a0bcc65087f7166635cc84193ad27963dcc967909f25160de4684935b24be55ba7e1c7fb237a4acc26d92b70fea0b7c3b184271df634846dd8fc3205e449c8888ff0a15742ac7698dc927e241e45a48fff1c794b3ea9692cea03f432c8ba52cb8d72109c3b185070a123b6499c8f6d21fa53f46958cff19f6114487192cb203d336e7b78cdb26d531de9298e9321f231da821c15920853dd65d392a52a5a) (ReplayFast.packedGroup 6 0xa24928827d0fee1fe469f8d0b09ae1d8c0d4815928a23db43f7924b0b5e3b8c2e085bf0b8a109c73987f5264a390cab180351aae37746888d0d0ffa4024a888e871e3616bc3fa924b06de3624acb4f1b9e3614d42884f1b89ae3c6c8ce8dc69e173c2c69f8d0b09ae420c3b181a913d61fe45a292ff1abe4bbc3f987ef12de05648d79489268e4bdc08281092b8e2d9c81495110fee2ccc3fa909d0ff62e9c8158f730fea3da457f8ae91b5e511484590912a5a418c51b8cdd19b249944b7918525e6135c3e893931772276c85194c9144637447c2895d298a50fc83a905d239a483c94590b7216940ae3f984d70ec650cc95083c320561ff487c84b50b36344c26b87632b8a366c2a18db126c5344ea738d1326b6348a97fc7f91e1634fc685908303524bfc94887f720163db43f9535b8a5a13aa85ad0b526b63a0485c90bcab8f041478584d70ec606a43eb95c71d0a1cec3fd919d1c5a528cad293130ff9528e3fb94a32882496423b93af1c1e1ff2716c7fb0fea0b7c01a8e2d1f153db626b876302b252240d187ef1e8a109c73986b91eda479c866927b272a33ec2c987fd19fe150c29992bd07863434743851aa017342c0c98109020a042c3fc92ff25221fdc5b38f0b1a7e135c841876315fe1fcc51b90ed2a221fd4574914f1c02402c8d7909d23c24f8495083c30ffa2edc8f3859b12de3a6c97b944521163b6c8308f29149629349a7852926a13ca697b87f90fee3dcc5998b4514464544a83895d1e523dd2805cd0b03260424082810b1a7e135c84187630fde36ec35c900b21ed3e36a6c806f1f193b6e1e187fd1db63a746f64db1884a177c6d851e18ec6478437294d6a13b064c0858f0b09ae1d8c9d5909d1bb64f82948cf0b1a7e342c84181a905ba4a44788934329121fca9a1c4d70ec61fbc9a18e731eda3ce423794ff08d634447284f11a1063c2c685810b020a04240c987f32053135c3b195110fea40a484e8f111bb639da814c7fb26261ff481491e71986529a97fcf0b1a7e342c26b90830ec606a497f9477299a3c2c3f98d0b09ae1d8c3eb810b0e764674a0887fb0e6e3a140c98109020a1fe43fb86af210606a4a5f87f90b3633ac2fc8cbb0c3a367caba82bb226952fe3fe83c3297e3df437294d719761fd495482df006a38b4adb8f8aa8ef52243f954cd9a1634fc26b8f0b0ec64bfc84181a9299a1f5c26b87630216041408481931d0a504439b87fb28ee0ecc3fe92770fe55336a4487f29a17342c3f954fb873e3c0a685d0831a7e51ac0ac91bd256633043f7911f23c638146dd8f0b1a16420c0ac91e3198238147858d3f28d61fbc6dd911f237a1d8ca7d8f7d21f9342e3fc90f79c0a1fbc3b186b923ce4e543fe83c3297e4f8474287f50d2243da87ec7ef084e1fe435c90fd08a2342c7dd50518ec6414477d50838ff2420c69f94cd0ffe517489390290ffa397c26b87630b5e39843a687472b921b9c37287d113b62ee43f9945f174e3ec490489eb21da28dc6e19445232646bc8a08b671fde34fc7d89209299a449c3ff945d2b921b9437384d70ec616bc73087470e9a45045b39083232646bc51b87f314461f446e1915113d651148a790290ffa397c4ed8bb928be2e9c7b490ed15fe06a45a294c115d2422c848895d263241347b78f71265e5524769948f27de3e144b789fd13fe109c73584f722113fbe3fb8b330f4a18847b98fef279a398c9d3842712ba25bc9f792cd168a3cbc8448e4f259d45063ff91410fa2135c31991d1210e46ec34b92d8a327135c3f7855f2325449ea6684d70ec6420c3ff87d11c6e3ec40c987f302aa055c90481a90fea34e416f8035224e463c86992411aa6567c80487f90ffe1fdc3d287d12a9e18847da85c11c5234a416587ef013a53f2a2ec7f91a7e1ffc3f994cd09ae5174a2f8fb102aa055c86481930fa2482484187631b3216bc86484d70ec61ffc3e88e3703520b748c88f391b0a4f1c77487fd05f23af41b1837d070a4d0c63093191c2e353ca5b83b710965684a678db29b331fdc6cc87a50c4256cc78f87231f3e1ffc3e88fef0c421e948a085af09ae1d8c29685590a76346c223945526c610946d88e470bb63ef27cfcefb084a515490e84470cb2346c2998f9ea6871fbc2af9394a8bb1fcc7d8815502ae432484187ff20e21fdc3d2945d268642caa2ec7ff0fe63ec40aa81572192420c83887f5299a064c69c918f2b3e06a416f80352012135c3b187d11c6e1fe4aa7c7ff0fee1e9431095b31a064ac2a66c7f91a7e53344b792f713d61fcc8de90831f62055c95992511a7216bc3ff89db2992298451b8a2322a250acaa794451cb250543f791af09b6517c904914f28ba420c3f98fb102ae4acc9288d390b5e34fc8a78a6113d653344b792f7288a505457f91bd0ffe276ca648a3714464544a158ed12a9e39643f784db28be2e9c7b48cc102aa482416e8de3168a4a4462894cd0fde1fcc5a282dd21063ec40ab92b324a234e42d78d3f229e29844f5896f25ee5114a0a8aff237a1ffc3b189db299228dc511915128563b44aa78e59235e136ca2f8ba723f63da4660815503524bb43e787fd2a06257498c8ebd29b6561cab393b327ee53dc70c905d239a427ca038d1698a32d9c6288ae91da63bb49d68e7120c64a2c9b78d170db21ee48ae92fb0c0e48fc88b545d8fee)) (q (ReplayFast.packedGroup 6 0x9ec8ba919124a200a475591a323723fe46c4825b04960a4c146829524923faca1e8d4f21f24c3463b558bab161fda86fc1a90fea34e486f82df006a0dd4a7e94bb1b1232bc63a925126c14e463ff90830fea56bc2e587cf0b924b6c65887fb1a7249843f952b38fe61fd416f8e9321061fe401a938722364acc9c88d3924a231d481053918ffe1fd469f90831d261fe416f8035270e56bc66092b3020a52043fb81a920121e9426d924b0596418488d8d330ff64e443ff8e930a0e142476c5391a2d64e4466087f5006a0b7c6dd918f194209347e35391a722093469a8fc92222480a9c3c7f50ffe172c3e785c925b632c43fd9387241a1fda749ce930fe537861ba8eee9d271fe43ff8e932a1a1fdc3d28b331bc22ba484181a91a7e27ac6998f73279a43b49768b6728aa140c3e894751dd24a349478e290ff62e9c3fe8bb92a6a397c73591af168a482c4b7959325ee502ca22908b13b653246e892a3259e32ac4ae92049cd71b943fb87a50fde157c8668e6b254e4f147d09374a8ab4bb45b387ff1d2654343fb87a5210634cc9e68d3f1ee62ccc6f08ae9035229848de94550ff62e9c5a2930305e2475c9309209044645ac7c887b927aa1ff45dc8e5f2ab14c0e5a289eb0fee29843ff87a5279a3dcc59987ef12da4bdc98187b928ca33347dc5303a1da3704a22941525461ff45dc8e5f259e1d8c65589db2992109c35c8e1527d618142c69092a4171b943fb87a5219a4a9c9e28e0126eb549401b91ed2a8a4022953c6e509ae39ac7ce93d6aab327ac8768dc1292e5114a0a92a3259e556465554559d264eac3ff52ed8ffe420c6998e932a1a1fdc3d287cf20ae38a4ab992ed210e135c9478d071f3a194c90e9454a5db1ffc749950d0fee1e9482b8d5b25da1ff495387fb21061f3c6998e292ae63a3cac98ed70fde06f417895350d3206a469f92b309b6475c930920903ea0bf48dd937524164634ac8936d0f6e05a43b4911526063984214913d0e8e1d342748d2519ee383480655738fee1a643ff87a522aa1b942ba91630caa55caa86c7ff210606a416e87f91a6654343fd91912a8254343fd87ff21061fe469987cf25da1ff4a9a919b215a140c75491bb18ce1fbca0d8d011bf1550688d827b04fe494474a954109ae1f4477487fd1b064c6c98882cb0052468c12d824b23723fd4149828d052a49247f5943d271647c2633c50309ae1f3c6b6855f18ce11cc6ca92c919e942b63fe919b281e54d46c1919105ba06a49598cc109b649446f1918f215e42b4030819f02de05947f9918b02d63fdc9248123023e46347ec95031a9e1da4a94550da1061fe4a3a92a72566330408294809bc31fe43ff8e931bc21fdc3d29083042254340d482df006a40248f68e011ab63f9c3ff8de10fee1e94841950d03520b7c01a900923da51d4687874b21e246f495986a10bba179cad794fd09b61fbc24d8e610836403c27a92469fcf510cad782cb0fde3f9c3e8928d251e157c7358fa09fcf1fdc69f87ff0f4a420ca8681a905be00d480491ed1c021fbc20d8d6d0ff6356c3398fe72566330426d8fab256604146608dbb231e055c0ee824d28753eae7d587fb06ea52ec6c48c751dae494487d81dd194a3aec9f44fab8ffa1ee436c8df71f5651eaa21c7fb06ea06a416f80351bc21fdc80487ff0f4a420c108950d0f9e4bb48608e290ffa44442f185752a6a513c7788e8f04c243e4ac994429fcf06a416f80350fee40243ff87a5210654349b8911b0fde1fe43e790c128fe38a42ba91aa9bc3420c108803505be1ffc0d487f91a66378413d827f24a23a54aa094751dd21fec3fe919106ea360c6c48fe69bc3420c3fc8211006a0b7c0d4911b05a24bb417787fd1b12378495387fb23220dd48cd92511fcd4a9e3ff9475237a4afa749c7f30fea00d416f87ff210606a474984d70fa2437c95393450ff64e1c3fb928d251e548c87c92a10ffa54dc6c494609d271fd49598e93190e1ffc3fa92b3020a330474987f91bc61fdc69f908323aa56bc16f8211059641843f781a9006a40243d292a709b646f489894110f861d8c6b687f71cc246743a292b11b7a3802a08c7ff0d9e1fbc6b687f728224a0c39c8757233a1d249588f4d1c02196424b9462990f1fec69c925118ea408286fc7ff0a06420c3fa8211006a0b7c0d4911b05a2437c3fc92ed0ff634cc3fe8d89270e43d47e98ed70fee091412494532b2147560d487f505be00d4959810519823a4c6f187f720121ffc3d287f909b646f489890830f9e4bb43fe91d523ae49849048d39190d47563ff92a70fea084401a82df035247543fd94bb1a7231d49884e93a566136c8de913121061fd4108803505be1ffc0d4937122360b443fc87cf1a664bb43fe8de50fee1e948048d8923aa1fec87a83751fa63b5c7c582450492564474990f9277147563fb87ff0f9e1b3c8ea8739233a560c95891111f421a247664de58ffe420c3fa82df0422446c3e792b3020a136c66091bd006a06a464a87fb0d9e1ce48ce8de4a263420c3fa8211006a0b7c3ff81a92262135c28187d10abe1fbcac991bf2b5e4dc495393450ff64e1c69c87f719065484946928f021643e49509460a2633d1484187f505be1ffc8de92b3198244c426d9209231e34e43fd90df1942560c3b18e60a1bf446c86f87f8a1071fcc8418f0b050e) (ReplayFast.packedGroup 6 0x1ebc69987f91d26420c0d4815928d633048de911f23c6067c7818f452aa23a4c0ac911f237a06a474a87fb256e1fe48418d1d21de547c2dc90250ffa0f0c8cb8e771f9d5546aa885810e9643c4822911b2a2248e486b87fd204a4f447d685bd095637b47bf55518fde34fc7498159223e1fec3d7908303521fd416f803504225444aa890090c3a3b2c3fe875d24fe555436393230e8a4e7c95891d91c024a7c99050d78ff61d2c2c087af1c1e43e4a4390d71f7e12ac9fd50f18ff61d2c3d7861d2a3e555487887fd1c5e383ca5d90f91f9d3b2e30e87f505be420c10882d1035200d480487ef2aa234fc7498159223e1fec3d78e0f21f2435c76591491abe4764644929f0eba49fc99093a30d0a380a6afc7f51abe37547e48fc5222246748994c899d9618743fa82110fde1ebc8ec8c890d1e1a147018d310836531c89551d98c3a1fbc3d787cb0d0e1a443e291d91a62404420d866f1b2244aa95bcd331d26420c3f987f704fa056466092b728e231546b852b78fee056468e90ef0b72447c8de87fb204a1ff41e18e77256d34ce3fc8d33215a3b243f950ad9d26420c3fb90ad0fe534ce3f987f9210634cc74981a929f634fc0ac946b198246f40cf91190fde3d140df90ad0fee1e949b291251ab6106c7e9951b223646543dc8cd11f713f4e84187fb0e961b3c2c092bf272e3dfc88d5365a1063a4c85687f70f4a06a40ac819f037e3d1488c91bd28d634cca7d87f505be00d4108936520120b449f687fb204634e47e990f506ea474c7a1826127be32cc95883af25d245246a78673063238d2764c7a51abe3a4c0d494fb210634fc0ac946b198246f4856911f033e44643f78f45037e35b4764917b20023a4c0ac911f0f4a420c0d487cf0d32546ca3f9393005e11c423687fd228635fc17d8cd522aa3e1c8fc92a90ed24024a779590a003446c800875d096a321494293931d624bc421087c329d648748a1517b9a724dec8a48f429d93420c3d28d5f035238e43fa82df006a08447648d891ba9400616b90230ffa465480094ef075e45ec7bd923b2a8d465616b902302b21ff41e182fb29de46547bd93e71fbe45240fa9310aa37056488f8d330f9e1acc683939308e211b43fe8d7f0786400417d8f870ed24f9c8a4931b2a364c429f6c7cf0fee4fb493f8d2d1e814fb636787cf0fea08443fb87a527da1b3c3e787f50a0e142494a8fdaa7db4fb4644868f0d0a3e848084c898fea3f6e6c48ef1233a3f146ea82451fb542b60ac911f237a34743e790ef0b724afc9c990ad0ff543be68e81a91d2a1fd464a90ef232e1fec62a8c890ff93a4e7498d5f21061fe46f291d728ea1fcc3fd959326f616bc3fc91d728ea1fec7498d5f1bca420c69f87f32b2648a46a787ff1a66140c77487fd1af61fdca29908f0ed23b5c3e895b326da3c7c37287b712de4bdc4f594451c522ccc9bd8cd92b0e337493295350fde2ee45d391bb09ae36bc8d78b45230a39844ed87470e9a53246e89089259e420c7498d5f0ff2475ca3a87fb1bca1fccac9937b24521fbca2195aea59f2ba495192cf210e36fc3548e0d2996156427552cf96ce4b3c655895d240935ee8418e931abe1fe48eb94750ff637943f9959326f61fbc1788d7b2a194dee3fa82df006a08449bd51d78fe6420c6f287ef05e2506c3ff87f91a663a4c6af81a91a7e564c91491d72a723a546a7920902aa088c26d81ef2a9a1fdc3d2916b25421ee43db87fd270a38e47c88ed703b20bf49b69591231a1da40b49271222a02e405b8429227a093c68f84e91a4a3fac68c904f0ce63c642b48f771e5a32fca578d6b1ef54e1611187f505be4e126f2c7ff21061fe46998d3f1d261fcc6f284d728ea562c2af87fb21be54343fb8f1f219a1b9482850dfa1061fd410890de9bcb37942d78de524963a4c3ff87f90fe606a474a81051982420c3fa82df006a4e1ca4082cb0fee1e941268ec89bcb34fc74987ff0ff21fcc0d48e9509b646f48418d33168a4bcc66e8cd91bca1fdc5998f73272238e4932957316ce4cfc16f8ae91c7e1ffc3f993ab272138fe5d38e3f17721d74a3286d9213538fe5309497288a505483e947d254628dc9678e3f19554cfe69f87ff1d261fe48418d330fe637949c8957316ce336466e87f71c7249947b98b3303523a5426d91bd14c22d148c28d5f22364cfc5d38c7515d24984451955917721d7484d9464a4c3298469f8e930ffe1fe44f590830fe634cc6f293912ae649844b692f71abe06a474a87f71c72446c63a8ae9267e2e9c5b38cd919ba49947b987a5166646f45a2918524262ee48768dc1288a505495192cf1956276c779509ba13610849048dbb1df54cfe3ff87f327564e42930d26104464cfa63ac105035200d4a5d8d8918ea37549288ca1287555ce3fb87ff0f9e55cc7148e8ea7233a4c3ff87f31bca1fdc3d290831abe06a43fa82df006a08447648d891ba93b2687a8fc91f8a1fec888919d095a3b226f2c1a91d2a0414660950d1bc63792749ce930ffe420c3fc8d33272251d43fd958b0fde16bc925908303521fd464a82df006a0dd4ad787f719661a143d29288a7231fe474993911d2616bc95953918fde16bc9c8558ba8ea1fec3ff90831a66140c77487d109ae492c3f990df0b6e16f4ac5888d0b721ff48418d830ff6503ca9a924b03520b748978d7b189e)))) (q (q (ReplayFast.packedGroup 6 0x4ade3f7841b256e44aa68ec7f90fe634743fb93c11c1e330469f875d210643cc26b8e9329124f449ec94671bd94f467498d1d0fee383c66093d327a250cc84190f322360f0c69f8f4505be1fd4a4481592aea4f04311889329ce43e4185830126ae152c87587ab24961fd49ab87c71bee1d7426b906105e23bac6a88e250b224caca54524b858e492c89493fd037a5364037808b04b202c29fec75d27fa1d1c9ab87c71bee135c66f87ab1f66114477591450d5a52c47e650eb998234fc7078e9327a2539c180908321e6446c16f87f521f24d5c2a2875d21d60c2c7a28d1d0fee52246fb81592782224c82284d71d5e0b1c894904b037a53640378e2f01163bfc81c80b10af647cc94b913ca097420c879911b05be34fc7498d1d0fee383c66093d10fea539c75782c724961d7418090f926ae152c7a294891bee135c8258cde9dd73ecc3ae84d708a23bac7368e4d228a12dc69e84ea99bf35442c894a89d5f330469f8e0f1d264f44a738301210643cc88d82df0fea43e49ab854b0eba34743fb93d328660e6c7a294891bee0f0c0ac95752782224c82284d720c20bc47578d3f2106383c66084d705e21d7466f8e7a9d5f3544757857b1aa63bac77f8e331c5e49e2a73ce93210643cc88d815929ce0b1c1118e9b037a5274a6c806f011609640584e9b9982420c7078d3f0eba43cca7382c7249634743fb93d327a23a4ca19911b07863d1416f87f5291237dc0ac9575190a135c8258d510b223a6c95e94a8a0973a4c68e87f71c1e33049e993d12866420c879948908a2412aa73cd1d0fee383c66093d327a2539c69f8e9328660ef484190f322360b8c16b83c107863d1416f87f5291237dc0ac95752782188c642875d09ae418417888531d4e042c890942e9d4f3a9c6a885911d364af499594a89d4f32143ae84d719be112c2288eeb1d4e4c94786854b0a6a339c73653c18fe64f447078d1d0fee420c879911b05be1fd46428cc11a7e1d748228f4509ae3a4c0ac94891bee4f049ec946727ad4f067d995750fee4f4c7458e011c464f0477087ad0f56418443986ad207a4a1c163924b27fa1d1c7bc5489a23606a43f782f1291206f49d081051f1937de64284d7219a106c6fb8cd119de48e699593c4a7a3383c84190f322360b7c3fa90451a3a1fdc66087fb0d8e399c3d793d10e96160491c8f7f1bda16f47df4e0f8ff21fcc7498e0f210634fc66084d71b06426484190f322360b7c3fa87fd1d26383c17d8d1d02b20f0c6c195a7208a3d1469f8cc109ae410c6ad841b225a0b1c98d91491dae54c48c68769271944b68418d3f1d26383c3fe8cc105f6360c1e184d72259383e3fc87fd0fe61fec84190f322360b7c3fa8d1d24721fdc3d790451d2605647078ce90c3e224c7a590d7277e521c6a991389c1f34743fb87fb0f5e420c879911b05be1fd47498e391c1e43e4a43916f09563dfa71cc2df0fea1fec2c0874b0d9e38e49cb8f7ea1e71fe43f98d1d0fee43cc66094e90fde4cc43eb85b90eba3a4c9a392572a4d43ce74990f320464cc468e87f71982420c0d487f51a720b7c01a821106ea0b4487a87f905d60bbc13293d30fe646a4a1983bd27be50bc928914926f6035c0a5812ca1e74cc43ae8cc10fae34743fb84d7210606a43fd90f32b561b1ca798e670f5e0b7c01a9371264640243fc87ef1966187493f8473219a44449588d4d23664a047008ced18e14cc63f98d1d0fee4cc468e87f71d26330484181a927da569c63f8d8329d21fe29f6c7f91a3a1fdc66084d71d2606a49f694e91a0a4afa9f6c7fb0ffa34743fb8e9302b20f0c7438cc11e8a135c84181a90fea0b7c01a821126e24ffc80493ed2626383c87c8d891abd4fb63fa821105a21ff43fb93ed191243e47074d8382b21fbc0de8d8298ff1fd463f937aa6271fec3678d891abd34763f98cc121063a4c68e87d702b21fe49898e9302b233048418d1d0fae135c0d48f6525861fec81183b3250e4d64113810b060244848d681a325d2485a7b2c75d1982420c7498d1d05ba135c0d487f5192a00d410887fb235a1b1c9918f651966092c0ed91b71bbe04147c153138ffa0f0c98991972b621fec2dc86331cee4124abc55b1a1061fe47498159198234743eb82dd09ae0f0c98987fb1cee56c493987ef232e16e46ff92dd1c2239e49aa8c66a32f420c7498d1d26261fec1e181590fea465c9ff85c11d261fd401a9083198234743eb8e772b623bc48ce8f829e8b3304749908303523d142af87f30fde506c1789489020a1fe470295810fee54ac30e93371f1a446aa95ce93210633042af87ef28361fcc0d49489020a54ac3fa8e050b5e135c29d93471e8a14f40ac87f92b0240946c1875d24ae1fdc74294e70ac2556c3a385590e9a3d3490e94ab1f3a55d417891ed1c5e52f489482c71f22544c67290569f1b3e348944d83a0461fbca0d81a92912041470282f12452564c3fe95a70786360c17d95311a9e4ba41c0949f00de514498d949aab035604ace50258fee1fec3fa90250ffa4afc822923919e2435c71c9524a57f1fdc3fd92bf21e1330666087f2a56f126ca7e4cc19d2633043fc92b71a66420c0d48d3f02b251ac88f819f1e06446499387ef1e8a0f0c3fe93df0b36419435c85af20324ccc25a84511c294f7e81187f505be00d410893df21e933063f992b70ff6) (q (ReplayFast.packedGroup 6 0xfac1f283e90ff235445d387fb0ffe35b42138e650c4238a44ed87f30ec606a43fa82df006a40243d28edf15d61ff47da87fd0fe634fc74983eb07ca0fa43fc8d510ff6503c69c8ba70d721ffc6b684271cca18847148f73168a276c6e287630fea00d476f82df15d627ac284940d26723b647a78d53274a34ec3c08d4b0b1a461c63290930aba436ca229415254650043fa81e7215e46049bb5401966654b4a0090a11b2e11fc5b393b724c63eea7dacfb523763ea487c8d730ff6503c3fa83751a7200d416f81e724863bf46f18ebd26ee463c6a5918922923bda6b9cd73037a32bc6aa81571bce4ce476c90651cc2340c2ae90111a8e34da6b9cb330ffe1fe46b686211ee62d1457f89eb12da4bdca649445282a4a8c997952d1ae6500482e89fd13fe461488e909f09fa13dc70192371c1231b2a3ac7ef12de06f4a3a92f70ff651141ba940f1f8a41c45998b67214229840cb8f1f191e1b948f88f8b03c6479482f8d55278532be3fa83751a7200d40d482df2706494465791f0a8032bfc6e290db288a505499787f91ee62d144b694c927d635cc769905d213e48dca6e8b4912ba5002850c7f91ee62d145d387fb146e1fcca0a92a32a5a418c91b928b20ba428451191509f8b34e492191f6a0e31d8c3fa803505be0afc16285c1253241c47e28caf256231ac9da8dcf1a9d503628385091afe3d3aa7cd09f246d39963fc8e650fde1fdc0d48e9307ca1ff41f483eb28ea1fec69c94f90fe647de6809310a8eb1ffca3a86cf1962482428385090fe647dca06526795fe4cbc3fe87fb1cbe2e9c59a8bb91e5e3b4c741926720c6458475692369ccb1fe43fe87f71d260f943ff83eb1cca32543fd8cb126fa14246be88790a0e560c88890c4ab073a4c1f287ff0d9e1fd416f83e907d6560c2df8740a6fb3a4c1f287f70ffa399464a87fb0ffe0fac65885090a0e1b3c1f48f4e9ccb1fdc3fa803503520b7c74983e907ca0fac3b18d510ff641c41ba81e726ee3bf416093831aaa0184a768e650132540c75e937c9aa31ffc3678cb10a0e1424a768f4e9d273a4c3f94e018fee38046a891ed1ac237cc7a44e939d263474143828924a209f43fb87f905163d1469f8cc109ae420c0d4815928a2068c3f790cd27fe1d749e98c851bee53946a28e051aae056413e87f70512381493a900502da37c26abcd571d16519ca554e8b9a7e33047a28e931a3a09f43fb93ff050e06a414494510fde1fe49e98df71c023214866828b1d1647b4aa28e2f260a46e47028d5724713516114875d1aa635148d154e58fee1feca729112a7a73a4c68e827d0fee1fe466093ff27a606a4143828924a205640d181bf2776420c3fa82df006a0844733902321ea0dd48e98cb3215249d418d91da9ccf34fc9ff875d1d26347414381a9051251443f7827d0fee1fe466084d70ff61b1c73387af1d12519c940857927ad3a2616f9083042234fc6608e931a3a0a2c13e87f7050e0a2492881a928a21fbc3fc93ff0ff61ebc74482cb20c21b1c01a90091e8a388c16f9083042234fc6608e931a3a0a2c13e87f7050e0a2492881a928a21fbc3fc93ff0ff61ebc01a900906de4ac433894029c47388c66b92b72806152c8ce90ce9c471fdc3fd87af0ff2388c70088892562406c8ce8fc09d131fec363875d09ae3a249919402a7ff06a47498d1d050e0a249288159034606fca2887ef277609f43fb87f91e8a34fc66084d721061ff41e193ff29d23a1c81182fb26364c4498e80292346455c214918d1b02138c8ee87692b22096c7c88c93283e410a743d3ff0ffa3a4c68e827d0fee05641e18e8719821fe414381a9051251443f790cd21061fec3a58581271e45bc88390f91dca48cca6a538f8ff63a4c68e827d0fee0a1c0d4828928a21fbc66087f927fe53a43fe815907863a1c86692510516420c9c792e1242212ac90091291efe420c7498d1d04fa1fdc14381a9051251443f78cc10ff24ffca7487fd24a24b84908920122524c74abc8e931a3a1fe413e93ff0ff61fdc2c0874b0ffa05641e18e8719820a1c0d4828928a21fbc86692510516135c84187d11c720e743678db526fe4b7c9cb9211289a354c0148eab218e334c6c4922d243155e60ac81a3037e4eec7a284d720c255e43fe83c3070e0c341b190411daa32f49198dd71c0a096c8d15579a7fe3a4c68e827d0fee1fec2c087fd02b20f0c7438cc10ff20a1c0d4828928a21fbc866925105163d149709211095648049958e052af2354c01491a30a96334cad484290cae3e6a7bfcf7f0595324e27d9102a71f1fdc2c084d70da61b44772932b257a4f149c78c92a7ff06a4749908327fe569c63f53ff83521fd416f8e931a3a09f43fb803521061ff49ff8cc1042205641e18e870ff20a1c14494510fde433492893bb05163d1469f84d70ff650c416591cf1f8e357c66e8cd905961fec3fa87fd078606a4a2887ef24a243e444d8ee51aa61084703944d1df6038c91a8769207641ac1228da49abf1fec0d490831d26330468e828b04fa0a243fc828724a251440ac93bb0ffa1fdc1e18e870fea0b7c01a93ff2862084416591cf1f8e36246af4fc78ffa1fd41e187ef1f8e356c81094fd1b12126c06680cf1e4636827e3c7f504221ff43fb8e012b5244442bf8fc71aa2092c12482451aba511c9718dd4a8631fec26b87d72861) (ReplayFast.packedGroup 6 0x4a642149061057a469a75ec7fd1d7a2d143fc87fb1cbe2e9c5dc83eb1a9e4c1ca49812b058a27f45b38f8525a65522ae0ce651a7e27ac74983e50ffe0fa43fc83eb1e2e370c3fe82dd13b616bc3b18e611cae25bca6487ef1e6a1fec71b9503035257048a09103025e48443f987fd057a31a477a82a32b1148469088299052e3e9a908ce9307d634fc3b183e50ffe0fa47328f350ff638dc0d4812f24220b7478b90090b5e398472b87ef0fe634040de874d0e8e540c3d287fd281e482472991bb1e123ea491087b71a4e3be47a68f1d2312396c3288429255244448099240a2e32ccc9e691711c5e111ca5d895d282e2ba49669363084a422c95194c50c0e17549d3952d0bb241748498e9f2ac2427c836920514c248dc769906f29b9501e82e940729f13fd63fd8ff71fea0a8c1509249287941be8378b48a2e316bc3ff87631cc247b48b89363281a40547d44fa79f4e02628a0ce651ed22bfca2290ed1d260fac1f483e50ffe1ff43f992ab15d2422c8488d01037a1d8c79a87fb168a1fe4a078a371cbe2e9c2d78bb9032e06445309415265e288c8a8942b1da655245b382c52412450272bc74d0e8e1e942d78763084e35b435c91891df2395c30485d5228e45349d38d210aba35a278bcf171a7e135c5308b3513d643b47328e9307d20fac1f287ff0ec63cd45d387fb13b616bc7b48aff07be0f743fc8b45229e570c01a802f15d2561c6e090912a5a497c7328f6915fe34fc4f590ed09ae298474983e50ffe0fa4ae1803515d2370484887f70ffa0fac3b18f350ff61fcca0780291bc616bc3fc914f168a28dc4ed94ed084e38ec6aa92a921f6352c0ef9013292e4134162944514462d9ca0a91512856499a92fc96f25ee532492f944516925054a62905d213e537491b55c39cca16bc69f87f9229e2d1426b8a6109b61fdc74983e50ffe0fa43fe83eb0ec63cd43fd87f3281e28dc0d489db07be0f744f591032b8639942d78d3f0ff2453c5a284d714c21fdc74983e50ffe0fa43fe83eb0ec63cd43fd87f3281e28dc0d489db13d653b42138d550a123d4c8c4929d0c1e525c8d0904d14462d9ca2291511cb25054a15926715d2079ca1d55c38fde25bc68092f72b865324511944522a23964a0a942b1d062ba41ba81e72706513c307905323123564acf93109d072cd47978e830fe62e9c3fd83eb24be499ca458b4916ce427c15f923718d2561ca6e4f179a7e3a4c1f583e907ca1ffc3fe8e650fe61fdc9558ae90ec63cd42d795030ff638dc75e82dd166a503c4f590ed146e2e9c4ed8f6915fe1fe45a2914f1b86511484590911e2e00dc01780292b0e378ca9692c7166a3da457f8ae921da1ffc3b18f871b86511484590912a5a1b9c3728f350ff616bc7308a37174e276c21386b91cae413451191511ee2531482e909f246e4a2c5b391ab22024912963c7ef12de47dca648a2303be45447b894c520ba427c91b928b16ce0b1496395669e2f1fdc16e81a91e2e36247328d3f1d260fac1f483e50ffe1ff43fb87631f0e16bc730874d0e8e3cd43fd8e372a0606a4770879b0eee3bd46f987f90b5e1d8c2139189263218247b090fc9be74c643f74f179cca3da457f8d3f1d260fac1f483e50ffe1ff43f987f725562ba44f590ed0ec63e1c3fc8dc3288a422c84885af229e2d1479a95030ff638dc7308a3713b63c5c6f987ef12de0b148d78b6720e537ce7328f6915fe34fc74983eb07d20f943ff87fd0fe61fdc9558ae913d643b43b18f870ff2370ca22908b21222d1479a87fb1c6e16bc7309503166a28dc5d389db07be0f7478b896f299237cc0ca8a611446505492f926922a25314a458b492856427c76992371e5653726f9c7fd1cca16bc74983e50ffe0fa469f83eb0ec63cd43fd87f3281e1fdc3fc8a371f0e540c7308e3725562d144f58dc3288a3da457f8ae921da422c8488f170fde06f46809209235e25bc8a789db22822d9c839ca3712ba4b348399266a283399474983e907d60f943ff87631e6a16bca8187fd0ff638dc75e8e610e9a1d1c7c386e70dca0b740d482c3228206847fa9251292637ca904c7631d260fac1f4950305ba06a41f287ff2412140ca0681a11aa610949288de303be394c8d34f179d260f943ff83e91cca370c3a686e70dca1fdc16e8b3503520fac3b18f35174e1fec2d787fd07be0f742138e3b1ada46242c68ff71fea3be42ef8f17144638bc92491511c823fa4a83921116aa531481b952d20ba142484f91b318da48da955c7631e6a16bc3fd8f870dca3984a0785e10ff2414e16e87631e6a1fec2d793632312505c2148d55270646dc6a58de320a6394c9554e659d260f943ff8e651dbe18843fc4edf9dbe1ff46578e9307ca1ffca3a87fb0d9e0fac8728e6509b24b6c86187f8a8eb3b7c3fe8caf1d260fac1f283e91cca38a43ff87fb0d9e51d2657c1a90fea0b7c01a8e930fe632bc0ab8d890fea00d416f821121ea0dd43f981a907be0f749bd8dd501ae0efca04812c9bab1fcc6ea80dd191e0634a8e5475a05a3d3a76fc7f31a7e1d8c0d487f505be399401a90091d260f943ff87a51dbe2bac3fe83e907d61fe43108e2928ea3a4c1f287f907d20fac6a887fb1f6a53b46aa8cae9f6b34fc74983eb07ca0fa43fc8d510ff639943f987630ffa3ed45308195031e464c73995b31bce32ba7dacd3f1d26))) (q (q (ReplayFast.packedGroup 6 0x1fe496a82dd1fee06a492690f91fea00d4574895d292e5114876908b0ffe188471487fb0fe63c5c8cd80292622355499586e5006e4f145309415254642bc8fb896d1d1e2d9c72f8ba7168a2ee49d4940f2542494c98b95491446451c798540f8ff23a4c1f28ff71a7e27ac4ae9497288a0fac3ff86211c5239941f492d50ff61ff43f98f1723360f741ef82dd0352493487c8ff500524c446aa932b0dca00dc9e28a61282a00d457493a921da422c951940f1bc6463c9fa8e331afa42bc8fb896d1d1e2d9c0178a371cbe2e9c5a28bb91dae4dcc35c8e6921fe55244ed9187212650946f54ed78ff23a4c1f28ff7292e51141f587ff0c4238a473283e925aa1fec3fe87f31e2e466c1ee83df05ba06a492690f91fea00a49888d5526561b9401b93c514c2505401a8ae9275243b484592a3005e42bc76b8e8f16ce397c5d38b4517723b4c6ef95491ba635d43b486711d4656428a3c9db25e949363fc8e9307ca3fdc1f583e91cca1ffc3108e29205a4caca5ad4b52499377e78b8e9307d60f941f48e650ff24b543fd87fd23360b747fb87f3281e06a43ff86210f4a397c5d38b4517724c446ef90af006a2ba47699549162a35d42ec85d5228d3fde74983eb07ca0fa473287f925aa1fec78b87fd0fee466c7fb91b10fde00a48fb87f2a36346c43fc8e9307ca3fdc0148f170fee1ff41f583e91cca4b543fd919b09a61ffc26c8e4b10f21ff43f993111aaa16bc6be8d7f2616374a8d8d1b11fee00a401781a9006e3c5c3fb87fd1d260fac1f283e91cca1fe496a87fb23360b741ee87f3281e4c448c78de300c2477c3fc92d50fe61fdc8578d550ffe559465c8f8721f21b94373932b278a43fa7c3c7631f0d43fe3fd87fd1dae1d8c71b90ff1dea3904ac883b702460e048b951b19fee00a474983e50ffe1fe401b8f170fee1ff41f583e91cca4b543fd919b0b7218cc8d887f3262249246aa88791afe35f49858dd2a49339943fc8e9307ca1ffc7fb8037236200a478b87f70ffa0fac1f492d50ff6466c3f993111aaa35fc3b18f869fef3c5c3fb87fd1d260fac1f283e91cca1fe496a87fb23363fdc74983dd07be3c5c1f583e507d239943fc92d52492136c0d48de115d21fdc3fe87fb233635b4a0d91f70fe535b6924895d144635b45b3896d0ff23a4c1f287fd07d60fa473292d50ff6397c5d38b451e2e2ee48e18d3f09ae29844f591a1292e47d4a0a90812546276c8268e9307d20f941f58a3725ea4544a1593a91e6255227fbc7ef283647dc3f94ff9a83647da6f0c7f70ff608446f04d6d9d260f943ff8d3f0ff235b492481a909ae29844ed84d910f2136c78b87f70ffa0fac1f48e6525aa1fec8cd82dd166a2e9c5a283df07ba27ac2dc82c512ba3fe47fb9497234241345118c6f1c5e01848fa9081253a50546bf8dd30fe628dc9bc91630e8e1d3498891511dde323c3da941b28562ba479e934112da4a94655926920ba536c84f907f227648da924c1a91e2e1fdc3fe8e9307d60f941f48e650ff24b543fd919b05ba0f7c1ee8ff91fee3624924806124a231bc3b185af1c6e540c98491f11fd208a48db81e503e6094c7f5529d8a124a7296ac7ff25aa32c42de85b725b53c5e74983e50ffe3c5c1f48e6507d61d8c79a8ba70ff6276c2d78f6915fe1fe45a28621229e18cc31b8639166a2d9ca0b8dd326c6370c3038f3f0bc23dac6d7923f1df200bcac394c50ffe16bc3b18dd3282e4d8c2ef85e11e7e370c79a87fb199a2cd45d38f6915fe4f745308dc123ea4244a0a8e98a98b53146e18f6b23e9531684590912a5a418c91b928b20ba5314a83895d14464d9a74cd52d298a3a6277ccd3f13d63a4c1f287ff07d239944ed87f91e2e18843fb83eb0c6e16bc31c924d0ec6505c9b18d7d2a063cd43fd8e371ba61d343c3877b1df225bc3f791af1b8636bc79f863316ce453c5a28f6915fe5114845909120e53be616e8e9307ca1ffc1f48e6503520fac3b18f350ff61ff41ef83dd1ada3be47fc8ff7249238bca2b8e409b8b28dca158a2322a13c5e74983eb07ca3c5c71487ff0f4a28dc1f48d3f1cca276c6e287631e6a2e9c3fd85af1ed22bfc4f587f9168a3dcc8a794b51cc2135c26c8d7d14c24b6ca028fa91b865114a3e9415212232b47328f6915fe3a4c1f287ff07d234fc4ed8dc509ae29846e1947d212227aca22941521f23dcc3fe83eb0ec63cd43fd8a3703522e9c76882dd1cca3da457f8e9307ca1ffc1f48d3f13b6371426b8a611b8651f484889eb288a505487c94b5146e1ff41f587631e6a1fec72f81a9174e2ee41ef83dd28422d9c8268ff5006a2ba499795491da650ac51191509da31fbc4b791af2992288c8a8942b1da252cc4ae92c129b62ba49d991cd1e62501a656cb33195a4874a9692f3230a340c21387ef12de46bca648a2327d63e14797935312ba417490790b1213e2d246d592369cc3399478b8e9307ca1ffc3fc94b51ee62d141f587a51a7e27ac8768a370fe60fa40d487631e6a2e9c3fd89db0b5e2bfc1ef83dd1cc2370c3a3874d288a395c3f7896f235e45c469f89eb1d260f943ff83e91cca276c78b87f90b5e1d8c7308e5712de53243f987ef037a0fac6e194451e6a1fec71b9503229e1ff4a0790ed146e3da457f92ab1a022ba484590912b8200bc0148f6f1bc6352c51181df22a23dc49978ebd1d1a) (ReplayFast.packedGroup 4 0x417484f9237251653745b38b490b720b0c15c907f15d200d4abf876320124c448608d550bc6374a8cdc7f91d260f9492683eb07d2399496a87fb1e2e1fcc3fe87ef23363fe2926c7f91d260f947fb87ff0c421e947328d3f13d606a49269497279a40b453095731b72276c82693eb2b2a461488e8e0127a936e68168a612ae634fc4ae9497146e27ac4ed904d1b7140b674983e50ffe34fc1f583e91cca1fe47fb924d0c4240b437290f90f4a4f340d487f31c524b543fd8f170ffa135c0cb8195031e140c86695b30abe4f5c95e8d6526564f14210916724a6482c01b854f0aa2338477d9103248e1da43ab8d1523da423c72284ed1bea1ab47898f9aaae734fc4f58e9307d60f941f48e650ff22d147fb87ff12ba4934a4b86212ae62d9ca2287a5279a2ccc83e81a9146e1fcc7b992d5174e1fec78b87fd28fa5054952952d20c648dc945905d19562ba476e82df006a08441ba89db2572362480492b1209a502c33992f512da55c466d94d2a5eb288c97a502d8ffe1884714902d265652d2926cf171a7e3a4c1f583e507d239943fc92d50ff61ff48cd82dd03523fdc3f987ff0c4238a41ef83dd13d6525c92690f90dca3fd401b802923ee4c444b68d5526564f14530908b1b8a276ca64508b9d260f741ef87fd1a7e0fac1f283e91cca)) (q (ReplayFast.packedGroup 3 0x3fdc69f89eb249a25bc97b944521da3c5c3f995931cca1ffc31087a523364f34a0589db2992374484481a916661fbc8d79229146e0fac7148f7307d24b545d387fb168a1ff44ae9205254a54b46ba946914c2135c0cb85032b66514c78f8d650dca494c9f38d4f0ed2418ca0d83e50ffe18841f582c3058a421ca4d8d072622194caa594bca0c72d9c8319237251641746558ae91c6e095c128803522da513a6bad19b16662d143fc8ff71ee63a4c1f28d3f13d649344b792f7288a43b478b87f32b2639943ff86210f4a4f34a0589db2992374484492a52a5a1fbca0d81a91aea0fac1f492d5174e1fec3fe92b92986) (ReplayFast.packedGroup 2 0xfe21fb474983e50ffe3fdc36c83eb28f21e9494987f8a8f351e43fb87f91d260f943ff8ff70db20fa41f595a30c6e18e477e924ea8f33a4c1f583e907ca1ffc7fb87fb28f21e8c36c87f90f723edc97384d91e9d3fde3fc8e9307ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000008000004090001000000000000000084000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000008000004090001000000000000000084000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000008000004090001000000000000000084000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 86, 91, 156, 172, 175, 182, 207, 235] 0x80000008000004090001000000000000000084000000810200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
