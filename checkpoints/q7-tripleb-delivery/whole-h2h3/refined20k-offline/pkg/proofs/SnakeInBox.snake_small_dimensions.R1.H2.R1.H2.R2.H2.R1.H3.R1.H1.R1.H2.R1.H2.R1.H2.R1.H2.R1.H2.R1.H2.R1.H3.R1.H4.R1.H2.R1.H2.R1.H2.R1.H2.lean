import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232462889)) (.fork (leaf 0x1b616c2981b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b43284d) (leaf 0x114621440))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x10d1a7)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234467891)) (.fork (leaf 0xea1a432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d432855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc8589310)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1be17c2d84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x87)) (.fork (leaf 0x1ae2644b893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc29833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1942a845)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x20220430841) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1742d855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a2644a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728e3)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021e43b839) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122894)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0xd619431823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22844c889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc157b2f4)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec3686b) (leaf 0x134838))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023f44087d)) (.fork (leaf 0x14227c48821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be35c678c7)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x130830))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x121812)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6588f)) (.fork (leaf 0x10218428821) (leaf 0x12c828))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe618c29833) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea35462855)) (.fork (leaf 0xe21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4e891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3ac678af)) (.fork (leaf 0x15224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdb5af24a)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da374688cd)) (.fork (leaf 0xba1542681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2744c895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61d439863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb4561234)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xce18c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0x9611421803) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4d897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215429845) (leaf 0x123896)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1c61cc33863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x15222414809)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc4d82302)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f18d) (leaf 0x145683286))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe05b924c)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11018f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e89b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39462865)) (.fork (leaf 0x1ea1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xca58d240)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xba56d236)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3746a895)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb255d2b8)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0xee1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f23c)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xdf5b724c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d63346584b)) (.fork (leaf 0xc21742d855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1422741081d)) (.fork (leaf 0x1422744681d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0xfe1dc33837) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xce595242)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xce19431843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644b889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844f899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xdc5b1360)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2d84f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023fc60881)) (.fork (leaf 0x1aa2744a815) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746689d)) (.fork (leaf 0xf61dc39863) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6565234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e25c4781f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd5da4246)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ca19431825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12781e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1161a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba1540e815)) (.fork (leaf 0x1422744d895) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x120890)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1be17c2d81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61dc39833) (leaf 0x13a844))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca15422843) (leaf 0xa213c2684b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1742d84d) (leaf 0x129822))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x10614b) (leaf 0xb155b2b4)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0xde1a433847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021e42c839) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd159b244)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619431823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11620c05803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11e88c)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744c821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x12689c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d636c668cb)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2844e895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcd593242)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xd619c32863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x73066)) (.fork (leaf 0x13225c4a889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11d80a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f89d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4778d1)) (.fork (leaf 0x15226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61d439853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb5563234)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xee19c23827) (leaf 0x107607262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e26c4781f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021f43685d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd4da2246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c66891)) (.fork (leaf 0xe61ac31823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b43584d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xe0dba24c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x11518f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da394668c5)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1b432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x13a26c4681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea39462865)) (.fork (leaf 0xf21dc39867) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcb58f240)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021842e851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12581a)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ba1742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16a25449815) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb355f2bc)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd219c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622b41882d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x12222408809)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43582d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba3544e895)) (.fork (leaf 0x15629c51883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdfdb824c)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c658c3)) (.fork (leaf 0xc21742d81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e81d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3b4758ab)) (.fork (leaf 0x106a0b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcf597242)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de37c6788f)) (.fork (leaf 0xe61ac32863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1822844f891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x85)) (.fork (leaf 0x13e2644b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b806)) (leaf 0x360300588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba35469855)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba15426845)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043f841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234467891)) (.fork (leaf 0xda1a432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d432835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec568ab)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x144858))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe25bd24e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0xf616c2581b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc5a8b3)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467851)) (.fork (leaf 0xea1a432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1d432835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x120810)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de344678c7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4c897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61dc39853) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8d6a236)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d633c6588b)) (.fork (leaf 0xba16c2a81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x112a23)) (.fork (leaf 0x16a2644a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744681d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e434839) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd0d9a244)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x11e80c)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e899) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2344580d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12681c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d6334658c3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16224447889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1a233c668cb)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422744a88d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x121892)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x6b056)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61cc31853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbdd742e6)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844f89d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de33c5786f)) (.fork (leaf 0x19224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb024a)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb4d62234)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1bc33847) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1d638c5586b)) (.fork (leaf 0x102a03) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd45a1246)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678cd)) (.fork (leaf 0xe61ac31843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x19222424809)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f80e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe05b9370)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c668cb)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11218f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba354668c5)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da39452865)) (.fork (leaf 0x1ea1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcad8e240)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1021842f851) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5d03a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61cc29833) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219c32829) (leaf 0x133836))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61d439833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb2d5e2ba)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1a433827) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd259d338)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc357f2fc)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844e821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744680d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdf5b736c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c658c3)) (.fork (leaf 0xc21742d84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6585b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1be36c6b8d3)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xced96242)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xce19431823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x610a212422843084)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x102159) (leaf 0xdcdb224a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc217c2d81f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61dc39833) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6d66234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x20230440841)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xea1b434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xda1341680d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d432855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12789e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e334658c3)) (.fork (leaf 0x1b616c2581b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x10d18f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17e2ec5b8b3)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xd219422825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d88d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c52865)) (.fork (leaf 0xea1942a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc9d8c240)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xfe17c2781f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2684b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d636c658c3)) (.fork (leaf 0xba16c2681d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2744a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110619268))) (.fork (.fork (leaf 0x105147) (leaf 0x1da3345688d)) (.fork (leaf 0x14227448821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x143856))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdedb624c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d63346588b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2844e88d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcdd94242)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xe619c32863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x1422644b889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61cc29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d88a)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x102145) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19226444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdc5b124a)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ba1742a81d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5d64234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1722d41c835)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd55a3246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c66851)) (.fork (leaf 0xda19431845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba1340e80d)) (.fork (leaf 0x1762744d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc658523e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x13583a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe0dba372)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x128820))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466851)) (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca31452865)) (.fork (leaf 0xf21dc33837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xcbd9031e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1021842c851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbcd722e2)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea35462895)) (.fork (leaf 0xe21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4e899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12589a)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a23346284d)) (.fork (leaf 0xc21742681d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x11a804)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c31847) (leaf 0x105e04406))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3585b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x123816)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc4581300)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10e18d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdfdb836e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c678cb)) (.fork (leaf 0xba16c2a84d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021c43786d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac728e3)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae35469853)) (.fork (leaf 0xde1a433863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda19416825)) (.fork (leaf 0x17a2744a81d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e43b869) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x122814)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619431843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844f891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xbe16c2781f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7)) (.fork (leaf 0x16e2644b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61dc39863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa34c62855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda19426845)) (.fork (leaf 0x17e27c4781f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x20220438841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c234467851)) (.fork (leaf 0xda1a432825) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239471865)) (.fork (leaf 0xf21d42a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc7d8830e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1942682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2ec578ab)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe2dbe24e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b32254c96314a5123e22b83b4891b15cc2b1448b8ac62acc2ac447f8d161a5436344798cce187a1daca570b260ed223ac3c115820f0a239ce75099a39da228ceb90b123aea227ca4d106e2c4c41a444d9d920824765442d885a29121fcca450bfa0fe2225c82b1062219a220c75f0eba06b21fac8b507e910b63608af70d850fe652287cb0cd21b021fac8b30359077e0ef8a4687df21c44398a6287db284c50c8a6287cf201c1f1c7f510c50f8624b8ac109310ed652b81f907690ede52788651626218a1dac5750ac10ec645c81ac875f293c1b78ac306d50dbe1b78a4e874f08242d3439b8aba295a1c5c493093602b426481ae8623291c0b7850f05010c26188830886c705bc25b436194ae1d341acca0113cd0d5e0ec8a46869f280450283bc869321d443781b2868f1aac52143358b261562197c903065d0cce213840d06630eac1d681a8865f241c0d9432d8d5a290a184c30903510cae2c980a504a50ca608c811b035d0c9e55b876c864b226444e81ac864721a4527431d87460e7c0d44315948610c4182c08b01c1026e521843101360382181c3a9074e06a217fc37506f606ba17dceeb1df50a1e1438d4285f30a1c6a042f7850e34fa17ac2871a790bce1438d3a843f087c62e42f1843e316a177c21f18b10bb610f8c5685d7087c62a417382e6313a174c17318990b9e0b98c4a85c705cc62442d782e6311a11cc23918610b5611c8c2e85a308e461642bf847230aa15bc23918510ad60058c20856709fc5e442b184fe2f1a157c27f17890ab613f8bc2855705ec5d3427784ee2e5a154c277172909e613c8b88850709e45c3424796f20a0c1238b6a852b0a0c5b34293947e0b8a145c10f14890a1e69b80011a710a060ea8a4684fb022c040426f92ee25e40d64053949a0ce4029834084d72e7c5d0809c849319445294239984a07346134173988631140b98a54845330cc5508c34843f31440e88c52843b19dc52540fd9822303c5f18a9917c903be5fc80ef17f5002e0058c0b17f22fec0be800b049e09fc60580fd17722f245ed800b04fe05ec60580fd181a2fc45f98be317ca2f5c5e38287176d05f65e68a97179d03f65fd8bf9175e2a345d8400b851603f413f8bcb049e2ef413e8bad04ee2e740be821f045208e4124821d00163be477b8b2c8017002c59d421d843a2d22124c26b16a508e61248b60845308e45b8421f843e2e020bec26f171d03f613f824f02f609dc13c8bdf17c22f345e78bc917722eec5d78bb117522e5c5c480fd048e08a45b48b6b16ca2d640be8b5681fb2de45b98b7501fa0a02145c27f049e05ec5fa8bf717c62f941428bdb17922eec143cba7173e2a1c5d0428597ca2f8c5e68a93179d0a0e1418b5503822d5a141c22916b10a063598a4484ff2efc0e78bc0849f05ec13e8baa82f709fc140824f048e08a45bd8b7d16ea2da45b58b6516b205ec5ab428184f22e2a13fc277173109f613e827904de2e3213ec277173509e65c18003170909de5c881c3172509be10f824f16fd087e11c821f16dd08e6124823916bd0926135824916a109ae135826f1dee3bd4595426f80162ce2135c21d168d093e10f824716d9087e11c821f16b908e61248239169d0926124824f1dea3bcc594424f80162cda124c21d1689091e10f822916b5087e11c821f169908e611c82471de63bc4593424780162cd211cc21d168508a610f8b4b045208e47778eed164508e60058b308453087459f421f843e08a47788eef164908a60058b32843f2d0410eca3f1679002e51d8b2e80130024571800a842b0024570800a8413002456f800a840f002456e800a840b002456a800a800f002455d800a800b0014539800683a300145388006839f00145378006800700145368006800300045358002839b000453480028387000453380028383000453280028367290451e8a5e835f28fc51d8a5c835b28f45208a5a835328ec51f8a58834f200c00341878cb2001a0c2c657000d060e30b800683031854003417f8bbe000a0bec5dd000505ee2ed800282f3001c2eb800482ef001c2ea800482eb001c2e9800482e3001c2e8800482bf001c2e78004829b000c2e68000828f000c2e58000828b000c2e480008287000c2e380008263000c2e28000825f000c2e18000824700242e0800a822f16e400441098b4a0022083c5a30011040e28f800881ff114400440fb889e002207bc44b001103d617d800481e30be400240db85ee001206cc2f50009035e179800481ab0bc400240d385de001205dc2ed000902e61758004816f0ba400240b5855e0002059c187000902c60c28004815f060c00240ad83020012055c17d000902a60bd8004813305e4002409382ee0012042c0bb000901fe05c800480fb02dc002407b816a001203cc0b3000901de058800480eb02bc0024071815a0012037c0ab000901b6054800480d701fc000406980fa0002033c0790001019603b800080c701d4000406180de001202fc06d0009014e0358004805f01a4002402d80c60012015c061000900a602f8004804f00ac000402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x112e2258a4e8b6f295450e836288ff11fc52245118a22002421e85af0b7513d6212821509ea16ac2db418983a2132c0b281e302ae06222b0c1b9153a06ea2aeca570ac22b4c2ae410f821e044a05ec1cf01791a262b08a568ab3156452b45638ac6295a25bc4b714a91a1e00087dc8d0b218c5274677842a16da072c0e5148519b63548a428ccf1e9c525466591f6294a331c8fd14a50ae600082b88cc308144b5465f907e293232ec83d1499196e4368a4e8cb321ac527465790ce293a32ac1cd0291114e10284528ca7070c04040df81be290a074c0e9148503860708a4281c7038c52140e781ce290a19cc339149900c60e0803083b7076c5234337866e2932328c4b914a913062608a54897f12fc52a44bd897a29520ebc1d7148d01ce001807286d30da452743418682293219fc33f14990cee19d8a4c8c8f08545184643907629321b8c371149d0d9e1b38a4e8c7f23e4529463b91e6294a31cc9eb14ad18d64f28a568c6727b452b462d93d2295a30ec9e714ad04360868a448217042c522455b8ab6295a30dc6c71489182e0e1861e89ab1b0452244cf8d922912168c6c314890abe3628a4484f300242dd417d899e135453040c585a2031460c8c1b1822303c07e817d018a306407e8c0f1822306c36b8bfb17fe2fa413c8bcd043a2f3a0beca4302422fe45ff8be904f22f340658bce818b182c1578bfb17f205f41578bf90c36182c062827917d62f4415681d904d60aa414185e7052a2d8c53c8b648c370abc5fc860b14862f945f480c504f105f65f18be902fa09e2062cbcd018a2f3a30ccdfd0a5e37fa30bca4b15fe1e9a30ac0cf019a06a2309ca4702c6078c0ef461188c206a2088c1111489183e03081ae8bcf179c5bb42af855e300a228c4511d7d18362288ebc8c170abc602426b84d62e8a0ecc1d91765182614f82528c0f3a6474d851b14a90df66d5837d1b591816670878719c5180e6fe89091bfd18064aa8a448bef293419c80d5067517ce18e84230825001600281ae8be334741278d1a8bdf33bc6788ce119c6335455c8ccc8bdb36ac43b8dac867b0cf452644bb9486038454780de891705bc25f438d866215921b6c25b04a612fc0388582866b01643008a4483bb077452342b593f627d453142b18c5a189c521842301c10aae166858709250a9e19a8a56850b098412d427f8a26063c275424f9496093c15387cd148d093e3e88a448473193c36042298916295a10fc36d149d05ee3928727035905ce25d8a5481df1c8438c81ac81db293440589bf107d03466d5838d1b59002e11485ed043e05cc13b8c4104720ac4155800b02f6093c13f8c21181e308c5e6828501da2f3c5e68c11181e2e7c5d080d10d0a290a076cba7177603bc5e78bcd1822303c5d78bb101da1ac452240ef97922edc5e38bdd17e203bc60342ab85562f5c15a80fd17d90ac615a80fd05622fc4604800b184517b62ec8c68845331ec63c85ed045231aa2f6c277187a0ba417882d58bb2319a13bc2d50bda0abc604827705622fca2f6cc1f055e300c5fc8bfb183a304454d8c0e855f09dc5f78bed050a09e61238bd284ef091c1558bd8848f0abc2f685ef04ee09e42f382468bdf09ac5d245ed83b22ed22f3c5ed0bce29145b9860116e917b652785ed0bce29145ba85ff16e517b65238b7500ba2dca2f3cb7300b22dd2003cd29000e34aa2f1cd63000a35922efcd710bbe35c41878d728bbf29342ef8d71063635ca2efca4f101e35ca222c5df148a38c42228e328bbf38c42548e328bbb3a3c2808e908bb73b6c10a8edc85673b8c0048ee485630aac5ee82b303b2093c5dc42ab8562176c13582aa8bb707645db45d998be1ca452545d794a6175c6ab8d5505c229522ebca4f1aaa1fe46ab45d588aa0e2a2e9c16503c607722e8ca4703ce012c1ab41d9975e029c5d841d5981e304437386e50365024e52381d5012607622e7c6270c5618b4521857308460b141de45cd915218a430f45cb90ee29322e4c81f104a1032269ce7509a639da2e3c39d072606ba2e2c1670acd170e52b89e5163227aa2e0c06d00e208c22dfcb01136d157e2af8a568b7b25bc4b881ac830b291436281850b731b440d945b583ea07dc0d445a7949a0d04029849b092603c405681ae8b4b1ebc3d98a430082038a2d1ca89046916860aa81e30379167e1318155046d16760fb80808b2f207441181ac80b7030c522405980b60164523459589e6117c24945838992132c0d74577949e0db41b88a7f0952291217ec88b112a06ca083c0050212041c17e4185948a1b140c286c08ad3295404c80b30979159e131825a8aa309940d7454b812e0382280c501138e29322a1c15707c115062658157093114fe2608aa70975016e02d8603149d14ee2ab854304a50ec645d83b08a6b19ac490453394961f1c3aa87a68a5f244c48781b28a4f1c3c52545238b0e0ef2290caa503b5147e33487a68a0f23dc529436b86d6293a282cc97195913ee670826919c513c64ac892089df1a54345847f09db2bac365411382262912246c457091913a652381df154e0d5a26fc3ef1071081e75182071d49045614f811488170454522410f948a2a2c0874249881e2b3c20540a7814e092452244b59b9e378a258ce3d040a38fa255cec5095512be22e855a895b292c33a87a6889b113476744ab889a)) (q (ReplayFast.packedGroup 6 0x1e966fa8e0a8107020c329479f9c1638723cec43f14891e6e02a872a834f293c52987f30cc6069c32d4799949e0d240d987f30cb51e5e72e8e6d1cf51e4e1e881ae8f1f3a6428e8e9a8f1b1a74258844d0d3e0b5425582f08f17131453047898fea1f8c4b786868f071e0c52a478788222b2420647858c56182a3c1c4c50a1212fa3c0c6270c151dfe52286cf0c8a186a3bec5790ab51dee279827e8ef3192c3054245910621fc53142438486091414040c7818e03240d4477780fa01e40734775939a26e44db425984ae2a9412c4773818e032438b476f8406080437e476d939a26ec4db4767948600ec09e80e28ecb06e454f81be8ec717dc0a0c70d037104fe0a0813f14c11d8614886668eb3064c0d4475788b611640d4473f835216d439f447192f6295c2388a548e9f093c05384d48e9b053c0b586548e43290c06387208e7f053c0c586548e7b0cec55f833e8e771f8c34345898b1215cc3164611948e1cc418845318a62184239cc24f0ccd1cde0f3803f0ac11486523852106ad18462c4861c806f0c2c064803688bf117c308454b94860a342a5473185360a84530472f82b613fc16682ab15ae1242396c2c105711cae01a80c9031a00c2246c48d14ad0c563d987af1486031c18a4729840608040d4472194860a3404480e08e37293401c87088e331f0c3d4866685330a64333416982d2195238bc46f08da06a2389c4ff02b606d60da8aab036d1c3e0df870d83c6079c0d7470b812e0ef2384ca4d059a13fc19c47078ae6159229fc53f14a91c1614885328e0700fc0f381ba8e03295c4fe896d0c3900de01b819900611bfe33c860a8dfb0c7c19081a88df725cc4ba81ac8df325cc37bc7f50d0d1bd6219893314991bc63878a4a81d3290c0748a8501c51bb652181370dd7024407242ef9c9a38a417746e99c063852371c5d71be51b866eb8df28dbf375c6f646a79b62371a34dc0071b351a666c28d9a8bbf36146d042f385e6177a34bcce719f51a566738d008d231674668468f99763342346ccbb19ad11e623c8cac856f0adc644462598de32222f8c2b71905179e6378c828bc7177434d8e048bbb175c34c8dee8baf175c34b8dd88baf0afc34a8dc8857f0a542f88db2852b001c2f18d9c800f175c14a82bf000e35322ebc5d71b0d0a562ed82950d22344a2edc5d90d1e33f22ecc5b30d1a33a22d9c59d0c4a334a2cec59d0bce32f22cec4790bba32ba23cc2eb0bb23262175c2b705d6321213ec1c300220c0c13e42b785ae0adc6384451916a189c0e1874f0c9611e21edc5b307b5091e12386a684d7091c5ff826b0bb6305a16bc24705ae16746004207840e1142351c2070d451a7634e86a28dbb39cc74046db9ce23a0236cce731cfd1b467388e7e8d97394c73146c99ca63982363ce2105ed1b166fd8e108d8737e470846c19bf6383a35ecdf91c1d1aee6e78de48d73369c6de46b79b5236f235acda71b7d1ace6d48dbe8d630bb46c842879a0e0a1a357cd09050d1ab666f8cf28d57337c67a400b80163292354c00b19451a9e5ff82d6848f1a9c1238bd48d4f2f445f542b39da60aca178ced105650ba67698ed685ab3b4476b40c5818a3232141c0c51915002e062800b191d09de1418c72818b1a9c16a82f105d2031413b8c3e8d4f0a0c63b46a5850631d2159ced505651136763844c88a33adc22846a39d6a1142306ceb30c191a7e758860c840f3a34103469d9d16081a254ce89095112c674384a885f33a1417c42f79c5e0bda17ace2d05e9111671584b1088a38da258c4b11c851a6e6f586999baa1a5e6e286959b5e17c66cc85e38bae360a176cd5305d90b9e6a882e685c7353c17145df9a960afa2ebc0070bbe178c6a485d71ab1178e2f18d668bbf177c6ba42879a320a1a156cd1705590aa668a82a885e7344414a40078d220bcc0038d0f0be2347a003c0071a591a4667c868f99ca1a3666786259972179e65585dd992a176664082eb856e31b216bcc1504d50ade2ed85d905d60b5c61b8c13056d17662ec8c608bb72ff42cecbd117cd07665b281d885f72d8c0ec42b385f60acc2ed8ee085670acc77442fb85f616742ed8ede8b3b0acc7734207840e3a842ee8e96840f081c75544a989523a7c2ee8e948953081c75442f985f23a742ee8e9285f3081c75342f785ee111471d42f78962391a17ac2f5088a38e217ac4b11c890bbe17784451c690bbe2588e4085db0bb417785d71ac10bbe2f18d6e85db177c6be42e785ce0bb42eb8d5e85db178c6b642e78bbe35ea171c2e305ce175c6ae42e78bc635aa171c5df1af10afe15f82e30bae356a171c5e31ad10afe2ef8d76850f0a1c15f85f11a4d0afe0038d34855b0be415685f11a490ab60038d3285530bdc15485f11a450aa60038d30852b0bd414a85f11a410a560038d2e85070a0c17780c518760b9a141c5d918c909ae13582ed05c60afc61c426b8bb2318a0ecc2ad03b209ac1548283052a179a224c4a9148a1124527895f14a5147e127851e839b070c052859c829307340cb81690291187e0e186250c3d18be0e1862f0c3d085610a8a308103070c04480808d1727fc50282cd0935173e0e6845b02a205221d5c3ab0b9d17360e180bf014a02022d1c1c30b99167e13181550b46167a2a1c4cb0a85159e0b185668013002451b44ef89de29122ddc1c308f1) (q (ReplayFast.packedGroup 6 0x17602e85ff148d243e522811114fe102a485c06d00e208ca484ce07120b21bc70c84449207007c00b855101460962480c07b010a08ca03bc07700fa08ca47ec7530ea206b247dcdfd07ae37fa093c01f003a30446078137024e290c4238a4491df01dc47748f99bea1e7e3cf82f491ef11cc52a48f58b7a1f9434343879b5a36ac1c3839711e7293c2f68a4c91e336ac5668dac8dd31ba40ec48ef80fa08c2476ca4b0f821eac33348eb92b224ac49048e9901614044db4853837e29ec0de46e582421b94521480f94aa132c0b387de8e871d0c32687808ce319c4313874311ad1e164298a4286370c943c2430f86360c3c527880f149904d609e81350276160a473c0db035d23962c1822f00f208d2443ca4317ca221a3cbc4b110da1e5a2e9c5d3148d2386448870c91bf09bc41386868aa3098c2a848dd874215e42b244b7896e034c25f48db94ae164c0fc855c91b322ac45781ac91af22bc326860a8f2b161c16585d489b3047408f817d065109ae135879503650cf626c8a6085c30b8452a433b949a0cf455e833a917f22fc1d348d5817e03040d448d190da39723d8c7b11392191a467cabd0781233652a850f097d136e26d8a548d071a0c34081ac91970b2c461410d82162a3c08648c98dea249c1e048c78eaa231650d89ee91870f1454283be809b013408748c18f5e18dc33648b19162291a45fc90914a522f605681729177291c025829d03bd204612d8a8b04ad1fde52381db14fa0772167c2cf0fca0ef239dc8110e7500be3fb84b6805300bc01481da9163012c452c29f0501228633f8a44913f185c333824f03bd1ece52a88668f5b290c3d9803b01c512b63d687b3037110ce2568433049e0d5a44ac15709961272449c09507812246145806f0215223e6ca8a4f1b6a36dc2f68d810d31223638e8a468cf719ec3bc46cf94ae1ea452988ad0c5907ce070807701c507c66488c9303e207cc0d745b98d9e16e21a7c2cd069d02ae0db80ab0371222e52682c70681222608e811f14c112be07a81ae866b295c2b984ae80bb017419a8a4e907b399c368869d089a39b473d84b10d3e12ac41e47f980fa01dc11642e18ff20b84527488781fa0b5c41b8bf8910715d40d348818af20ef243fca4702ca078c0ed487d83a206ca3c6c9391286298a363c2cf149917ae16985eb0d0d10ce52586750c2d09de0ae8c7f148e31ac0f58277190e326a022c0450f190bbe21986c683b3076421982ee85f3011417c444588661112352c15d0d490bce3dc82f2800f05743dc8043000e3682171c7b905c50b9e3dc82e68d631ee4358428382ba0a0a43cc15d04ed0ade021815d056d03160ae80c48baf010c3dc815d0bae37b214ac15d0f72010c14a469b808605743dc869a8d23057402186908b67057402185b28bbb010c3dc815d0bb90afe021815d0f720afc6e345f1808605742f845db82ba010c2ed45d9808605742ec8cfa88f30574021847885d7057402182ea85af057402182d681fb057402180fc8b3b0574021859d19ad1b8e0ae87b900861b8a34ec0450d39081e02282068d47011435144a9808a12a2258c04509611b2e0ec86ca8d93076436442f588660bd217bc4331c460bda437c1d91c9d21b60ec8e5090d719bc33981ac8a17250c32342a38b32142c22182a30b5e09e2434c66f0ce609ba433c16d0ca921960d7858305961252431c1b7005e06f242fca5510bb05bc12d485989f633ba42bc9b9137a298a429c0e714ea0392428c8a7115206b2427c0d7035d1c4e020828d0e252136183830d0351212e52b8755143618d2424c42308e9211e60886d7181d211673a88391ced210e4a8892090830bfc16e8370907f290c0718a8301cd203652180410862152a3c7c16f03b91e2e1be8d9f0d5335fc6c44607889a1a7c255883c8bd7201c40681ac89bb137452a42fb937e26da005c15d0d52002c0f58c7c80170a0c00541d99c9211c472540458c0e293c52a8e9b0f1e2012021c04503b2010c52185eb05f5011652682fb008a0762219ce271c4a1e2c2198a42907b3b64159483b8a1a12da41cc99b133206ca28ec51d0a1e26da41bcc110242303a41ac05100aa29144ac8a4e906300d4018482b94ae286c31645f58da61b545314185948a06cc2fa818481df03bc52348258066012401848198a1e13aa2ddc6490b7520164e88a46900726cc31a4801949e1ffc523816f0cb2196c19a851d050108564e182148ffb0b143fe47ff949e27442fe86848ffb0b7c15c4433928a10cc52647fb807200c2331c0b1035d0e0e1c181ae834f164c2b240a18142020a004ca190011061e31d81a70cc6061c0d947f3814e094a3f8ca531436193c31d47ef9cf639f42398e651cd11e467348e7884d733843c88ce2848f160433b40fd848e03f4135404385f6010c0ec41eb992207ac64947eb835e1c3401d876482bb30d40ae8c328fd31ea42c9862c8fbf29540b98ac3097d1f7604785828fb732dc65f47d992ee1f523cacce10f2a338a3ebc15b093100264e780088fab1f8434347d38a3a291a262ca5504aa12fc2638583098a09b453047d186320c4c0d447cd949e195c58883228f7f17d432b47bd8096075a3c6ca551cce11cc3688e6d1cf61e323dccd4505a6351a3d4c59b14a91e2e71284371c4d04f6263878a826f30446078137027a06ba3d3c50914c1) (ReplayFast.packedGroup 6 0x53c235479d8fca1be23bec82712aa2482019c597006519560a786548d3f295c1d0877c81df207c4754033949e25740774031806600c22ffc69b0d4d0c8e527832315d6196a2f1c87b0365111634f84aa83b321644ca85fe82bb1e7442c89950889010e3ce899510b221b40ec87b9008605742f18e14907b26e441e404593720112353c79d0d4d001e42c899510da001a35dc79d0d7512d63ce84b4856f265415b45d78f3a265442c886d0bad1a6e4ca88590d351a464ca88590d2116ce4ca88590b6517763ce8859132a21b42ee45f1932a17c22edc99510b2176a2ecc99510b2176223cc99510b211e2175c99505d503f64ca80fc8a0b2164282459d90b226542ce400b90b2002c65a8cc88dc71e7442c899510da1b8a226c9b9089912ae4dc84aa90a71e746e5483990b232ca3a7c85919611a563ce8dcc8c0f0a240f281bc852b207c14a44ed82b615d424e404789da186a018c047006110362068a950829171601c80e8857f056c2ba8492852b24ac33a8842846b21643ce8995052a1a9c4dd82be82ab26e43518606815f055442980af04690eee26d81cf107106fe0b382630b8a1d3c12b41b78d2a0aa207ac04101e9058616983ba81eb054427f81b6816303d405981ae80bf00ac02f84e8815b02c405681be829705840a586549383293427f833689bb056c26e49bb9b2a23c46cb49b994aa3b042cd8ec28f3b37041d28dc28bdf336c2f7432d868e2b941964249819619a43ce82488e471c8c0c88a4682d305440b44859994e07ec654455f999a336442c455b94ae15cc1d0855a8ab3295c2af85589363126c55184969353017c0d74821858a031a3cbce0b0f2d206e4688e6c8eb3206c41081ac832b06543ac49a58d2e0bca4d1c2cd0ae6126a4d0ca43012210c43c2441188262b2c208499d887e030c209499b932a29145fd883705d526660d688d90d0d05260a98148910f26545228bf9108e0baa12ec55104b90b5e4ca82d7110d26565e680cb179d15c66608cd50ae1158e3e98da2866b15cc22e8335156a158a3cbc82b0f2d1f5e27987d69327204c40b81ac9283056c4a0455f95b2157a4c7c7470e9206b24c6c15904610b5e16b80fd108e2fea47ac41b11e9262e0d782cb0715261e521811b00d1261652587af0c2d171e6d585c71b59260e1548ceb19fd260605781ae92f725ec31a497f82a2124a03dc3bd00f60f120b6c16d0b9d1116436844502ba1ee402185e31c350aa643682a885e721b417942ad90da0ab2357c86d0d5d0a1e4368286852b21b414a469b90da1a6a15fc86d057d25f62c3815b09222b5c249497b960a18ca4bac9f10be923ae33588ea8caf016402a88350cad03a60678051006101a6521803b01d1019e033806904a50d6652b88a306b125ce45686348fb733bc2f786050fb513762c3822e89b7136c26e81ae910b36ac4428dac8ae313ec67543838ae219da068cdab1b5a03441c1496b815a126a4b4c64b09a920ee41d8a5492cf099c1308a6092cb146c1b1490f8146243a45eca5502ce22f230fc6410c3d258e131816710210bf66d582fd1b592586527851900ae0d9a4afc17b149525664ac8a5492b7146452749598a320d8a4abca57116e18d24a9c58b0ae618e2436cd0d0522342a062c86d018a253464340c5818a327a4a6cc91192631fc5578c7c8a37146c52a49478cd22912294c58b0a5218e2235c1f508d6219a4a2c71d1495250604b828d045e24ee558822c92731fd42fc81ac817702dc05d83c2919303d406c83c28deb249c37a88c901ae0ef2182ca430352031c18242db85b60ae21b1ca550b260d8a13ec8d504f919f633c867d035924de0f481e514c124ce4b6844113dd242e314860a920311244a8841480ef06bc2a8809500ee240448580bc925b293420f82cd00a5247e015805f03ad10a673d8df51cda382c41588d080bb10a4526405980ba016452242e185c2294a45bc8b714a523d62128a608d9739e42544237846a2a2411b46ad87862a241e246ab8d5a1aac6708ce319b2333455c46c98cf219f4137436d86da295217bc2f70d950b8e17b86c885530aa417142838506327a436c0c519411b2e43686ca918b21b472f42ed888a380c70d42e785ce1ee41768d9290df0b9c6c747d385ce3632222c44510dd0bd670f82f48a37146c52789d30fa521f60a388f48637051418d46c7829a25dc2cb85eb0d8e1a1a3fec313073e1ff242fc89b11891c2e2c3870a8f5b1ebc3d646cf8b261b3a414ca1b0f52217a3ecc8130fb11e264098788855f19a43e186d3055d1c6638c8a4a8df322cc37c462b8e9218ac37f474d83161d3233dca550b26122a13ec00d04f9030602880c08c7b22bc33d44d390f6171c442887c867b39d473b84d3067900264ad80088973295405c80f10971188e3a4863d0c461bfa39ec73d1499189635286248dd71bac5214111948a028c08848279052209c0d6491d940218b248dca1b0c592466234846b0351245e3a5861c922b0ae40d4465d80aa0d9a2f2c5e50cb924460ad822c9057387417a436194ae25e41b0474594ae226c500874510551ffe44d891081df291c52787ff0fea03ba488c26f118b2804231c7451189105e23184650351087621f84168197032c10e8a42822729140888a7d02250bbe17786c8906336046c440c18182063441845ff85d611e428281eb18f9)))) (q (q (ReplayFast.packedGroup 6 0x19540538609148909ee521828d0fd6023c3fc822d04f6298420e878508060ae406348df949603dc52a845712b615d446d48bf8b2607e446d82251021216665b85b3134a13ea42bc5c503521c3e101832a8def15e446d46d38e3a10b4523466583f210bc40840f781ee290c5268a4b0e3a1c4c523449f9486109c0e1828d008207cc070883f013a1bfc52288890b8a1c5c14a8395109a06a410782db0e1d10be526838f085e259a1f4c9070cc90e562c6856b0ab903de07b8a4b019629345298a55022e1aec393871d148e14642848a4f083616a420183e9028e1d4c19f859303f20e3c12c80a71216110446f438f92ce0e541c7441b8e4a21640bd432b853e0caa0e4c52d02b6124a07bca550392164c56985a9149a292c52981170d7607e44f2818501ee1c7452540f7948e2a9c28482850e4a1c9c391842d01ee106c4b38a6112da0964408825b0412029c522824f12ba19a4004861b0da61b5442b851d103a165c220890a885b0c3c18683070dee05ec0e187170e7d106e2c98aa703f20a142848a4d01ee259c53082591022096c2b580a7148a093c0e988db12ba10b43fd849f0e2e22fc0e189390cc903de526841b082603dc19f49e594aa292c52785190e3a291a0e4ca4b14a62b4c5268a550d76299438e8a4714be0c3c411881d13ca115c27f8a2302b6237c25281c903fe07f448a4a6594aa292c52785190e3a291a3a9c66f0ea5297e39286f702f621ac3a949e593fa286c49948df88ae288c2ba84a30ab91aee22b89e48707231473684731cf61b741c141c9831a072213ec011002609f2357c143028e237a173c6af05cd0a1e14382e68d631abc358444d850e1ac2174c44d05d10b5622682d48d2b1a5435d4a418d2a378241cc6951bbd0a0e1418838818b031441c42ad9a0a0ab23a7cc9d0e9d10962128a4a90fb228c07747b991321ee2124c67504911e560a1887c863704bc18d46c7828e1b1a2f5c01f00361e520a6c147029a17aa4ebc455031e13cc40c453188e214c2453ca411495140e23289d6885716a421543418a060d02196c32d14851ff622c87fc8fb3229c3ec42af855e2912149c2e1052502c604280b08d2f00ec08d81e7009601ca179c69705e51e5e6fa8796924f249c42149dd948a22244ee8a60809b291408d804c94bb02242e64a5b8742108c3c34a599bce37d216cc2d905712946194828a8b8b0c342e241cd811a0732524c20104062132460c18d031606a22ecc5d905e517160c685c4875b0eb446049d384a601c412d48c18662105c4eb47bb99d606da2b8c7bb0ae10e3e1c785508f97379c6f84033948e29143e580328b3f230452140778b3e15e403b492b92aa274a15fc417057d1df6282868c8d2f1a4427d86968a6b20544aa8534890724ac335877c88f711ec24181bb837a29d40dd427784ee1d3a506c72704de056c2b98a0c90a736dc42947dd937e1c9439389930fb9290633487c7084928fe38681ba946f295c1378916808b234402249c388e2115c48b47bb946e33aa336ca4718fe07ac11a46499c0e19b2306c9c30f76142a255c4d3067d04b6608812d181d0bee4b682fa85f3081c17c844d0c1a0ba425582b28937126c54f84948c571f0c333456d8c5605ea215c4fd0ada10ac14b867682d3062c0b4462b8c9218aa3eac72502f6264c3ea4a3d83a2034251bc605199909d651b82f284e33384671827104e9275e0c589d694770a7c0854a39918a39b251bca030d2d124624b8ad9092128d66c08a4d149e365c1be89b88bc736ac6d688850bc519b617a88d08307060c3364a1f98d6291c63f81eb143d223e42988f1111d28ce6cf8a208afb15f42638494946313ec675495b8a3625b417d871d1016256a517ca43018200d41f281f30e1a1d923eec5bd136d04e609c81348537290c26584d90fb90a1614d8284945b340c15644db9cea136c73b44258e821ebc33343418b5210941a04a2b8e2e236a276c4570b0613b2514ca4d008226524adc95b148d06fe4b181be944f326c3a74345868a0ce2512c457057d288e27f84ec944336d44294345868a0cda1c7c38f12cd287e2f38504943b376c6f8442f885e0cfa50bcab104a928561188a9d046528462828cc0941b0bec4db85010925282647a833e940b21ac4854a038a0a1a3a12bc0a904ad27e617c860d095527ce01c856093db1c7452549eb93fa27ba154ccff05510e0e2588154867f0cfc5264341851e0e0a19fc34114f60cfa4f4c0af035d279e2ba815b09fe105c24945db8bb60bca4f2c4ff057d1f7641f8a4300761f743c243bb9cea0eec73b49e194aa292c287871d148d277614e828a93af08040b449d593721b7a4e9c927102a24824e3c1ad0d4f192c315469b8d3608d4353896986fa35fa019ca45148e293c01985fd12ba25a2379c6f3132126e634c86a6932b29342138338821b0434522491794ae280448b433594ae0e8419a45c384de170a47eca4512ba193c30d486d814606ba3f2cdab048a36b23a9c7530fc90d1e38a8a4a8307060c1a341c980721fec0e481ba90b3165c37b47e58c9a242a3a8c7510ea6165c47e85bd0f711bde3f2896f0ded1ee63f286f68b771b4446885ba8d9712a40aa40338066293a32ac6290c961bfa13ac275035d0a560fe8654830b225c14a417582ea06122ddce6d1cb239ec73486cb02a911ae31485ba829f) (q (ReplayFast.packedGroup 6 0x214e46783be907f021446787f88fb732fc2af8cdb0fb51fe60428079077d0f1e16683c680bb24fc02e47f38a0227140de47eb9486293402081f30ec515c616b86a5190e289c660859d0ae2040a3ebca57114618723dcc42304391ece3a4860a8f3b291c0ee84b70e19179643a85e48bb333342ec4791948a029451d4751888610ec49b474d85961c32320ca4517f620dc2f845e988aa160c3eb445f88be17a21cacd7f07290c0e320860a801b0034181808d0ca502ce3d78587012a0a4448840a9816602a412a46fb8eaa18d2369c1fb0e962852055c765015626a229ac931115a14d227ec1e7009e148210ac7b713ee0852123c4fd048d0a761d08956825329142c1813d00960a74094828a84930c5c1244505996e333427d85d682ab399c72d8e691cfa05521c1ce6707062952081c2d70d4a321c51385e70a0a040c65b85b309f606da35ac57d09511a7e4b181ae8737164c1cd46998b060b74260415982b2132c24a468994ae27f4344468d9012249a344c6fb0c390dae4b5849286cf0dac05c836689870b7426144df949a202c26f46739052294a319ca570c3a18cc0fd88288ccb0294129465588821872064ca43051a03221bac2a504f10dce16e837506e5192616e86508c7f15441c289668c5f063c304c70d03c1180602b86008a4f149c63f435994ae1d2c1ac414983ea0522168c4cf15f20b422f4c1a90b6a0522227c93d0bd2113a2f0ca570eaa246a2e6c75911d504ee2a8813b12cd065e52a816f119903660cb81a900aa0c4205bc0d9016d1726027836a8b470b843f840b7816e19422ccca570e9624720f6c1ed14c114462cc82a10a21167e14f831082ab0554254857d94aa399c23987908adb0c944e341978332065a2b5c29f09c507f60fe874c8a7707ac513450782ca078206bc0d70aa113c602c805709a9138e2c984bb82de094a259c59310b908e63e38238812729140498a50894f291408c890e894b129452a40d5816e03541b444a582ca132c3ef4197832e06a224fc96d118d04465228119022109ae6ca8a4f0d721ad46d58dad110a368c43d87d304d60ab667582ac885f06240d7442d81fa0b5c5fd88a717c910964bb817a822f1f4c08b441d937e202c4db4217948619cc10b441b8cd21092207c019002e006c3f5440d9b721a5217dc80b05f50f964d2860510b10ed62f68d80872b293c6ca85ed13710d165278d9706fa28ca065c31d01950ba6279815b0b0e1272159c2e905650cce31f8b110a0d0cae33f892a85eb376c7368df10c910bc60fc88dc85ab19fc27842b99c0e0bd210ec0c304390a6e4378da2852b382417a4233947a0bf20c9c2030b99053e0c9814e80672784019422985aa0bc210bca43127a17842cf41d392de1ee20e4c19d09d106c61468217097504fe07e85e6822f368c07fcdb9107103ce6f386de8197107c2064033949600cc52a845712b603dc1da40c98082109c0704033822e146c52a8a5301ee2934020829b1496109c01989fd12da0f944638a4f0836070c391871d148e142428b8aa701921a9c52280c3053e17143698717145214044db881f0b92103c19985570a761ecc07981b101c5032638e8a47039227f409789330ebe05142c98a4d084e0104146834103f210b4332842f148a20a433e895d0c96093c317861b01be04fc119403394960a6c08b8a5314aa03dc195803314a6045c525832b149e106c097829b14aa03dc3a8864d052900ce2c98a4f083605140fc80ff0196030c0648773006608a43a6833081ff07e452683410b260104527841b0386109c41f87230e3a291c2848517154e10b4142833f085e03fc12d8a6103a60e543fd8716827f15ac09f429583862934391871d148e142428b8aa7068a03243b98295018e0cc442682b9096608a21a2c341051a070c213804101c6038424f809d0dfe291444485c50b1a15ac198871703fa1a22195c117149a109c02084ff06890a6e5258117149a010452a8a53083a0a6c52784270655107652a827a87cb2934195c4ff0689045e52a80f7022e0cac525411794862954529811714960a6c5258a55149e146438e8a468657256c0fc84570d3d0a6e0e489fd12da231c2c98a4d068207e439287270e3a05ec4358441148e168c2848517154e0a1421680a704b22934133838f1411072640e879c822f295413d40f789c603da087cd7f0805040e65b8cbf0d1a28c207bc11714a6295428d8a4b01ee237c22b8103083a293c14d85930ada14b42a7849b094a129c087874b0a9e202c3d781c911d221a450685a30e721fca087c10f0d4e128c0bd410f9486115c24d84cb0b262b4c2d48a4501861364391871d02da291c14f832b07ca094c1f880a3021d15b652a827a89471fd43ec410f821e012c2c143e58182245214dc10315a616a452a88df08ae292c5298117094614b450084630a9e25dc24d856d094a129c52287230e3a05ec2e78a4703861d4c52180c309920a3414d83e5019e28ba1f2c3e51229128e52a827a883b295452585190e3a291a201c5df1442214c2f68d970d310be673c82f884f7115c2ba88da82072b4c2d48a5511be115c07b8a4b0a36294c08b8a2502b615d4081857d0936129425184a70992132c13d8a551496146438e8a4684f7293c47487270e461c7414a8a4704f6291c201875304de236a201c1f911b609bc43489e31216) (ReplayFast.packedGroup 6 0x7ac08144f58b3614a2196c631065907be0f78a6089b30ad41d444d1916a1de2216c97904de0fd43bc43d38b1615cc1d44393949a10c40208708868f189c31e433b89fe2932184c16f06d9054e0a98866855f136426884d71111083e43b83931499082e38a8a4a838b059c25f41998e2a292a01cc42d143d00de20487ea804b2934012841f149a07d40fb8309086a1c6c2da4025951e291c52681f503ee0c240fc81fb12da00940d487d7083e0b0418e834709f2063c39b8571006e162c09a807b041616840d7403783f60ea45294025804a22b4529402594aa25b40fc8a4b03f618744fe8a8f149a291c33f89f113ee162c31a819903ea07dc1848ab10a1e05bc27e8025148e19fc3e382430ee2016441a84d4804b00dc1a38a4700aa293c0118835004a0164526859b033213e4406833b0ac20abc0e28255014e294c1688a190bea09144e6881f0cad00de523816f0a1e293420f819903ea07dc18481fb006e0c440ed8a4305421ce43da829109ea13e401c87fb036a1d8c200820f07a608461e58936841f083c1088852951f1c7452544fd948e066402884fc951b376c1198a2092e7295c25f8a530b3625ca545c54314e2007c3c74a898b56091a543ca4512ba08e2542c3a10e0d113e2278a4c9503291c0ee8a8103bd2a0e38a8a4a8c37291432789550f8e19fc30d406f80de01f412a491f948e145c0b7891e8c1f07cc307873c922324445274999835a1fd44cc4a7f83f61d2c153449782a2116c24b4a7592da29d253eca4302322682199c33314a5186630c80030f2529ee1b88165035d29e616584c9136129de1fa88c68d13295c44d868880630c840184a7593fe0ea2539c4230f1d021e043809f0ca529c62a189e081830c8406047bf949e21d43df4a6f8e46146c580839894db291c0c6829f00a2184a535ca570ae6115c1cd4a6994aa164c22b880e908321040d7482994a620a431d4a1780de096240eca1704a503ce48280f31c11117e162845e83a720740e949eb913625b44f54a6788ae27860d7858313c129963a587af0e71297e4bb812f04dd1ee61d087b894bb0a7c02b81e08f53164c3d44a5189e6150a3c7ca43065223340d7465f948e143c3c7457f949a15fc32f4a3d82de00b22b0c561004614824a1c15703c606ea412c8250351214652b8851122d22fe0c788188463161c118459b8b362952141c2831922031443c8c6b155a324a427c84f14851ea63d48a5681b30364523488b917e295a241c8970905220e0fc88828d5b119c44545718d5a293223cc4790ae10aa623c82a88b3f05ec52541b18362290a02dc95100b504be097817a89fb167c523439989fa291a0ffc399148900360ff800c842b250c10a45e58bca2932346c8970d1908e611c8a4493f71c7452546f78e3a292a31cc6f714ad1186237820110cd0ea652b8639163a18720c9c3a90325020e05f8082848f0a5c123414988c20522168c2d114891e6e18c879a917307dc52e460d93f6183213dc27b14ad1d4e44e87528d4f227435346af91721aba3c9c7931bf928ee526841f0e35228600d801703e1198e010801d03e1188652a84570cf5011672a804489330a7c4508738837b126433181bc8557056c15543038c420c0a155c4ff0555043e0878a4c8df71bec52b436f85ba0dba4c0c1d10c3125d64fb89748f531ea43678b210c69195632a8a5686e30774016898086df293c1b78a8106e12616525874b130910d62c382c508691b2e73c8ead0d9528c652a84c1155212f2517c45d0ef528961628304944702341df422f811a07dc1174a0d949622d4459817a8833108420c8936941301e4036825493cb021403a825493c7108420c813c80b711244ae805b08212786165849a938f163c12a493b84c6062226ec15b0b0e24ec26e422d84ca08b2174c455035e160c16582e8911716c4431c59305e11e4e6ff88fb0f25198e43186628d5b0b1c44580db0d5904e6166870a826b0b041de4133826a04e409985828dd701a43758582938b291421f805711210f8622a813d07c119de2d5867693531bf40d484690c85213e211808b11261e141e0807f109d267646480bb0979224e211808b077908c604a8230845b02541164643857a0b6a2bfcae50c850f4e2bf83d3112517ee52785fb13a20eda24ac2c5092925ae2bc83a107790cae44b832a8837106c525428583f20a12499c93314a9097e042807504bd259e1708650805b0774016828083af2aac0eb49638846267249fc93f14ad1b364df80411499048626a81210d9924fe2f08b2110951f5e4fe87d68327022c0c943839d5a0e0a49cca550e2e24ce16e89589257025450a49279bee1b1417786d10d3a0acc22284b11cf639b4468882b123b1f2c706471f937e16fa2ebc71f1495010e2eb86e90086180c6e9469994aa1a640d742bb85760b6a48dc1af05920e2a48aca43007a046c07142a98ae20aa2488c95107c5124e704890487330a7c2534391858a124a1c7c263071d026652381af0e1a02643fb438f84ca0e3c1c88399035d20fe04a883f1429243e1bf8966920f291c38681af02ca1fda475c16f053e097a46fc70d03b9237602c8684919f290c0f1870d0652233604887848107027c041488581161e1243dc08b0351169e03d85a690bb093c14c4595948e063c28984fc886b056c2ca439b8736295a123c435048d))) (q (ReplayFast.packedGroup 6 0xbbc352883d11a220ac7058df507f303fc41c82d79376367a10fc21f15920da2026ca45087e013208ac55104ba029c41440bf948a029402b8329017e0452168c51b13a2291c14f816f00960a02164ca430846152a115ca4f002a004c3e88690844f0b5c513874f129a179a09dc71d14950386113822b01c103ae22b8a548113150448d4081909a294c1808a4f061a0cc445c8a4512ba292418380c70102029c04489990b5216b45258a55084e0104146872101d6011c1fc86d7049e1f1c52382d102de12cc02c82810a1204ec1878a4b109a070c1868331117229141808a4f1492294c4ae8307018e109c020872101120a3407586d705a217e42de87150102029c1fc8a4714aa1474280817b0e46168209dc13b05921aea140c281148d266652a830d0662220a3d3c5170f4d260646480bb0ca125ee1e4870c8e37018c2714047948a038407586690dae011a2d0c84d14920c1c063830d066202841808a4f084e0a3404487370b42294c0d781d30e3506064a88180807b00f439e49738e2a292a4b5c9a503e2280a4b4c77d130613ea4a4ca4517f2211c2f8490f83d6289a322c94912462482234c1eb14050b7e23482df10750fa6529864507d118fe394856a8c03180427843898c7e0e242a8463f921e18fa4b2c6250abd258e2f38a0291ff254445788fe92c3292c33f85328c5f143c31744af93460dac25748e1999a13ec66a82ac915329540b7867b12e511860a8846081fb03f4513874f129a04fa44ec00b0c4a1aac2af896290df0c2452a48399b7620e2420cdbb14811a566dd86948fa736e452046b390de1aca352c86f1b491a3e3e986b285070a0c66240c5818a330a312c0c51989002e062800a83b30764347457583b2330216bc2d70c4911e616b86a481fb03f431241a79596069a038c071148d06de23c81b6854f210452741cb802615d20e3c2a714ad07160e581c68153295405481c48eb31d644cc46d58daa291210ec30104390f3e1e78a4c821b04345224627937e189a0a9c1f502a51ec650587b09107115c4414437831610da30fc89d0c3d073606681cc8a471c545254047808e2912235c97b14ad0d9628d8364828722a423540cf91c2291a007c00f0a4500c60678030825f050c097491f94ae0eb415348f992aa236449048438e2a1c4c4fd8a469013202442142878e1a148201ccc7f050609dc47c8cf7050e28b44b08039123d1d0e45a874292c728b41434961998a157a4a7c0fd0d49247e6628cc10bdd049666684fb024923e60058cc50d5523be1fa884a856f29145fd8837056d1e4652585d98f8e106a09cc3a10271173e52a8455099117063fe80c68b67226c529443782d6173a1f2c5b307c90e561ca8a4c808b395436082ef11f201120eac133148e0a840b7891f00de160a0e4ca470f1e233c14f8987009607220e6c3a303990396521843701c90046522843f03a90036008800c834f1dbc0d341878b0629520c0c181030d169e52682cd0742169a1f2c3e50bb1075652280570f210016093812d000a0752248c1510375095e47785c1022502c600c8157092202c412b488f8e4e292a402c9651009075e523851902de1d6c14f805703ad221663f8283001609dc66286ab148e290c5f282d7143e33042f78a2d05ce1ae434a8db91b461f4c3898d7e8f7b291c14f87bc8aeb290c0638884830306043424345868a223c5104515948e24dc0c787f6888f295c2ba845703f20e6a10ec427043909e6223851504f104e621881388eb7291c02b8519037119de52a82df12b1179652b88b5127d161652180890191148e00982c313cd11ae3ad846a85a3022432988b9014e0b421e7c93d0bc90236046852287930f3c1e48936851f161414784210ced13ae18585b109d523860c78021003a0064287890682cf29540b384cb02e5166652b889b0b31229652a851b13a2291c14f856b02de0414140c1d7050122266cb8a4f0d661ae44b487d2810b021403c83c290ef0e0448746658b36286c3324691949e10fc34848678e3a292a429c59b0a7a18d236ac6d5129e133a1b2c05906ca0eda153c729054d058e0b18a468d6f26043c940d3948e295433d836301a601c2264ca5505ba132451841fd88de07f2359c6b30d6e26ec6d147b98fa21ee22f3c2d70bcd0b660b782d8906b07ec333480d8b5216b45304487949e202c3cc410d80ae10fc086447d88fa121c0dd41b9948e05bc45240dd80f60ef438680dd0371071e0e388e08ff7321c513470b8fa2258a22fc45f0e151fae04586528c1f007c010801b0ae6299a071c0e30bee183a3ebca45055e044a090ca43024203920f9c80905a902ae07181f301551ede52587c70ccd1ed61e58452824b336467740bd824a0f2c05e4779902a1c7a3b8ca4f1b2a17b451945b9996e13ec2ed417582be05d2285c7b70a1505d60b88174820731fc5238c6b02050cb62dc832c82c7058c0f18a808ec7166c31d41e1809e079c0f0407182de00b425984e300e229ea129c16f09c6094c2cd86348e370b1c4b5432d8f5e0cb2348ca4f05be258216cc2d9148d06060c0865a8caf291c0b582d98a320a0215ec2bd05b1191e6fe83cd1bfd172652782ff0a321724420463185fe0b7410f46278a021b3419c45f5937a1edc49a89f70c8d06de34884fb036d15c65238a8113ca1c322b0c2c7067d14a653a8a568207) (q (ReplayFast.packedGroup 6 0x35fc08785df1081167e49787b0894b167c0fc410193fe0fd424f40f99486108c08080f90f0a294c04e88d90c7a1e240bd4093948a290c04984a50f1d1b363788c7e8c272fe41794431949a010421882cd07262b144e0421d87420872257c50f08ce12ba304c85510c226da06fc07d01bd167e52a85930ab3115c542428793020a1a275c96d10bd12be0c784ea894b21744c3442183f2295422b85931509106602c851b0e6a0a021e7c9d30c110f161e787e110d50cc62e28330875b0cc444143a7875a15621baca011136238a196c77d105105e60bc832c86d73334436403d949a0c041bd803c86871e6c1d642b5929e25940f5817e833707ec333417f942223820a6c3170b6228ba00ac7a1002900ce5228615002206a200ac24f00b20054399819b0622295200aca5300661cb400a8a571102384c75685ed1bce26ec3998c7f129e321c487824f00b23a0c2948e5502fe1c5439284a519ee00e46358ccd12ca295451681eb032204fc4c6847309d2184c5088d9503ce335435c879312360a6c20686bd05de20f4468882b1c1637d407f8dd310a216642cd871a802b00542d88a5514a60ad43d1814d125609ea15ac14d0f8e1ccc396801514aa294c02c87a302fe064439282b50ea61ffc13d42b5849e13a4522860f0e1a15cc569827b0146164c2a787430b3e0fd447587f50d8e1fe2102c41f12f5053639980330e5a2954127805902de0a0428d814d05f609ea0a6c73300b2093c52a816f032213a430981e70ae6164c53381f913a5032e0f3859302de032c2b98a67098e28241e540cb83ce164c0b7857314ce28244f280cb079501162b984ff059a107c1e289e706020dac17f84af007e0d0a00ac733049e01640c8801514aa0c4200ac015029a115c52a401599ee1ccc63f89bb129e321c487828303d61c54635813f142217bc5168a5300661cb43d1817f0e4a242c70980391d0606442f68de7049e016452b8ead0a5212946668a55131a184c66a84e91b2a20a40f386b905361e4c2068015008a166c07f8dd30e3621420a6c14d056a295431c414d829a295410242b58e4a05fc52983250f4600cc396824f094629540bd88070e86029c0fc84e2840b0e842c9848c829b0e84392872d0066202c0c8817f0f46294c399824f00b20fd452a84e903ca07a413987c70f821f243a1859f143624ac522826f0fea183c3b6895313de053438682b50fe201ec10284c70842278c36687510a2e0dd2139c4e903ca0e840b78593129a0a0430785170ae61c3450489e5078210644f180cb84e60e9a00ac5991ba612d47568599008a374c07f4013802a004c42680ca8aff0b4c166857e910319d444048e79262205447c472d949e1ccc1278059131a295238dc97710d205bc44d824f100e029c40e44a5894a295a03fc07f08e9139e27383108067293452980330a5213fc166897d14a912963d1817f0e4a1d0c155c26f11dd02c6252869880671ccc4de80b10556294c019872d14aa093c02c871a8e5b1d4c0e9817a8e37293420f85ad0b522b4c4bd819109d10aae52a8a4d08ae0aaa20bc3070e5902c601987c7148a2934399824f00b2293c180843f14aa08ac28c828102d6059430a89c50b9100ce02c824f0e6629544de84170162294c0b78715050216b42d48ad3149a107c3d1817f0e4a0644274803312f515b650589048a73293420f82cd13ce0f1449688e7067d02c6399824f00b202c220bca4d14aa115c155405395a6140c5268053083e2924426871b111902c652a898d149d014e526841f15a60f1444689e7059a13fc2d38a3b067e014c2a38539082e036c03180b1035d0c9e19381f9096500ce2b681d3064a00cc52288070582171431fc0a70c7d110e2c8844306e9282e3c98e0693cf0b342b9807a93b710c4045888c8f170a6c3c549d99b120fe24dec3a1110629520f7cdfd1bfe1adc1ea83cd03dd25ee1668573078a01ec4bd486d942221b24ddcbfb0d7e2fe22b6c1d30ad92666155810e931b05bc28c8280929b05bc188894c92ff049c068494d92b60a02495c9ff0e86127c459859e87f31a941fc491b99ee20a2485c8d90e4123ce52684ff0bee0ce416181a902a228fa232c46512fd0f1616685730789223616685730779201e0bd87a1121519ce5158a568763154433941f392620ec40f945d7900e175a440c8ad0e410b461688a5489770a7c25d4275999a13ec13a48399c16247447d8a8c8f1703fc3c5883890db3354414c4fb13051b362c8858d14c1143652a850d0b9d0b1e04b888082e713cc4a140b9883a26dc52685010d9a0b1c218833701e202e40b9407d80fa285a350ca4f06d2094628c888c849b23044338a4682170934128810a81cb027435080e48fe327644ed89ff029a126a3f1c1330f091eae37e89d68f3f2954356474f94a625743f8400d814e00322d3ca4d0ae6107c2d3432d865a290a390c93110110606527818114a512f652a865115b612f21b9c51900ae10fc1b942db83520c7416d45d78fc61be212ec86d04b9066e0cd85d7148d178e0c784f90e6d13ae27c84ea8b8f295c1fa893e85fb0bf42f18a4d06fa293a068c0d10b8e23ca36bca4d06160e4a35dca571166212a34ac40d05ae1a52315c6690f5618aa1e5c93708320f2c1e0403d884e00f2131c26313191a46132892a8b4323443c9879e8a97399c49345419b12) (ReplayFast.packedGroup 6 0x22a425b80ad0e1a00ac0d7404794a60c84294809b0912293c38e80130e2a2954211816f0152010433f8a4f0832104c127863d0c960a6404e80468153207c02085930152145c0c880f5052e0c1a054c7230f3900ae01581da8137010424480130cfe29540b78a53064214a42c98a4f0e3a207c4a8842301860a7c0c985c510a21c5c05c896f010a072404d80410bf21afc05a409b8152146c28b817b0d0a18f4170809d013614fc3c28297055d02a614084b700960414054878e816b16f414c809b0c790216020867f0e821c9c2fb85bd0136235a009ca5514a614a42448a4f148a064c3c488ab0ce2171438b801312de02143a4817a810b1c9433a87af14a6199c39389a7002a236431f401394a614a4522819314aa1224527881f0f1222ac2e287170e4a19c414f816f0b261c741d08423002607ec3a48a7f13a6101445e862705a61c9c3ac401394a60c84294848914aa05bc522829f149e1e2445581930b8a1c5c33a84190ce21ebc38e8667002a11b41278a530e4e1c941fa8191149a17143a5841f074204040e187430f020c0c38b8461014e05bc2c981a9109a094c12a8417016a0cfc2a782e1002624040c2881f0cb2021426941018742107c52987270e4a0fd40c8817b00021fd4363885714a60fd408087ff08c6183c4f3858b09fe115c38688070715215e0b7846110ad11b652b81fd111611b442b47218cea294c39387208c7f19d4527881f14a625441d089110d0a05ec1708781082e18fa3c4c489149e1c745298529148a064c14f8a5502de164c40f88510f1229344df88bd08e225b431c48bd94aa14740c8828110671e7402887168f13294c19085290912293c38e8a4510a2030c52a881f12a2108c2e288df017107263a4817a8173064c52a8717053e05bc2c98a4f0e2a1e2428d87230a3a02e428088cf037623740e482e111791e260c98a550e2e0a7c0b785930e461e7220cca4f083a104c20c8147149e207c4a8885d10662484457817a8ce3294c3388a4f0a520e8421187250e4e16f43ac82d3058d104e392878886ab0d741aa8412891312244b6847114aa18e246fc47112da18e233bca5508da19da3fbc07d1199122652a8a530a521fdc2448a530a52296c52a85190e3a06441cc84908fef0e8421181fd058e0b14063449194aa164c28c879b0742140c534885508ae24c434c854f0141122652985290fee1c542d485ad060e295452985290fee293c1d08423137e202c28e84910a5a152433d809709120ef2248c27b14a90c1e52683a1072613fc4ed8205060e213446084908f8b146c3ce441b98d609dc07e82270f8a106c5fd47f794a614a4210479980de237a20dc41b17c91dbe24f8725090b1c9c1fa445d831605ac3fb433d949a35fc19e432194a60c842d88528871b1efc3cc43218642294c22e8528864329544eb8a530a520c8452a850f0b2619ec3b78503090a0e323d4c8ad0f5125363e7866692631e6c44643b7949e25741db492d849e138a2c8cd890b211e2639387888b231dc46ed42a59bce010a13cc591054a09e23c4c8d90f1206b21e7c057053e29541e7870f82de1c3a1e7c93914aa22340b785930a32062c10083ce91bb1fdc0ef851b11b9223652a87170cee06a216cc2d900e201543944239948a19fc11c47218e421c9446c4733949e26b44da87328f93012c0ef47338d0a156e3fa817a8a73029c0b787e910391366434874304dd1276405876d09b105463e4800880cb295c29c830709fe0b3420f8a57074215cc22b855b111a279c032884d11820544399849c9157293433a8721115622bc0bd431b8cde0c6a271c59302de1ca427180d300e21c5c031898080a7164c526805309fe115c3f887068ac3293420f856086331c7452281910eb50c4e189831900650e9e1d38a56925714640c88398921f01544c6490b8e4e26ac47c48e38d4e074c0bd48958d4e1c942414539874213fc2b982cd08ae225429c486d8ea6074c0bd48618cd2294c39388e68ce7295c0e685790ce5217652787cd0cb20b84402485594ae1ff43948a6a838b295428c8a45087e24cc33b816f0022075c0e288c114b9210639283250fa91c6e093812d14cd1b763b386ed035d18be025862e8bfb29e40d744cd899a26421c3c18f0e6224dc32f41179afe29345278d950bda045a19ecd890ee105564688e671cda1b7470389050b76055419e86e9070e2752188c0590bfa0c422fbc7410f8e0a620bccddb0ee21c6c6c44177948619a40bb817885af1f4c16b88408157290c526804109fe02ac18084270bed214600f801d002e290c0618a728dcf30443738c0e878b0dec34b4183949a24f41e2818286e70dcc48348258cfa1eda161c3070585161627f8a7d14e106c652180c30082109c52b81b10b0a038438b855c900f012c27440ff9b2a293c14d80fe8ff30a7c4a38a648587010427f82c313291fc652485a68fc30c3c40583928f83269c4d78684809301240d447b18fa2209239ac73514e10d166c58d9f068917fe1da85fe8283057c4dc40f58a36147405c8501028102ae5218427008213fc07a80c701551e8e2ed810e8e6b241c28d88e88e671c0c2c1426999c609a4670472d8042007c068415f82be05c417e4019802e0064068471b8e2635fa252c4a50a52294a378ca550c5a11542cd84b681ff03fc1da89d88a53295c3a585288bbf))))) (q (q (q (ReplayFast.packedGroup 6 0x13a4049804b0f1d024e0ab8a6d099612540d44085858a1ca203eca550742220a01bc12f09b100ae232884c8027294c2948a55002600dc04286a70bb219a4049807d149e146401588431499024e52985290026021452a816f0b26024c5278519013622643ca8457005d026e52986a702f5024e0428a5311c6004a042ca530a52291452a8013006e011c527886d03a60a7c0b785930e4e05ec4c7831b014e207203eca5303a6208c31b87af141e294c294898f035a199c377824f064d00de529801314aa0c8429480370f3614644218a4d02de19dc39480470d4e024c569808500fa1f72049ca530a52004c52a80370a32210c52680470d4e05bc2c9809312da226c3ea817b08ae00ba03ec7250e4e0c9452a85930e4e05ec53789a7108201f401780a10e2d024e529852914aa00dc3cd86770e52164c1d3402b902e264c2de86ef0055011e33b879b14aa29140238032810b294c29486770a06031a03ec7270b7a29543ea858312cd01b603e87770f0a01b412c4047818602e201bca530026293c0e980370d4e05ea01bca5502de294c2948593149e291414f8037149a26fc405871d008e1c3c0fc8903117a11c44b6888a808f294c00984eb04f6295201bca450186294c2948a5502de164c01b81f90192088c4084037948a1714529852914aa164c00984eb036100ae3f689bf141e295426686208027294c2948a550912004c01580370f360f3c522872510c210c201bc5d90e3a29140eb402b94a614a41d080130f3600ac52a874b10a900ae52a80130f36294c29483a1005625b442a402b8912024c33f8a55002614643cd8a530a520e84211804710ce024c3e38489002619fc529864f0c0206442fb802b14aa1464211852910fe00dc52a85190f360e8421180c3087e21444c3890704560b7406a86a101e2036c25e83c302d621ea023c59302de19dc394871d0e46138c12784990532011c0098a5514a614a438e892b0f3619dc3948593084601040424047949a011c3b987170116028432980a70c020a1a023c48914a61c9439388d9002614a44ac82e10e7605ec0e18503126100de30d84a5080a0fdc20483670db900ae015896f006e1d240bd4037805625c44b7896d08e2122438e881f012619fc52a80130a321e6c52985290742026c015897112de11c4244871d012619fc52a80130a32108c52985290f8e193c2fb81910c0221fc0238a4d006e146438e867f03221f1c529864f0c0217dc3cd85290742030c4288987120e1c9c0bd80f90386195c0d487d1057900de30d84a508121d9c37680368137164c33b892b12b224cc39481c706be10244c6824f03220a64393817b10fe23e431e81af00fa039201bc933035d00ae244801314a600ac3a48413086100ae24483210e3a024c33f8a5312aa295400985190f3614a41d08423005600dc33b809b00261e6c529852908461224049802b006e19dc394871d0cfe295449585930a320e84020872309c6093c24c82990109026e52689bf082618243258191125a1352042c315060a1c5c49c814b035e024406f403786421c5433f8a53150e17dc0c88609094a14044df8405006d00ae24483210e3a024c33f8a5312aa004c3cd842314aa14a41e780850bee29344df84130c1218f404e802a812727ec52985290912004c04d8471012602a452a8a450456015c28c879b0e4621fc05a40a9948a015c21f80c314aa14641d082dd06ce03541b4840501e20dfc1c080db04f214fc461858d0ade2772049c489013625c44b78683002629140618a530a5211c43cd83cf0e82015c21f8a550a320e84211871d010a2934391887f01260b74393817b11b2070c326860b101202744ce88c90dea05ac29f85250f71021642887230109026e52a8a45013608ac244832114a614a4009879b00ae10fc28c80a9149a205438f819110fe02b405a40b988de071205ac85108461c34194845d039606a2056c3a10846035416340a994a614a40098a4510a2015c21f80c314aa0c0410e85c9075e16a42d6816506f20ddc4ee858d09ae115c3ef409b94a60c8429480130f3629141e7874110a2015c21f80c314aa146424483a10846254438e872310fe0214526841d0826216c0e18681115e193430587170126027416e88c90ec614fa042c51906020f141b94013802611c452a896d0c7100ae32787c70cfe08e40618120802700ac52689bf14a61224527881f1156004c33f8a5502de14a42c9871d0742108c209851d03861d2431e8191013a260404287730e2e1e1401a82b1052217dc24c8798810b0c842448a4f103e1dd40158a4d14a626fc39280130cfe10744858923139e167c29484130e921c645318a070c7a027445786230322295428e88ab12a2108c40288a905c2265c042882d0de60d22042c80108420a842d484090fc500ae244801314a600ac042896f01361d240bd408594a614a407580850e96295431c409b868e05ea042c489149e207c529852900561c9400987af14aa05bc2c9871d0742108c0c8834709321c9c3ac84571312279c28e879c8057295446f802a808f294c0428409094900ae529852914aa115c2118a530a520e844f38a530a5229541d0802b03f61d2c535402b8912294c294802b08121082015c3210912293c38a8041002619fc52a816f14a614a42c9871d103e108c023824f0932064414c85a501ea) (ReplayFast.packedGroup 6 0x1ae425a8c6b002607ac52a84731cce1d2c7568e131caa294c1e980e5031e13cc22a81730092262c3c98bf9024e379c2ba82eb0d7a17bc1778a2d022e37d4705882b0b7624145068e071096016c6f840e98d92148c0658cf70e960dac39387b70ed610b2072ca57149e29342f68d951afe33dc23c800b0a46032c31286ab089a1ae425a8c6b1d5a3a0c38e8c7f0bce28442f78a2d022e249c6ed87711b120dac42586bb116a05ea04fca5500260b3427f897c806f004c529830b13ae26cc2d7845515120b3427f842314ae1d2c1e98037013e175409983fd134100de52b874b075213fc3454011948a0a7c0618a5502de00dc026801103fe1464086879b0b061d5c25f84c9048210ba01bc037148a012c52a81e7053e064438e84e881930e742e5405b86d6164201cc4ff0b8a0b3406f89b0806f00e401b803500262a2452b8a5508aa2944279850f148a0a8c0b7829f01861d2c52989b307a6262c08880a3087613142c789450a29012652a845514a21b5c52787e1084613cc0c7850f02de0a7c0618a5710a22a2c3c785830b1616041e9857b0de228c44bc88b705c20fd4208805b0ea217ec46e4039806e2954522829f006a295c3a58a530072226c5008917009221a409785390f0228da024c8431afe07ac01b8bfb129e2f9402482b70a7603246c48cf706d501265278843149a17b45fd894f00162f9415b853b0c4a1aac6bf803712ca1ac40f58035019205fc3478d950ac61034529803914aa004c3018e8308e63ab47098e550ee20b5c36082ef107a23444158a591c1500e60f5803714aa004c2398e6717f600d47568e131caa374c01c801314aa0b3427f897c8073293c52685ed1afe3a0c6ca894f19ee1c7438a8c7f007231ac13b86b9027e259425a817f06d6012206fc4710eae0f4c1d188928193266c3208c6b0e2231fa050ca5510a2160c16684ff0b8a125c18e80a10b8a2954428858309fe0b3424b831d0846030c2c285430b0215ec3c780c90116072c4ce811d023e1e9a060ca5714a6226c06040c9909a0b6a060ca5514a616644e1859b0161020e2da83b0806f00d452b874b14a6286c0418036813f0b341e984ff00f60e2a041ca55148a030c026801103fe10fc02b810b016211c422d89570e1500de0098a55006e293416684ff12f900de52980350e8a295c50d874b1d5a384c38a80c1074a0a744018dd3149e17b46ca8bfb129e07ac04f862518d6020c2f7800b0d5633dc51682e70d7212d40098e551d0600dc5f280df0e3a31fa060c035148a294c3a2842301ca030406440e594a600d43a28dd3149e17b46ca8bfb129e295c0f5809f0c4a1c5463580830bde002c3558cf7145a0b9c35c84b51d5a384c0098e551d06039401b8be501be1c7463f40e594ae294c42586bb116a05ea06fcc6b1ba629542398e67148a20dc5fd82a901fe05e449340c99172117a050c4710eae0f4c449409f944e106c3668c86806b29540b784570b261e0c04f803501921f7c33b89590a3224cc26382e10856140c1a1879b1262031c39480a101621c34027803b007a037c2d6813300e60e14398872303c1037e22b8a530d4e247c3ec817a81ab29540b787df098e14643c1837706f61cc443740c9949e29542c9845714a600d404f86a70192066438940c9949a0324251817a81971c7413b40c98ae607e42ae409f8192293438a8712805716b45698457149a13fc020842b084e29140618573059a1c2401589a3066e0fc404587d7078e027c07d81288193291414f80c314aa115c2c980c9009a129c05840c994aa164c522803514a6293c06480cb01aa1d2c2a784a301be294c01b885e81bf12ec053831b02f5035613d8a54819729542c9845705e10326009809a8107020c5084037806e294a058ca550a3202c2041c13f0dee31fa03ec4f30dfa22fa01ac03502722932015ca4d059a15cc1c984ff005500d601a87150f3615cc1d08a5508ae14643fe85930a061ca433d8a8512621704248889303ce064423e4075948a030c08c8091022601d44244049822e020a01aca4f0026294c52a860f00fa012401a85d90e3a25740c880c90a9e1fe4228827300e205ec3fa836481930e842b98a5508ae0e6c0fc403580fa16b4009842b14aa115c2b983a1148a140c2c9816f053e064c01a81910e3a024c06584e904f6012c2a789d313c100d6522829f0026140c024807d0b6229543078457149e15cc1d08a530dee04bc0c8872504f6153c50d84d907ea00d438688070e69020e2c88926806b29140618423023201ec04180b5058a029c0d48113006a0fc4074404994aa004c22b8a530a06026c39287270c721d2c1fa8049018e00040bd864b07561bfa024ca530e4e1c94009857314aa115c03e85b101361c74064863907ea153c3a581910b26108c024851b0fee02b401d82c8809329542c985030c1e10ac22b8573084619ec03884cb03aa0354127878503960a64048867d0e1a278400080490a4103560ea86ea819301f42d880130136295422b8a4f14a61d04541872703221c9431c83f50172103c14888250fea1d3a05cc0130742293c529864f143602d44ae8a5508ae15cc0568a5508ae168c40240b581220ccc1eb8848815b293c4ae880b0f7e278453881d111d2121c311842481530b14460409b94aa140c30784570ae6108c52280c30326233c14f81910e3a)) (q (ReplayFast.packedGroup 6 0x160c03288510b062a2c24d819f03462892034ca550b0601944f080210e3a241a032c5890b36122a00ec01114a6293c4a8802b08460074522881f0186046c3d687150d2e032402581e70076004c2b9874b14aa041428d8517154e196c03287f500d2039c0458099113e1a040bd4105802200ac211801d148a030c08d87ad0096079c3a581050026026a082c19108650266460819f033a0e4200ec01114a600ac5228a4f0e2a004c52a801d0a2e0194009809a80cb22042158306803b22b452789510186295430784230132293c40f8a550c1e15cc0e8801d02ca06240ab84cb0ad2125425f82e10b36151431d8181014e274413e806481331e3c215810511020c1a032c8c10131011e3868507035d00ae0158a57008d00ae52b8a550e2a004c0158a4f0022004c390809b14ad00ae526802b00c9072617a81c884e311c422b884a83df379c0c141c782f2071a0e5c1930dbe0b8c14a81ca83db07ac3fd408594ae15cc535808500f5000e0f7800303d9096604883d708e9072636d81c884831e5c0b042399b2a293c35c83b50d1d07b66fe8dff0f260f541e681ec845335fc52687db197e28b408b819303060bbc6ed86d10ee205e46c482b3065a0584450866309621e4c2144183832637c417781830da220ac0bc881b038f0acc73d81c6843b0bbc41581cb8da2206c0e4c1791cf608a40e3c4b102c105762ee8e0902b9071670382ec8363231436c41ad918a39ba0d3c8d10db106666fb8e0c832737d436141839bea3832005c00b0d5505e6756869c82e73ab435141619d5a11120aac09d0c15054e2718a548297146416c413f8306290a09cca8111b904de3f88a4c826724ac52341238cd6239a090c8ef14ad047623381a682231d2418d410d8e2a292a085c727149504162d684428203263452340fb90ee0e2207cc0490b3903d63928a4a81e31c7452540eb85be2952074c62b1495039638e8a4a819713dc147409f88b6054a02dc78b01fd01261138574802301240088a550a3200d6391871d07310046008803514ae294c02d8451013e226c4478a36813f108c008803514ae294c02d84510e3a1fe452a80490a3205bc3a585d9111e09bc2c381910e4a05ec3cd8431131a0fd440986350b36027c56b845b0ca217041a9835b0be5027e52a851902de1324058802f0ae228240b0868680b7004401a8a5714a6016c44d89170d4e25dc0bd405b97ca11e40058011006a295c29180cb0c4a1aac0f58c6b19ee004c6f38ead1c2639545298dd300b635fc226809f027631fc2f38a1101d217bc6c48a2d07f21a3c6fa84b50d8a0bbc07289b31d05039652a84731caa03942d0883c813f016c6e9803514ae148c0658be5009229543a58e130026294c1e9809f1b2e03ac27983170a222a2422a827f14e221445fc871d1caa063c0b987931bce11e400586250d5633dc6bf844d18d6295428c85cf026e15d42f78a2d0d1e12d435e82ef08aa295c1e984f314e2073c21881eb02de3ab463f82a9141a36244ec884b10a6367c6fa8ccd0f061f7c41c82f3098e20ac08783871bb6048c6f8815481d700d452b874b14a60f4c024879b14aa03ac22d87570b820c7449d884e81d73a0c04f8d97006a295c3a5801314a60f4c02d8d7f0092148c6e980cb17ca3ab4709871d14aa14642648479001618943558cf7089a10c40f58c6b1bce11cc72a8c7f03ae179c5fc8a110bde28b434784b501ca1e4c4f081370d7a073c15482ef1b12276441e8d9f1bea234441c882a81cb24ec52a409f806a295c529874b00260f4c5f28523019633dc02d8d7f0092108c6e98c6b14aa14647568e131caa027c211879b14aa14640b78ad708b61d5c2e0831d109e0d540c48651048208ec3f5409f899209c404f818f09e60c5c2888a8902e609fc4c5871d031e295428c816f14ae283431a88530b6e1e0c3ef835d06be0d3426381330f6a184204fca550a321324478847900161894355844d03d63a0c38e8c7f03ae027c2f38bf9026e2844154859d0bde362415686a50d1e103452a81d717f231fc0f58de70a3211cc264809f0f2604dc35e82a90a81027e52a85190312203c2b4823f06be263202dc5230e25012601a8a5700220124529889b122e1a9c4bb817a8093294c0088a4f12ba29540b7803514ae01240f3805b149a027c3fc871d08a2064401681df0ab60d9204fc05b1afe293402480190026374c00880351d5a295c7098be5013e2f9423c81eb1b2a29542398e5514a633dc29180cb027631ac3128c7f110a179c50880e90bde3624516877107f2376c2a589b31d05027e02d80490076004c6e98011006a384c0f381eb14a6293c4ae8a5502de11cc7338a570e963954072818f09e6143c256871d005a076c39c80590cf21cca02dca55002613fc166897c8093293c3f08a530022295401a8a570e96027c52680490ff211440c88a5f075227d430684510cd21ebc527895d0e9618ac4a6817b07de1fd4400404997ca11e40058a4f013e29342f68d7f1ba607ac52980111b2a004c52a84731cce00d452b8ead1c26395467b8523019631ac31286ab089a1ae425a8049027631fc2f38a110bde28b408b80e91b121dc46ed8df70a9624743628e8310560b8c0c781730b761e4c4828e071bce37c2024cdd3149e027c52685ed1b2a35fc67b8be508f2002c01a8a570a46032c31286ab089a) (q (ReplayFast.packedGroup 6 0x4c1958a4d0586010427f84270d4e255433f8897149e207c07782d512521c94391871d0e4e05ec4a18a370fea140c2158081018e1c64514873d01c60b4c14882990eb21ce43e787c1100201641cb82450502077c1048517126d004e52280130056030c0ff402b948a00445278a53003a030c0c280130232028c08983df011e1e12009c01d006e004c01580c08027007452980370022225c52a816f148a0a7c1ac8a5712ee0d84341874b149e254440f81850d1a030c4908a4d00ba0b0c2e280410026079c025811b122a1eb401a81a1113d004e008801d14a600dc1ac8a5712ee225c1b08683149e1a345268041148a061440f895112420174061801308e229540708032806f29140088a53003a225c52a89c3053e05bc2c980370a3219dc53489330d3202fc46081e0806f004400e801314a6293c0c2809a806b0a2c205878507e6018c46088f2806713fc044402b948a030c026401d8e2a00445298a55003a00cc238845715ae116c52b88ad0e9611ac2cd816f006e146421886510a6a0b74211879b005600d40d7870d01be055c23b8191037500de529801d002219fc52a803308ae295c22a84710e96293c01c8719006d00e65268393059a0c3406f4037903e295c456846b1432191424e4033806610c400e8a53006e295428c80110a6a00d43cd842301e200e4015818b013d00ae2e0831d005500e652a8519099205bc0d7870d0162062411f872303b900de0198a5714aa164c534851901e204cc34c84230f360e8404240338022007433f8a5500661d2c01c850f031e13cc01b803b03ce12b40788739147900de38a8c6b10f2294c52a80390a1e004400e8033115a004c279818f149e1b5c29a8be5044e18942f68a510e9636542398e6703d6374c72a879302de33dc0788de7110a31fc35e85e7142217bc5168053006e35fc08b87a505c61b4402f89b31095017e666836b1b121dc46ed8df10572206c73d817305660584254857d1cb2071436f839500be2f9409388510c25017e0d78a710b161bc2029c573074216c408e8818807300445298a4f0066108c52a8715002600e44408191149a0e4c16684ff00820fec53c858701b900e60c8871500720a34207403994a60074008867f006622b4527881f05aa108c3a58a550e2a1c6402f8409080e10041238393125e248c01c858b0af616243678a1914260fb41f789cd06460b8404b87230b6e14fc23a85170b06084423d40398e2a004c008801d0066294c02f84010812374c6358be5044e21e401c8a5500d2259467b8a2d03d603c463f85e706d603fc44e8239096a01945fc8ccd1d06108c2398e671caa014c47d812700f60bcc1668de71b1626641ca87a500d5014e0098011003a00cc52988ad00be101c1c980f10e46014a035cddb0dc2072a02fc5871ba61c546358be5044e21e4529801300220074019803914aa22b4034896519ee28b40f580f118fe179c1b580ff113a08e425a806517f2333474184731cce395402f83fb07460e7c1ff83931bce09340c9805311f6049c3d282f305c6362c4cc81c880bf294c00e8011006622b42118a55002606440158a7100d613fc02f405394aa294c029806b94aa05bc4f085830312174c11f84be80d319fc456874b109617844b0810b0ed210b202fca4d00a7146c05640398022294c01988ad003a293c40f82d512aa108c3a5867f14aa1c540098573074200e4035850301e2014c0638001058a0ef404e84d102f5014e0b781e70742064420782910e72227c393805303ba017c02c851b0f0a112c04e842d0a3900e61d0842b0ae6108c52a85930a0603c401c80750b0601a4410807a80eb00cc00e801114a622b4527874b0cfe295400987190b260e8438a842b0ae6207c16a84230cf6126c29f851b0a2e0b4c1708323060e1abc4388873125e05ec05683ed0c96096447f406b802219fc2fb8191081d01a62c181d5119900e652a801d002200cc52988ad149e004c1d085731436193c05a80b9067629c2019ca550c7100ae048807f0f09007652a801114a6291400e847108ae2b5c22d845914ae2354456846b0b3605bc015851903fe194416e870d14ba0634019402b94aa007422b8a5702de2914527871d00d200e400e847114aa0044527871d103e294c22b8a5702de291414f874b0e2a214403585170a3a1c8c2808943035e0b2c22b8a57115a14c406f80510e56077c20283fb048e00aa035ca4514aa007422b8a570022294c4568a4f12a2207c42884710e3a108c425816f053e11ac2cd874b0c3a116c22c88d515ae194414082e100b2014432c875701160294332806b0f0a0d3c05d825508ea047c52681af021221d40e882930a5e0b941ed83d880d30a7c0f3804b0e46077a015c3c91195007600e8a55063100760158a4514aa293c00e809900ea01a204cca4514aa01a40158a45149e295401c806480eb00445228a53115a004c06184230e9600e452884f30a1e2a2c3c7858b02de1bc2034c04b03ce064414f871d09d100e60088a530e9629140098881149a0e4c1f983fb007201d42c140658022294c06184230e9629540098065154e01a400980110846030c0c8858714aa294c3a58a4f00ca2a9c28d8951103e214454589e111d206240f184250e3a070c14f8093027205b4170823b02cd01a60508a4c80cb22b44288069115a062c0c68a5510a2) (ReplayFast.packedGroup 6 0x2e60b7829f0b2620740538053075a07042208725140a257a04fca4d003600ec2518a4314961d4c0bd404d9102384c74184731caa1c740eb8e67007100ee6e98a431496293400d88811c2602d40f580471d06291452a84731afe39545f18479196e039c062809f149600ec6e98a43149a006c4408e13008e02d40f58e8314aa11cc6bf8e5517c611e465b80e7018a14f42d485ad0a9e33dc0728715089a31fc13b8c6b0bce32fc3ed80ad12d21a3c6c489d9096a01342018ddb1bce064c6f882ef033220ac0d380b9074207f422b85871102384c0ad8e83148a11cc72a843f0ffa185412b80c70a32161c6fe86470252126c1d983550981031e733803681730e5436f84931cb206b43f784b1040e0acc2be89f8813f399c67b80e50e2a113463f827718d632fc3ed85e7145a25a43478d8913b212d40f7809f1bb501362c380b503d62fec5228cb717c60f9449d871a8077374c5218a4b149a006c4408e13008e3a0c5228a5508e639545f1804d1cce02e46358cf701ca31fc2f3803b03ad02e638a8a4a813f1dc40eb404d94aa01a2023ca55148a00c201dcbe308f232dc0738d7f089a031411387db145a1a3c25a8de7045100be0f387c88037295405e801b14aa09ea00dca53016a295452785190036013c0f380e5032205bc0ed401b8036290c72a80b514aa00ec65b80f1197e33dc5f18479018a1f6c51680e71afe1134444804717f2365c2b18a4b149e293428c802f199a13ec49d8cd5130602ec02640538316027a017c89b149619a40ad87530eaa09c450d87050e4e026c13787d50b0e02e40b782e1005e12f42a288e4809b35fc6c48a43108e29340f5847317c61c5438e8725013631ac63f866d028e1f642ed80c71bba399c17085df00a6115c4ac4047949e03940eb403b816a295400d8a4d008e293c28c8a4500ae079c06d822b007606445278a45087e08ac02b8a4b0a321ec407181c30e3a05ec0ed87d904960b840268112808f02d452a804681b7062c06d404783222914115803b013e0a7c5278a45087e015c28c89c5008e0d9c189403b8c2a062c04f401b816a00ec52a8a4b0e46293c28c804f002e006c386871d0a41038e072835681b705ac07281da8077295405e803a80b7293c31881ae8077295413d8a430076292c334858714aa293c05a87fd00b602540ad8265012202cc36985b50e3a1ce4487405b9ba62f8c23c8cb701ce35fc67b844d018a02d401d80f10fb628b444484b5197e292c2c38a551caa290c0ad85e91d0613ec49d80d110ca299c23880db199a33544c18a531ba6365c6bf8a4d08e614d43c98e131bce016a06dc7270e4a03fa02dc05b01c500ee05a8a45053e293c522843f016a015c52a8519020a224401d80db035d03fe0908a5281b7059407f403b8b0e293c28c802105ba0b2c4f0821f0076036c1d18a22820b29141158a4f00ae146430a816b01ff039414040fd8b06130c0d740f197c611e411381ed0a4e31aa04dc6690e4e05ec220809a81df35fc5268d97149e32dc3748dfd1bfe23ec1e8891303e208cc1348042813332dc5fd8098815b32dc3be80ac813303f465f8cd5130609a204bc0970ebe0262029ca531bce180c24181930f4a37c4709805281c337c407040e7818a002a06ec5870122037443240a189e6056c21a822d0141038e6c487a51b3e20ac5108a1d00fd038615c807e81bf2fec5228cb71afe36246cf85df05ae21640638a211822303c0e886e505f903762c381590772098a063cd7f1b12367c06340d58c9a0552032c41f00c90326169809d11a60efa063c10f144225fc1f240c3891e295a044cbe3148629145fc808880ff1b0448482ef00fd03063af8482817f2f8c4a48a42817b161c39740bb881a1a541be86a88173050c2e140b5949602c638e8a46815b0ab427d40ab8c0624241c140a5943a00da050c1950379026e31484d0813318a431e40979146173203fce5900fd02461328230811f396c042408d949a1fb44e5844e808339ec020408b80ea399c51c4089908e08d2042ce670db639a473e817305661ad40b04081825a1b9c35b407f835a01d60d881c680db365452785ff046901ae2398a5480630a8c018401d803a1ada034c3a1110501961d1808c8063032c27985eb029e10d40ad8587039a06540d480310bd215440518095045a0a2405e83e080a70bbc415805280c7379c0c98df103320872030ca570742111a029c81b1212014a02fc2830abd017625c856080a739ec72c8e6900810136030821e8083069c365403d949e25741c64033853600ca01dc45b0a321d5c3e8865c807336546f38a531b1203fc6cf8193030600661778ddb0da228840bc801902be0acc35b8240806f206c73d84b10d8224241778e59036239a417c40358a362744069402b8fa600ac16b4033881a1a54015c5ed106100760a086de8027374c48484931bfa37fc47d86df07a225ac1ca4011803a0044529801306562934161804109fe109c3538955112e29544e1816f005607ec3a587470e8205a452b8483104e031c2158593010201b42ae8a290e7a120406a853f097e293c170851b07d2134c191402b8e2a00740088a53112e29544e180130656293416186a70cfe00ac01e879b0a3200cc00e801114a6225400940338e461c9c0558a37052217dc2c987290e7221ba015c71514aa05bc00e801114a6)))) (q (q (ReplayFast.packedGroup 6 0x2c66e9833d1bb602e4054882b05ee0272052c1c500e90286590862c813b01ac03a4099818e1b7c51c80ef011d024e41582f700eb28e403a403d807a06ca00ccdd31b1227646cf80a9003207ba038ca4714aa146401683710b061922030ce7509b612844e9403d8c6e0cbc050403794a61d2c33788b508a21d0c3c08a45014e15aa001c0030e3a292a001c79f17c611e45238c7f03da189400581eb00c2292c0528a43149a027452785ed1b2a35fc52a859302de030c01e817103a209a4049852d19ee113435c860f00e229145fd829f0e361c542f88c6b142203e415485ef055a362419e85630d2a0b5c03c89d3148e290c5278a550186115c0b785930f06399c3078071148a16a42d684731caa3a0c52988811c2602c46e98de71bb602e46f8882b006e37f46ff86470d6e000c1ea880d032222ea049ca5508ae164c5424079948e0a7c3078a670e1a012c0c884e880e3291c529874b0f5e293c45386690a3e0644228895d0cce01c40bd80150a360f9a01ec09d149a293c5238061014a292c52a80c90a5a152452180c30c1e140c0b78593007a291414f80d7149a027452785ed1b2a2f8c23c8a4718fe07b4312800b1afe01840528a4b14aa032467b844d0d7207ac521803d148a1c5463585e7142217bc5168563081a2fec73385ad0a5a152452983a10186140c2c98e831102384c0588dd3022e379c03c80990a86024c47481c30849035e38789d30126299c386804b032213a204cc4731caa186438d87a50552026203cc29f02de146c16884bf0b06028c12f88eb00f209b44f183c0807b1524527880b14a61d2c52187af114e05dc28f8191006a00f2064c5930ab1030e529874b0bae25b406187270e4a05ec43583f50f0229940538252818727fc3b740b19486085c3a987fe811b293c5f18a431bb637746e98395011a269463581d8814b0294569844714a9029652a80c281431f9c1ba409d9496294c04e871d148d0276030809d14861c7405080a5148a075c52a40a58e461c74521866908a229940bd800114861e4452a860f0295028639187270e4a0fd438e896d13fe231c52a851903ae29143348a6508ae034a04ec27b14a901865298579149a00ec4df8a4b0142293c058880b0e3a29540648a4d0142293c0528a4b016200ec2d8871d14aa202c5698579137e290c334872700c22954238896d11b5018620e876d0e4a14744e787230b2605bc34880d71496027403040d7914a01842a485d702f61e74220864b09a2093c277873881932914064803b14aa11c44b688da81931474391859302de1a440e6829f106606e2050c03b014229542bc847112da15742c940a181422952063c6e101e502e63e581988143028413d40a99bce064a050ca4d01520294525803b148602e452585b1102616a42d68ad30af2031c33489450136205c409844112b6202c18787230e4a26ac3ee839907ea192c0aa8a15014203ec2a883dd06dd031e52280e503ad02e638e8a46815309ec526803b137e02942d885bf148e292c4db8a6f04a2164c2a4816f02b624ec04880fc814b295403440a1942a0f0406b83bc813f29143e3866914ee25d447e409d8e4e1d54526821512da26fc2eb8a7707ea21ac0bd89f111da19343c684df07de298c30580ed12961a4c064890d0cc1007615c801d052901960328a46813320ac19e80a480cb079c02781da807329144aa877e801f0d0400784ff0072019410288c113e5019627f8039059a0afa026c6690f6d01060fe83308077006c52a80bc802f005c3174039859a0192014c75f116a18d200dca5504f6006c5258029149a00ec5218a530063128c04d402994a6374c6bf8be308f232dc07380c5148602d400d8a4d14aa00ec52580310e2a31ac11387db0d6232fc01488e10d1e12d46668cd51102384c27d8e8303d6211c2398e550e3a399c63f85e714061eec6c489d90082115c0f780391bb6075c0878bf90b7101065f18e55016a2954521803b108e374c0f58a4b149a006c0188e830e2a31ac4408e1300521c7463f8de7196e089c65f8479018a1f6c4708d7f199a335427d85e714061eec4ec8d891cce039c358868f096a11cc02081ef009a376c5fc87a28083399c0b78473196e01a429e828519ee1e0c13a84031bb637c40cc882b006e37f46ff864707aa2032014c93b02de1c54393880b02b6161c33487550e0a064411684dd013a10b438e80290a0201043f940298e4a1474090860f14ce1c34014876480831d344be4031949602d4526801b0076290c52a872703d6056c6e986691afe2f8c23c8cb701ce031422a818f09e6032c2f5871518d6089c65f87db0d6200c467b8887145a0cb43478d8913b212d404c87050e4a333413a81f30806384c6ed86ad09f6181c2398e55196e399c6f381931be20bbc0cc882b103601047348e591212004c323851107c102662c3822f0141011e3fe80d8807700ec52a827a8077294c00d8a4b008e00ec38a8c6b015202d452a809f1bce33343018a43149a220470981eb1d0611cc72a8be319ee026438e8d7f08f232dc07380c5024a1ac41138cbf11c21a3c6c486a50d2a291463f81d70bce365419e827501be0e543d28ddd01c102a605a8a55148a027c526801b0076128c44d8a4314961c3c2c981f90e2a240c05c81f908ae0a7c0b7815b0c1e037438e870d00961ef427480a901ed) (q (ReplayFast.packedGroup 6 0x27f46e98de71bb637c405c882b05ee005c38a808518d6179c0094017948e05bc14f81f5156207dc37e84fd054616d418e89190c86033c0c780cb002e06bc32f80a3012a271c1e54043803e291c02b829f0202295200fca4d003e13ec6668cf7196e00ec5fc8a43148a211c6bf8a4717c611e463f81ed197e33544c18d89017e11a44d28403011a03140928a2d0d4a177c073844d0d1e1a54709820b18d602a405c81eb10560bdc021401f803e35fc67b84fb199a32dc5238be308f231fc0f68cbf19aa260c6c480c5024a28b43528bf91486291442380bf08d226942ef8a4d0806039c226868f0d2a384c01d8003041631ac054866d1bba02e441582f714ae07ec4b683a913fa374c27d8cb71afe33343368c7f0131007e5258a43149a000c0fd803b0052007c5238a4503ea2ac40fb8a5712da139452a816f0b2a2834429819701d6061c06c80b30a3d00a6522895d14ae175c334896d137e202c0bd83a90c120bec3ba864b099e273c4ba401f948e000c0fa81f70f56295200dca57014218d200cc0c700d5000e5268a430006292c00c801b14a5006600c8a528037295c4408535149e2954522871d03ad0066525871d0006295c525801f1486006402880031496006452b8a1b0d7600a40bd4019948e290c0018a4b0036007c03e8a4f14ae384c03f886903d61d2c4bb89791b2a29342f68d7f17c611e463f81ed0c4a002c02f86b10d7233342948a5508e6399c72a8e830e2a1c9c0bd8c6b07ea11443c085e7148a029c0bf8a110976158c66a8de70b3610342cc891b003101fe6ca8a4d149e17b46bf8be308f2291c63f81ed0c4a002c02f86b10d72333400f80030036292c2948a570e9629542398e671caa3a0c1d48715140231ac6e981eb0bce12d40bf8a11022e33540f78ddb12360cf203eca4b0e3a000c525801f148601f403f81d714a901fe00f80031496295c5218a4508a201fc097826e80ff379c52a8d7f17c611e45238c7f03da1894005805f0d62007c05f8bf91486291442382b50d1e000c52b8a4b00361d2c1d48a011ba612d43d786690e7206440b181eb0a52395409984730f2601fc38a8c6a80ff384c6668e831afe06dc6c489d90f4a20ac03f8df11bb6043c67b82f280fb295c0288a57143600a435d817a80a321a44bb874302f500c652b84510e4a1c9c155401f8006295c525801b149a290c01d896d003e1de45298a57110214d45278a4503ae295200fca4b0e3a00ec525801f00061c9439385c714a5007e526807d149e17b46ca8d7f17c611e465b80e7018a291c63f81ed0fb61ac435c8cbf0036000c52b803b12da292c38a81eb18d6179c0568563081a1df43918725083a146c52a8e130e4e333427d816f14061eec01881b9053e0b440288a530ba609742eb83f5003e073422086350b361d5c3ce40319afe36542b1801b0006292c38a8c6b196e2f8c5218a4517f2211c2ed83950062294a035c06b012500c619e8ddd149e00ac5268e6714ae3a0c0188dd3018e02c203eca530006295c525807d007625b435d85e502f501f65298d7f17c611e465b80e7018a291c63f81ed0fb61ac465f88e10d1e00ec0018a57003625b403e83a913fa374c25a8ccd19aa13ec7098a4d19ee082c4c18c6b1b1227640f585e7015209d42018ddb017220ac17b8085018e02240eb8a54810b3a0c035808a80fb290c0018a4b0076006c52b8d7f17c611e465b80e7018a291c63f81ed0fb61ac465f88e10d1e333466a84fb1c2629343938e830882175c38a8d9714aa31ac2b18cf703d6075c2f3882904ea29145fc80891b1202ec2ef8403108e377405480b910560bdc6f380991be202ac6e9401b928a291c5258a530006006c5218a57149a22045278a55031e01f4522875a80fb295c29a8a52803727b4525807d0006294c00d8a4314ae19bc43486bb02f5006e525807d010a006c06f8003148e0a7c521818f14a6295c52a84550a1e05bc2e8886906da166c506846a80fb2954523818f010a006c5258a5301be000c52b874b14861ebc22a850f00fa199c39389b30e4a032412783f50ba2214c184407d8006292c5238085086e115406f801b00fa03340e18a57148e143c22a818f09e6294c3a5829f0ba204bc13783a307a6021c53840df81be1c7452540df948a291c0018a57010a006c5218a4b14a61144526866901be1d2c3d78667002a293c0bd89ad0fea0eda06fc0df0006292c52980c994ae286c4d980c881bf251406f81d714a9037e525871d14aa291c28980850036292c5298a43148a19a418b800314ae1d2c22a877b0b2a29944d987270e4a0fd4429886e81bb27dc4e4850a8187031c06140db8bca1aec0bd4085810a1c745254085810a294c0018a571496283449f4085810a29545258a53000614a452385950121021652a8973148e31ac63f8cf7031e143c0b78085053e033c27e88b101ad02166bf81eb17c6089c2f3836b1b1211e43128a110bde28b4352800b0d621a3c34a8de7149e0cf40158193199a292c5298e130006290c5228bf9108e0bcc1ca8ddd017220ac17b85290087379c11385e706d60cf466682f3072a37746f88a4d149e17b46ca8a531afe32dc28284fb0926010c72d81ad010902460ad893b01220ba204cce671bce026452940d7829e073412e831d1351032652b86fb0e4a1212061c0b9015220ac17b806b00e9) (ReplayFast.packedGroup 6 0x26a013ca570052175c220401b8e2a292a00bcde71be1002e005871d1495002e01880b500060c2c01d8a4b14a6295452b801b02de0a7c27e81cd1232002c38a8a4a8017178c067814f0e7e0c7415d896d0016028c00b8027127d005e06b881d03f6166c27a89eb002d009e5068a56804b295c44d88ad1ba6006670980188037294c0198a4f148a25745218a4b0cd2211c63f80bf17f200c465b80b517c611e40f68cbf018a1f6c52a850f1b2a000c18580e70076295c0f5818f015a0b9c11c820b18d6178c0818005053633dc42c8d8b068a0b5c05484fb02de011c666806d1bba02e4024875f116a192c268801b0b360094127847f00dd009618886d5004a295c06e80e9004d00966c0805d0762009470980568093290c522884700622fe45f1820b020600cc05a8c6b18fe000c5298a4b149e29542f180470092017c52b8003006200cc05a820b0bc629145298a4b14aa0124012818f09f2143c185841f149e207c45689ad02f61fd4363891106460cfc19c8059041e14842a881ab034a08da02fce1317c600c405a81eb17f2290c522884719ee21646c58479196e03140f687db197e02fc0568d950536000c1a282d709f633340368ddd0172039c1738239000a02a46c08a5500ae07ec048405794ae00c401d896d10560bdc5f18cb7148629144238bf919ee294c52784fb00da365473383a901d227f44f889f71ba6031c51c808f141a006c50c87e505490126018803314a6292c01d8a4f14ae175c0bd4047831e2914334850f150e016412180908087376c6ee8dd3012e28d2019ca4b0e3a00ca01ec1bf035d00ce52a80311496290c523850d029200cc52380030e2a178a019c551127602440d781fb03ee02cc03780468063295400180bd149614a4529402781120fb2011c30d1475004e27f85428017291c06785e3035d00165278d950065000e00181f914961c7452b8e6714aa292c0018a531486004c3d781fb148e05bc03780230e4e1c5447b800514ae226c5008745146e1fa401e8110800b374c02f800504e21c941fa4005949a010c52785ed1b2a292c0018cf71afe2f8c23c8a4718fe07b4312800b089a1ae45218005004607ac52a8a5700261c5463585e7142217bc5168563081a294c2948e831102384c73381d10062045c5228bfb00ae376c19e82a90432049c09689e08047292c0018027148e004c52a8a530a52138452181fb0f5e01bc2738a47041a084c21a85b50046148c0da4027800607e4525871d14ae292c52a8a531486004c3d78043149e000c0fd8a4d148e05bc03780271ba618dc10b889b14021d142518361146e1fa4435803d0f65009e733802700622fec5228be308f2291c63f81ed0c4a002c5218a4b149a07ac0098a5714a614a447b8e550086293c74188811c2617b46ca8d7f19ee1c542268c6b0d72179c25a8a110bde28b408b80a900c608746ed833d010a0aa2018c01314a6292c47b8a4300621c5402f402794961c7452a8a470a1e05bc5218a4b00261ebc00181fb00de0a044eb8027063e16d201ec0a71039001600181f9000900b6127829f128e066a002ca4b005a1c74002402d9496295c0218a4f149a202c5298a4300261ebc00181fb127a18dc10b889b0946280432a8a3706c221a409f861f007900160168dd3149629542398e6700fe291c0f5802d1d06374c5f1847918fe07b4312800b1486294c5258043149e293452b88811c26004c52a80031afe181411e80310e2a06245228bfb18d6001407c80490bde1ac413582ad096a045c02b8ddb12360cf203fc71500bf29340218a4f0bda36546bf8be308f2291c63f81ed0c4a002c02f86b10d7212d466681eb1d06290c5298a4b14ae220470980130a52395463585e7142205fc66a811703de376c48d833c805b2954523850f0026294c525852908aa290c00181fb0f5e01bc0b78043149e293440584f3031e2944140802d00b201fc1a487cd133e15fc4be4089949e202c43989cd0f9900ae5238c7f0055021e6f3801c810b02046f387a480ff073c2fe40438086000c0fc407d948e2954487888c8087010c5298a571136004c5268a4b042e290c3d78637000607ec48b8a5510d210b4522861703ad010e021871d1495010e02181d714a9010e52381eb1486000c0fd8a4b00261ebc0378be308f231fc0f68625001635fc67b844d149a010c52987271d06374c5228bf9017e211c453810d00a20dac15a8ccd18d6384c6c489d90d1e0bcc25a810f1bb6291c5298a550202015402b86770e51015e2948e5500ad01be14f89470e71015e52a8e6708e607ba021ca431496010c2d8824900ae053452340579486004c2d889850669014607a81228087292c38e8a530086004c00181fb1486014452a85ab0b5e295c5238a4b031e13cc2ca87af08aa1d6c0b78a450062147c2288587136605ec273865f14e222cc28681e510a615c441d819700de0d6c1a5813d13c6114a028ca47062e275c52a404394a6004c2948a4a8027004c529402b83d6258a009c9ed14aa004c5258a4d1486000c0fc801f94ae220429a8a4f03ae2912009c00303f2295c009803b149624fc45985e502f5004e4a28cf717c611e465b80c5024a28b427d8ccd148e31fc0f68cbf19aa260c6bf8d890d4a010c527833d0056295c01d801f01ce113434786951c26292c00181fb12da0ea40548a550b16))) (q (ReplayFast.packedGroup 6 0xec1808a47052215e428c819114a6193c009816f00ca00942aa883f015e016c17f82a706b615dc278402594aa05bc28c83a110c615e429e854f096e20fc4f44017800e291452187910076008c525801714a5008e52a827a8043054c523401f8296291a00ec8951495006e0118a4c80331c94525400f9486001c5228791001e293c5298a4b148600ec0038013948a19a454385f902a21f1c3aa864f12ba25b4299872508fe027c26885970ee9003e00283a114aa111a003c00514aa164c003845703f22a12005c9f1142627ba003ca4b0e3a001400d854f0a7a2954523829f02de004c52380070032290c002801b14a6002c007401393a6291c00380050036000c2a4852d14aa004c03c40079486001400c8a550036153c5298a4b006e05bc14f80030a7a007400389ff1496127c459817a800f1c3c4e984b304c2001a007c0030a9a292c2d68715001d006605a80e514aa05bc14f803b003600142a7853d0a92153429680031486294c20f81cd14961a440fe85c5109a1cfc00086430e4a1c9c391817b10d60fd400c869f0a9a14b43aa801701aa04d200ec7151495006e00d871d1495006e5238a550006171433940178b6625b44fe88c68017292c3a987270ffd001e1338a5502de17141a081fd00821c5c0d4884d05761544386803f0096001c2d6838f00e604ac40685090e3a1ef2003c1f90b261594110821b09fe06d2002ca4b0e3a29540038005149e075a002cbe308f200c465b80c5148e31fc0f687db197e00ec52b8a4b00161c5463585e703d602b407382e7002e08e46ca877d000e25b47418a531cce295400181910e4a1c9c2e383f5199a13ec0b7829f0056379c3dd8005053600640128007006200ec52b8a4b00161c54523819114aa1c9452987270b8e05bc14f801917c611e465b80c518fe07b43ed8cbf18d6179c0f580ad002e039c17382390efa333401584fb0f7600146f381cd07ea365400185c512da3a0c7338a430cea007c4a881850bea207c4908d811ba61dd449289d9015233dc13a83451bb602e46f8801d05ee006c36f8021024e020426d80a4804300843d4802714ae18d407483ec804f20745fd80a30066136c0af80750d6e0712012ce1319ee09d46c5834505ae00944fe81d30ca900960548dd31bb602e46f8893b0ada01aa010c16f14ae07ec22080010fea1cfc08a8061004201d43c981c48037107c4dc872d0aa218cc2c582cd00a624ec18e807b01a100660178a46802f001c52a81d6800f002c003801b14862914423803117f22f8c01d8a571496293c38a810308f232dc0628a4718fe07b43ed80e7197e02fc0f580ad05ce08e40028a53002e333463585b91b16365414d8003068a0b5c05484fb12da3a0c73387250e4e0fd467b806d1bba02e40148dd3004a1e843e187cf075227c44fb87e5008e0062012ca4314ae294c52580310076002c5228007149e00a46e980031b2a211c5fc8be30e2a040c00b8ccd148e07ac6358c7f0b720d1465b84fb19ee01b46ee8d8b08f203140f687db197e02fc056829b05ae039c1738239000a3a0c73380250016001c00d8a531486292c5228669149e25740ba86b7006200ec1dd884717f22f8c38a8103002e333452381eb18d631fc2dc8d8b1b2a11e465b80c503da1f6c65f80bf015a0a6c001834505ae13ec67b806d1bba02e407382e7047200140548e831cce295400f81851b02374c370808705ee01d40e28de70dbd009670980c28037292c38a8a470006064427f8736802f295c4b685e50d7605ea003ca43148a211c63f80bf17f200c465b8a4717c611e40f68cbf018a1f6c52b803b001625b474180e71496294c7338a5500060df428c801b18d6040c0f580ad05ce1acc67b80db07ca33346c584fb02de1a9434a800714420b5c05480490502013c00b8a4714aa146400d8a4314ae00c401d800b12da294c5258a4501b605bc024828106a20154027884717f22f8c08181eb18d632dc63f8cf707ca362c23c80c503da1f6c65f80bf015a1a94001837d09f633340038a2105ae039c17386b30d2a0c0420f87250e4e010c1fa80270f420cfc2b086350582020a00bcd970d36377405c8025008e384c415806b05ee031c6e980170155011e52381eb148629144238bf918fe00c401d8cb71496294c7338a5514ae2f8c00f80471b0204c40a2875d0dc61a246e9803280932f8c23c8031196e03145238c7f03da1f6c65f80bf003607ac0568a43148a211c5fc810318d633dc1f28d8b0d4a039c17386b30d2a000c1be8a570076002c4b68a531496036c27d8ccd000e288416b824f008702a401884fb148e07ac52a851900060df45218a45108e2fe463f8a571d0632dc5258a531cce2f8c0c887250e4e0e641fa8049148e295428c81910732292c3938725015200c427d8a43148a19a44238bf91d0600ec65b8a531cce295c5f1895d02ea1dfc35b884500ae00c427d8a43148a211c5fc8a4703d632dc63f8be307ca292c5298e6714aa295c00f8185008636046e980b90cda1b8415c82f700ea07146f386de80af384c0138d810cda377406180291ba501266cb869b1bba02e40238e13105601ac17b80c71ba602ac6f38df0808f291c0f58a43148a211c5fc8c7f006200ec65b8a4b14a6399c52a8a5717c6007c6c086e30066374c060870080670f9404382f7013a379c0ae402983a6) (q (ReplayFast.packedGroup 5 0x291c0b780050b26000c228874b14ca0064333888f02f600541fa81910026155c2aa85370016293c4ae81d30b2e1fd43638685083e01ec3e240139496005c5218007148a19a400c845102f6003c5328005000629542c98a4702de274c12d8285044a088c2b380130b2e0e8437c841f059d003652a8593148e05bc4e9825b149e146418081331502058c00f82ff05ba24cc05b82a703ca07a4083854908de154c21e88f50019004e1a08a55148e05bc5278519060204042e4804f06b610e421e80130aa1005e5238005002e000c0fc85790d22295439182cd09fe056c38184ec802f1c54525401382fa12f2006ca55148e05bc2c9807d00ce1e1a004ca53001200345218007148a001452a8003002e00345218007148a19ac52a800f148e05bc00285930006292c07a87af00260e8400e81fb0a8e14ac41a802d00160d1c0c880150e4e293c413817b122216f420f851b0eb21e7450482ce803b00141d0800914d6295200bc4571496005c00e872709fe014409b4017800a29541d08a6a802700141d0800914aa00142c9848c80171ebc5238201040600b403e400994a600140058549001a003c0038a450006290c29a8013115a2554335896d0012153c2a4866b148e295428c8a4b14ca06440694009949e207c3ba8921149624d449280088027004c0038a45148600142a68549000600740224013949e21f420284ff0b4d002e529800d1486001c5228a55000a164c0018535001622b40038a4512aa0034521866b12da004c0078005148e19dc52a8519000e2914521866b0006107c525801d14ca0e840c8810100aa0082009ca4f103e1dd44908935124a0024525400b88ae002c52a800508ae001c5228a43000600741d080448017293c43e83a10e0e13fc09b40098e960024005400d801a09ec52a400d94a600ec4b6800503f2290c0038a450cd6000c4aa88ad0a6a004c2a4852d0a9a292c2fa8017000a14b42a488ad000e29144aa800f148619ac52a8a470cee24cc4ac82e10812003200bca4f10fa207c3ba800907d6101441f8921124a002c3af80170a3605ec3d087f50d8e00e4255865a802f291c0c88a47000a0d8c1708a43000e291452788ad14aa05bc29a859300ba1c344aa866b103e000c3ce8521049e016401c885d02f6134c363833e802700140348a54801b07e452385930d22004c00b89df1182003431d400b92da002c0748a6280131f3c0044017948e1c3428c85210732016401e4013948e0644523851903f2007c1cc824f0ec201da007c003001e001452a84af01ca291a007c017000a0e840118007148a29540018a4314961e4400780e50f8e19a43aa8715009a) (ReplayFast.packedGroup 3 0x161c0008941000604ec5234003800200445254001800a000452a8003095e02d2000c94514a6004c01d80090016295413d8a43000a292c3d78007148a19a452a8457001e291c0b78593000611442a780190e9629940bd866704b6274c0008723002a0034038803512ba165c1f1400b8012004c01d800514aa115c5238593000e29140018a430742107c542848d1496292400584510cd2105452787270e4a05ec5328191089209bc1fa859700021fd434388010e5220bc00d40138026294a005c0050016290a009ca5504f6292c52180170f5e001c522866914aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000000000000080000000000000000200860000004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000000000000080000000000000000200860000004a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000000000000080000000000000000200860000004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 85, 86, 91, 101, 171, 230, 235, 250] 0x4000840000000000000080000000000000000200860000004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
