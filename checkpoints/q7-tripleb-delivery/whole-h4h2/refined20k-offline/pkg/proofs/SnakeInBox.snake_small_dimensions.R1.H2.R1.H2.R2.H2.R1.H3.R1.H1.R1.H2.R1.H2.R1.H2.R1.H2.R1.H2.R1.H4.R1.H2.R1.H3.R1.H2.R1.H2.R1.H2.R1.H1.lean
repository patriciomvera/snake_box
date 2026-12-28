import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d63346588b)) (.fork (leaf 0xc21642b849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x72064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc157b2f4)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1111d3)) (.fork (leaf 0xd219c31827) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023c440871)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdedb624c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x131832))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021f43d85d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x122894)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63cc758e3)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1101f7)) (.fork (leaf 0x16a2744a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe95cb252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf617c2d853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e434859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc8589310)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21a433849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac568ab)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe3dc037e)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234467851)) (.fork (leaf 0x1021842f821) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba15426845)) (.fork (leaf 0x1662ac51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19224444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xd7da8248)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb8569236)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc70881)) (.fork (leaf 0x114197) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf0dda256)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 18 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc4d82302)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1aa34c62855)) (.fork (leaf 0xde19c23827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba3544e895)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844e891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd45a1246)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4561234)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3446784f)) (.fork (leaf 0xba16c2a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x121812)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61bc3686b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16625449883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233448851)) (.fork (leaf 0xe619c31843) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb035e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x10d1df)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x87)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf4de2258)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba344668cb)) (.fork (leaf 0x1b21642b849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f23c)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b2354698c5)) (.fork (leaf 0xd219c23827) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdfdb836e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2b84f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd259d338)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235464859)) (.fork (leaf 0xe21b42682d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb255d2b8)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeb5cf252)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6588f)) (.fork (leaf 0xc21742d855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xda1341680d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xca58d240)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c69897)) (.fork (leaf 0xf21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16228448889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1288a0)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233464851)) (.fork (leaf 0x10218428821) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3946686d)) (.fork (leaf 0x11e23445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba56d236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x20238460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12c828)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21642a819) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc6d8623e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x14227c4e89b)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe2dbe24e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a233c66851)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf61cc1d833)) (.fork (leaf 0x15629451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18624c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd5da4346)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb6565234)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae27c4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e891) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xf61ac2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xce595242)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x10a163) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1b23542c855)) (.fork (leaf 0x10f1a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbf57723a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x5b036)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12d8aa)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c6588b)) (.fork (leaf 0x1b21842c857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x79072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1151d3)) (.fork (leaf 0xde1a433847) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023c4768b1)) (.fork (leaf 0x19a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xc217c2d857) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd159b244)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b43582d) (leaf 0x138840))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb155b2b4)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea5cd252)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 40 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf616c2984b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x120890)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d21c434867) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac5d8ab)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16224446889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe45c1380)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c48851)) (.fork (leaf 0x1021842c851) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xde19c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6789f)) (.fork (leaf 0x10a16f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb956b236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e470881)) (.fork (leaf 0x1b22644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf1ddc256)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19a3144684d)) (.fork (leaf 0xf21642a849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xee19c2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f88e)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be35c4f897)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12789e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1be17c2d84f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844e821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd55a3246)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5563234)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c6584f)) (.fork (leaf 0xba16c2681d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcd593242)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d61b43584b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac668cb)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625c49883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1c61cc33863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xbe16c2b853)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b1360)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x116a2b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf5de4258)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1b21e42c857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc3d802fe)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba35469855)) (.fork (leaf 0xde19c31847) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e638c698b3)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe17c2d857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844e899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043c861) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x123816)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb355f2bc)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de37c688cf)) (.fork (leaf 0xc21742d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21a433849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba354668c5)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c234466851)) (.fork (leaf 0xd619c31843) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19623445883) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdb5af24a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021c436869) (leaf 0x126645274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x85)) (.fork (leaf 0x13e2744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf3de0258)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf617c2e85b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1322240c809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e43a869) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758730c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da394568a5)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x148689510))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x10aa13) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x15629c51883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13224444809) (leaf 0x141852))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x124818)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xde19c2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11b806)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023fc778df)) (.fork (leaf 0x16e27c4b817) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12b8a6)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de37c678c7)) (.fork (leaf 0xc21742a81d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1111e9)) (.fork (leaf 0x1021f43d875) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xcf597242)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec35863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728e3)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1a62cc49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x129822)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0xee1a433863) (leaf 0x134838))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x20238440861)) (.fork (leaf 0x1161a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1121ef)) (.fork (leaf 0x13a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12681c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc05792f0)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x6704e)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf7de825a)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c658c3)) (.fork (leaf 0xc21642b819) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x73066)) (.fork (leaf 0x17a2844e81d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d639471863)) (.fork (leaf 0xea1cc2a835) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e80c)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1141d3)) (.fork (leaf 0xee1bc34867) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2744888d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdf5b724c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021f43a86d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd0d9a244)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43582d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb0d5a2b2)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x112a23)) (.fork (leaf 0x1aa2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe9dcc252)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf617c2d84b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e434839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213425845) (leaf 0x120810)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c69897)) (.fork (leaf 0xe21a433829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac578ab)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14224446889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe45c124e)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e234467851)) (.fork (leaf 0x1021842e859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe15c27847)) (.fork (leaf 0x1c62cc51883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15226444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8d6a236)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644b889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf15db256)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1b21842c855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11f80e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee19c23827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17e2dc4f897)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12781e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xbe16c2781f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23746689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x139842))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb4d62234)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x110a1f)) (.fork (leaf 0x16e27c4c897) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xeddd4254)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1742d84d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xba1540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba14426845) (leaf 0x121892)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61b435863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1a233c668cb)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a625449883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619c31823) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac678af)) (.fork (leaf 0x19623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b124a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1121df)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf55e3258)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346588d)) (.fork (leaf 0xf21642b819) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744681d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f2fc)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235469855)) (.fork (leaf 0xee1bc33863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1131a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe05b924c)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xbe16c2b84f) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3783f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb2d5e2ba)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12a824)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de344678c7)) (.fork (leaf 0xc21742d84d) (leaf 0x130830))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xcad8e240)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c69857)) (.fork (leaf 0x1d21e434867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63cc5d8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x1458da))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234466891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15623445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c437831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5)) (.fork (leaf 0x13e2744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12c8a8)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1b21e42c855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc758723e)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4780f) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe2dbe37a)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1be17c2b81f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722d41c835)) (.fork (leaf 0x16629451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18628c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd65a5348)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb6d66234)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12b826)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1101e9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xced96242)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe7dc838e)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1a433863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1b235c2c857)) (.fork (leaf 0x1111a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1101ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdd5b324a)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61ec39863) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbfd782ee)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x6604c)) (.fork (leaf 0x17a2744d81d) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf75e725a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21642b849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744a81d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc2d7e23c)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xde1a433827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdfdb824c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xc217c2d84f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1822844f891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd1d9c244)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0xda1ac2682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb1d5c2b6)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2744c895) (leaf 0x14785e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xeadce252)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be344678cb)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc9d8c240)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a224446889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb615429813) (leaf 0x128820)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021842c821) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021c43786d) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb9d6c236)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c470881)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3746684d)) (.fork (leaf 0x1b21642a849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x14620c11803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc658523e)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee35c5b897)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1a233c66891)) (.fork (leaf 0xbe15c2781f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844e821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd5da4246)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5d64234)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4b893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee5d53a8)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ba1742d84d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e899) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xcdd94242)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b43582b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de3ac678cb)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625c49883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe75c738c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x10e1a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c5786f)) (.fork (leaf 0x19626c45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb224a)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11d88a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5702e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12d82a)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1b21642b819) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xee1cc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4581300)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa34c62895)) (.fork (leaf 0xde19c31827) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17a2d44e895)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba24c)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xbe16c2b81f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744c821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x20220430841) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xe21bc3384f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xecdd2254)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3446788f)) (.fork (leaf 0xba16c2a84d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3985b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xcbd9031e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21a433829) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da394668c5)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13625449883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e234466851)) (.fork (leaf 0xd619c31823) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13623c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x1021c428831) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf45e1258)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61742d84b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x15222414809)) (.fork (leaf 0x1be27c4d897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc7d8830e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17e2dc578a7)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467891)) (.fork (leaf 0x1021842f851) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20230440841)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x124898)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb7d68236)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x149862))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf05d9256)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de33c6388f)) (.fork (leaf 0xba1542681d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4e821) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021f43d86d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x122814)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728e3)) (leaf 0x1121ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1298a2)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xd219c31847) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x114a27)) (.fork (leaf 0x15a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12689c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x13c848))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc0d7a2f2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x6a054)) (.fork (leaf 0x17a2844e88d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf85e925a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 20 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x269449044d1858a0bea264c9fd06d629941b3436b86d627f2262c2ad05050c06183830105f1022e04585d113fd130e4fb813d09aa06f2260c9f913761d2225fc31f0e2619ac33244b9940a1c4c4d58990896f07cc14144a794b20a0a250c3fd07f20bf20e0c1c113ed126e45c88bb0615124630c89f2891b03cc07a82fc890b296c396448393f20934526824889030e9c1d282f888ff0dc41bb82fc88fb39f4746438d871a337a23cc38d19b911de1c68cda88d30e3466c4467871a335a197c32f17e911961978bf288c70cbc5f84461865e2fba22fc32f17d905060a08be688bb05045f2445b82822f8a222c14117c110f60a08bde86a70d4c5e4442586a62f1a210c3531789107e1a98bc287cf0d4c5e043e580162ee21b0c36116cd0f6e1b08b6487b30d845b143cd86c22d821a0c341168d0d661ac8b36878f0d6459a435b86b62ca219ec35b164d0cc658c8331067a2c2a1e2c331160d0f0e4f6867487831f7c50043b393561734396439993ea028422b80e4872f0ebc17c439593fa134c1c9c2e706c50e4632386491421023e04782f8871f03a44fa438d99a6000466a41bd837a27da1c5c9f513fa01141b5805b01d10d76484890b05f50d5659f8b41011b173c04689fe814b177405289f886a72ef418f8bbe82832f6c5ee813f827e1a1c4fc8141140504fe4fb813f14050cfe5e58a4717990cee5fb816917f10cbe5f4832317d50cb65d48ba716fa29045bf400b96d6002c1af836117460cb45ab8b6716ee002c1b0834117460cb45d28b8b171a2df45bf8b7316ca0e2c5aa432d972a2e4c5a68a3d169d002e1c6838f06c22da41af8b5b06ba2d2c1ac8b3d06aa0cbc19d833f06a60cb40058e8b1d122b32005c00b15b50cb61968ae886a70d4c579433f867e2c0219dc33b16210cbe1978b2086ab0d54597438f96d62dea1c6c36106be0d045c78b9116fa2dfc5b58b7716ce2d641c5cb47167e28d45a0433186622bd41868af686630cc457c436196ba0c845af435f86820d745a4434186be0d841a0833d06622c6c58e8b1516122c2c5828af904022bda1b0c35b16550d7e1ac8b3886bb0d741ad835516590d761ac8b3a86b72c8c0018b2486b32cc41888b3286ab0cbc1a08b1e865f0cec1978b0e86770cfc19d8afe867f0d4c19f8af086a70d4c1aa8e891d0e2b2a1aac00b15b10d4e1968ae686830cbc19e8b0c865f0cec1978afc86770cfc19d8aee867f0cfc1a08e871d0a2b221a0c00b15ad0cfe1968ae4867b0cbc1988afa865f0cec1978aec86770cec19e8e851d062b1a19ec00b15a90cee1968ae286630cbc575833106763a0473f8ac28677002c5684331865a2b7a197c32f06623a0c7408ac48663002c569432f95c20cb64f78adc801727ac567400980122a1c005432b80122a14005432980122a0c005432780122a040054325801229f400540078012297c0054005800a28840034323800a287c0034321800a28740034003800a286c003400180022864001431f8002285c001431180022854001430d8002284c001430b93e227b450642fd93de27ac50542fb93da27c450442f993d627bc50342f7801627a400442f58016279c00442f38016279400442f18016278400442ef93ba002a176c9d900150bae4e3800a85a7271400542cd9302002a165c8f900150b263fa8006858f1fcc00342c58f92000a161c699000d0b0634b8006857f1a5400342bb8d26001a15cc691000d0ade3468006856b198c00142a38cc2000a14fc65d00050a5e32d800285231964001428d8bca001a11fc5e3000d08f62de8002847316ec001422b8b72000a113c5b7000508962d98002844716c400142218b5e000a10fc5ab000d08762d480068437169c00342198b46001a10bc5a1000d08562bc8002842715dc00142118aea000a107c573000508362b88002841715bc00142078ada000a102c56b000508062b48002836f001c2b38004836b001c2b28004835f001c2b18004835b001c2b080048357001c2af80048353001c2ae8004834f000c2ad8000834b000c2ac80008327000c2ab800082ff000c2aa800082cb000c2a9800082ab000c2a8800082a700242a6800a82a31514004414f8a7a00220a6c5250011052e29180088293148400441478a3e00220a2c4670011050e2328008826f118c004411f88c2002208ec2fd0009046e17d800482330be4002411785ee001208ac2f50009044e179800482230bb400240f185d60012073c2cd00010366165800081af0b0c00040d585820002065c2bf0001031615c80088173055400240b782a6001205ac151000902ce0a780048163053400240af82960012056c149000902ae0a380048153051400240a782860012048c11f0001023e08e80008107046c00040798232000203bc117000101d605c800480e302dc002406f816a0012036c0b3000901ae058800480d302bc0024067815a0012032c0ab0009018e054800480c3029c002405f80e2000202ec06d0009016e035800480b301a4002405780ce0012028c0610009012602f8004807b0174002402780b60012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc9423543d587aa27fa36ac31100e5033e06789f2818f031c4f940c9819227ca066c0cd13e50d161a289fa8da30c3401441c3838627da1a1c34313f513c624b8a02893f127c501449d893a280a0abc32302ad0c9e19384f0837f06fc4fb4665863e1992123c24713f1092612489f8848b09144fc42bd800e0af2125c24b13f10d961b289fc869b0d344fd434b869627ea1a3c34713f51b2e4928a008d93249c50046c3903227ea34cc92914011a5e40d89fa86570cac4eb4695903e27ea1b6c36d13f90d8e1b189fc8d27264c5024691932e2812347c98f14091a3648f8a008d1726645024633932a2812317c9911409039607289f48c5b18bc4fa45bf862216fa314c63313e9108631489f487b318b44fa435b88420f645d88bb317522e9c196868b07b22ec41968ba717522ecc31f8b9517322e0c5b5835a8d1727cc07d8b9317322e0c5b5835a87b30f64345868d07b22dac1ad8b8516da0f342e88355078e0cf42ff83c51606289c582468d87b22dfc5c18b6b06b51a2e5be8b8316d60d6a2a6cd970a9a366218ac315063a0be2344ca030a2a280c09e835e8d0f30ac37c8c2c89b7136c50040eb81d627d2341c94f156a251a2ffc5ff162d0f6e1ed8e528cff0f6c72843d987b22e7a1aac355168517462e88b508ceb27ec01b805d068d19ae18189fc8ccf27e405082b30485195e0fd86568cc725544ac84f88cc338bc71884df1405197e26c84cf141d19764ff8435087627ec32dc7db113d19666a383791a91195e18883a70b95195663e875d18fd19366cb88bd1b31044e4fd834502260d1a324c4810862109a323c6ff03de0c2c318c00505f918ae65c82ab196d189e6458c8d18fa31fc6388a5d18d1187e4638a108c3b1d244fc4349869227ea30cc34d144a0d2230bc9f90a2a026412141c5838a27da30ac9fd0606114c2c8460f93f20284300c5150485163e4fc85db09810ac635286ab05f50aae15582b113f21eec4fa445588a611544fa85db0c5108664fd8219043e206220bc417117a27fa2bdc59b06d30da44fe44998d721aec17d43e58932280a1afc4dd0b1d0d4e186857a86831ad435782fa8123024406c82f8867f256c4818598865f0fec1fb8a0e8283351c1c48d4880170cfc300832f02820d645ec835300162dac1a08b7307ca0cb45c3400b87ca0cb41af8b8b1742002c5dd46018676300a19fcc151826180419f8c048c030d645ea845d08ca109619d8c0086b3109430083d917420d641af8b8c8c032edc1ec8b9d17262e545da8ba914862e9a1ecc35917122dac1adc33116dd0d66198834116e90cc61ec86010c1e0d641ad85ff0661183e1aa8b448c0317445a945ff93fa18042ff89f5162a166c589460193ee2c5402a8b128bff2c4c0298b148bf333140038cc68bcf33fc0028d008bcb27f4686831b1a1d178e6e384591b9117862f08a011c4e25a471245e193f638942668e2687b7280472785051c990d86736832b1cdd002673a80091ced0d7e1a08b7906c217441af8b5686830f6c2f08355068117862e88b5486ab2cfc1aa89f301122d022efccf314060ba46784243848627e22eec13303960712139cc7d04e631fa2e8cb4d01462d3a2e7cba71752194c327830a8b9701fc03945bd93fe0e7416883d68b7728144d3870b132d16e6163830a8aff17b42bf857a8b6f21e42e185be8b6b04fc0518743048516ce2f585ed05f516c670584a51c1916be50089251562249a2d6c89513fd16ae0f88a0e856f27dc2a882b70dd916a64fc824b0486026417e825f04b6283a2d3c9f90a2a15742d2c9f90ab6168e04c82fc8abb27e409a855c8b43365c6cc852b119627fa2cfca05131e2ae44cb439787560e5a126c24d13f1167603a806d046116664a48aa312a1165e2828a008b2b1ec4314459193fa11fc17e80450991163e17384948b1723fc48082fa8b0727f422b804b06c514164d48505140915f64fa862d047e15e631c830a8aef07d40fb82f88aeb185c4f94573946e08d22b8c1290396067a2b7c253025208da2b6c50704ae08ca2b5c13b048515a60fb80728acf27f41b684588acb21a4438830a85ff26942b0414b800a05340a582fe847f27d4316823f0c51158e23f83468ac3225c4ff455f924228022aec2530495156e12182490156156612a82fc8aaf021c063455591922334185455392b61ffc4a445518dd227da029c05313f9153e32a86571421153646188c10615152e3ff89091291152652481c28a8f1ffc40d436786ce27f22a2cc31188d150e63e825918fd03b607689f48a83227c4ff453f84460a5c17d44f9936a13e229ec9f7038e292c0e045318cda1992294c8670a5114be71c83271c7514ae6cb83ff1b3114a631e88fa81df03bc4fa40e993ea28e407440a593262aac4cc40a3814602944fa45279ad635fa292cdd3064a375228fce590a3d148e4fa82ad01d114863a889f886530ca4731451f8652398222cc45913f914763178a8b0c61142e3ee8a008a031aa44e7894e89ff17ac2df44fd929a2b044a543299cba0ca472f44fb8e461c8417d44eb90fa13aa274c9f50f6217bc31442eb93f213a43a482eb09f326e450844ef8e3e1c7417d44e789ce27ca276c23905f513ae43d82fa838f071c4fb44e993f21d44554874a89cf184454c860e89cb26cc4db8a1089c7235c47089ff09c30e6c21344db8fb6) (ReplayFast.packedGroup 6 0x209e670850b19c5209628c8a028d2736ec2218dbc821b18cc56086928117022c2e680c6820f2ea45d38107021a0bf2411c66505f520864fa82ad01c9207e6c78da2903b338416b8ce28f8f01343e3481b8562252240ccdf31c06384220bc41705f9205e3ac830a900b1d642f44803855e283a3fecc5b18e11fee3ac86f6857f157c15f86988ff318a454a83d8843727ec4ad87db0d2e086c36f47f78b0a18e42ba45d593ea18dc2ea862c8feb27fc3ed89b10ac11fce4fd858712ce1a5a3f8c9f30b9a1e7430847ef8f2a1f92333c9f90a2a04f433343c193ea0a9c07242d787820b5c4ff47ed848e292412447eb8a1e145c34747e98146027421047e78f221f9634e878c8fc716041a946b193f2094c09887ca8d5b1ac435682fa8d4f1a9c35182fa88eb2434502847514051cd61d787348fc327e412a8099048d19c650086990d921f5c338830a8fbf1f4c37a47dd8d521e320edc1d503b612823e7c9a70c5d023604689f28f9b28dc1ea47cb93f2092c51f824c8a9327dc2a481c08a0b140c282862e8aaf27cc14985568f930b4416747c7805a057436844738396073c250447188e611c417c47c5832e293c0cc47c38396073c17e4735813e01ec39a45058a0a28023e0c293024e06623dfca05134a23f431745bf8bea16fa221c44311b227fa3ddc08713fd1ee6482890705f51ed66d18da50a56362c3d9cd6d1aed1ebe434837986f227ea067c9f3019e28cc06447a59406145409d84948f4735cc6c6479b9ae6361a3cccd4d1ac50f1e1e38d368e7f348469b45f99a4234f22f2c5f90bc918ae6418c968c3f320c64e45ff887a31b22f3cc5718d9178662b8c7286770cec62340298052308a2efcc09184517460148c1c88cf302460e4445888a18ac6a74445878e179c69c43c78ba20f1c222846719d117462ef8d22878f15a41e3873f195d15a6294861f193114a622f85ff1909117e21e85e118dd10f621e85d118b110f619d856918910cee180845f18650c06014843d183d00a61f3833b1815003e007800d061a012c1808028864b234c19285288f17116447746478df6079c32344ff90fa170418887150bb213fa3c2c8f5110919ee4e1893c8cef270c4404563938619ea297c9d3138111f64e9897a88bb274433b4331866211721aac33117320d542b18bae87cf0cc41f3847d17350f6e29783da8bc7178c1ed477f9c12385a3bece071c2d1dee7048e148eef381c70a47719bd237e23b7cde91bed1db66db84768ed336546d447659b2636a23b0cd951b4d1d7e6c98da68ebb35ac6c0475b9a8635623aacd451ab11d466a28d5a8e9f118c696438d99460e323a6cca507191d2e63d8c8e8e9331e4647474798f632423a2cc4f18c51d0e6288c648017002c61f4465801630f222ecb9907cd0cc622e833116e111765b68b848013399400444259cca39a21acc359184d0f161ac8c2480170d640058c2886b70f1460643598e861094232845d06b60d645eb4743878a30423a0c3c5181d002673380088653396c19443db9c920f6a33fce450cfd14be711852e8bc7388429744799c3a11e223bcdc508ed11a66e184688a4b370429285e31b9914962928dd88c5734d42f3c5df1a3d118e677846288c333b4230445b99d6116a2f2cce70889177e23385e50bce33942ef8cf48bcf179c68145e58bca34421c6ccb50719107e659841e879b32c41e645f9995a0f1a233c73f08ce17e4655862b197517e62fc8cc88e7f325430fcc810bff31ac2f0cc550ba331142b4cc2f08bf306c21ec33b180d0f9e5d683548677158c19d845f087a2f3c5d583e686770cec5fd4563972e11f65b68b80867b2c1419e436196060cf2004c47d00120d847394009801239ea23ec47d0ac60d847384563801239e2297c52f1c6e1784716452f8a5e390223cc4791c6a178471544798a5e38fa23bc4770bc6374223bc5251bb911a623485e31b9d11a62928dda88c7118c23485df19f911a62f38d0a88c7179468c446188c2118c2ef8cfa88c7179c68444618bca345a22dc45b08c2177c67c44618bce341a22dc5e51a291116222845b0bbe33da22dc5e71a0911162f28d12871b0e34222862b198511162fc8cd0883f11e420f862b1981107e2fc8cce879b11dc1e6862b197d0f362fc8ccc878f11a41e3862b19790f1e2fc8cca878b0f14231835b17a6116a1e2c33b17fd0d561aa8461088a107c5e8435586762ff219ec3cd0ba20d541e3833d078a17fa0becdbd086e36ea0bdc17b13f605f405a85628ab7156c4fc409b8622026c2b445a19b2e36642d0861e8cbb10c44ff89a50cb901ce188807b00e51cf64a784df13f91cee188809b00e516de18885b68e6f0c442f585b68ae7094c09485730add15fe186857e8a630c7c2984735862215a21d0c31100fa0e840394731862213fa397c289096d1cb637d81e717522e9c322863f0c8e041c4f9472b87de299c1f845cb862202741d081fb0b95184e1f98a3b07d906764f9861315221242076c19b148a0672074c0e901d902ee19080ba8de71bcc4fb4495892a280a384c74f13f11bde3a689f8879f0f3c4ff46f580021f32378c9231401184630889f28ddf184c4f945e9864217a2376c89913fd0b3e00082ce8dd7226c4ff46e9864a23ea36fc82313f51b6641089fa82430c7c09043d187a227fa1e9c3d313fd0f5e1eb89fe88d7))) (q (ReplayFast.packedGroup 6 0x8400f8ba9174e041c07e89f3119227d23bfcdeb1bde38143bf833d0652222428f867f118a11e24cac9ad06550e1e6a383871a911bd62c587d50de9264e6a48d47070627f21c3c38713f9202e6a48659101627ea4c8c1a11452067a4c7c42f13fd03ee07d864f13e526260b1816705f10c6e18d89fc930f046417e4985845e01ac11a498393f2319c32a898198e2321a42cc9f316fe21624bfcdb30cfe11a440cc479123620622eec5dd13ed25ee12f82fc8ab3094c2ac4627991a189c6338c7092ef07cc2b6497593fa0da4531836692e7141c1e9451d8a3a27d24b7c6d105f125ae426883706151a7e2558a0e8aff1a7c2bf456b93f214542b5477398fa1dcc63f496993f60d24530834683db07a40f68a0e92af027436a4675822619d417e4953808e0bf24a2c91b1be5250e1738612927f29841e9493d9406135424a493b895a280a346c12b0d19142e3ea82fa87db0fbc53183ec85af0b5c28589fa926f1eb430e408d808a03a2044c089011924c6438800305f924b6001840905f9066601c81988c33045408c8618848f27e41258a39048d0e3e022838e925327dc0e18a2b0389249e0938293045d24961c28a0e90c7280417d87b910c5248e15981bc8f7702141e944ed84260b1427644438a22146c34840cd88860a2406680d111ae1eea46fc9f501e6025c07541ef818e01a406441e7985630b40f381ef05f91f3622b85bd81420fa21cec39d05a21f342de45798c6e15e207cc199015e066a058c22f016208ca07bc0f701f2283a469c11d05f91f9e3d887e680ab01544fe4859865a0f9c4328b928fbf14d43df476d93ee04cc0e581c28e8329bc27045d18f721f7a1b0c8d311be284219dc9ff10b21bb201dc361182e27cc01d8b7f0ba227dc2a2888506750d6e1b08c1913ee30140e9835b184230d20bec17d0ed914960be85248bcb0d843a045298d26179222dc69308b500fe1b0803f0a523272230c69308c11d3e349874e878b0d841e2492186c20d6a014c03f06c200a21acc36106b10f1e01f83610d260f1a2ffc361007e17fa22fc361007e117a222c03f06c21a4c2228d62923f00fc1b085d08ad30d8401f85688ee300fc1b08529192d1d161b0803f06750c061b0803f06010f9e1b0803f07cd0cb61b0803f065910f61b0803f087a31ca3a1c00b0e89178e0058742867b0cf42f143db867a0f6a23cc33d08f116262c487708edf16243b7446982fa11a223bc17d1b7211da48ec5891bc9246e2c48de6922b17c42f982fa9227237c195490d8be217cc1ae490582760482481c2a70e5d23ee17c839705ca0fa20b8c79311dd05b60b6817105f123e6501813d04950d4e2f686b506a523de4ff82fb11d61f442b047e38bda1ad43f148f58a86322a3bac9f5035a16342be47738eea1dcc18548ef8f621acc3c642e985d2280a476c6ed155a1baa475c87710f20bea474c02f018d102e63e827118fd100e201840b141d239e4fd8377006a0d2a472c73d14052386184830f05f12376502871b13761a3a3f5c7eb0a2a232e38d89f891932ea431f8ba6866327fc6b7852b0661231e4fb87b10de511963dc846505f523167098dfd1c01230e70588711c19230601f83610602151419d8687183122f61b98375141d22de23f82dd06d922ce04380890ac103364f980c914620332458c08104aa08da456c9f3007210fc2ab489f93ee0a9409e81c484131c2c38889f904120a94141489d9a6627f46aa8d571137196469d88999a363492270c43109c1225e6a88d530cb2346c39f4895865219fc28f88889127258440d488f8a7614d42cf44a7894e14ec2cf488d834e059427785351409222e2578a02904f112c1cd83e8903b256c4a84661824e08da232ca01134a1f542af400b86c2119400581d3182d002e1e2800a8b13377c23a8de086c32f2c0958bcc867b19844fe403f807e0cf401d89f30b120d8201fc9fb06c200fc19e4693903a209c4fd417d9b7a36ec220817d0d2627ea220c44113e522267358008910f059c42f48858d0e3012441ca0305ce220626984948b5b23342d6435f86be280a439cd331a7521c649b8935061505ce0b98175129121a62eb862890cf0b7c1fc861290cb2ea407d8ba690c71f4c2af486185ce112c1f9485f809600b601686d0821b28144dd810c8fef26ec28b83f28ddf27cc31c85850fee2a3c37747fb93f2174c3fd485d8c7618f450847f78fee27ca42dc9f50c6e174c314485995221502015c02b00821b42398c5d70e61139e4f9879d0b0e139a42bc969140121564fb804d13ee137409e81710379214e17182ce8883214c470844113f5214e46e89fe8c8700c436846418c861904508449d892a127416f80b705f921461bf82fc909f01f439d423b8b2e01cc03d823b0465213663e876718fd0d563438c1908cd0cc66bb8d8b1b3d0cb6198832d06a9042608482bc80770d8401d833c90973544424cd251a751c0e615870318590ece3ce83b2908f382c49b8e0c83a730ac0e98c2c908b365c2078d989087145417383e914f60fd2420ca0307ca299424e483f9bde380241ecc2b0dfe30b241dcc711073314c62d482f921220ba41bcc7d0ed631fa2aacd970aaa366241ac10905f920ce4b08948851b150414685609063280447e87db12b60afa417c7d10de920b618c831305f120ae0fc81fb05f120a661586fb1859) (q (ReplayFast.packedGroup 6 0x23d43a1400b91ea002c6278c648653178c194451f8bc6147a56fca171acd2b7647a8c4c95b723d46254895942e35a23fac8d70fe9205e4fb87b10b262792379c9df0de51d5e3ab8816801f00c4007444591ea285c5b58d3308890f6e2f183db11292b662a18c6695af28ec1908870856b0a5c15a855e95ab001c5074ad382561bc455e868c95a3322462985e6959f2b2c51e4acd92ba1aa44a4419992b627ec42b895d03312b2e4d2808713fd2b2651d84f0927b145449e4ac78cde275a562c269141d2b0e30f83cc958328144d389c2956f29a41a14a1b92b623f44a448cb8c662afc50d484180e2016c4c3462793f204f43e5412f91fa2072091c0b701660682090c12f02460482287c50f0a2a232c50245e39406395428b8e56865f23d462685e284e331dc31341db827e145c42041d783b6075c197426d84e209b417e4ab38d6e05844fb48f5988207fc621485993f231a463a88f48f5f351c3d78d4887cf2dac3b78ab110b22df41f34ab1886a2a424b4c03706ee25a2557c53b0a6a1a2a40ccda310312ab64a28e02806b10fc01a4aab8e7e2a8e3158528806b00d41a74aa187e228fc1f94a9f96d6079c07e80ee953b314c2a18c5b13012a6614988b0952704a40d14a9188a6109a4c7c3b110ea263c2134a8f96d627d45c988c9060109362ac824c951b2dac1f38858951731746388a38945b02845164a8791f234fa40cc9bd10312a163ff880105f52a0e17c809f07d12a06500895b0d31099e23f826711790f9e1f3832d11922e5253fc12b0abd277e21589de8b7b14542de40cf80b6033a53ec2e70a2a1f3204bc3fd012e1caa53dc0a114e129d61e68c87193529ce05a82fc94e30fa453983ea896f0a1c25b4a6394c61a3a537c3310a4929ae250886707de025c17e4a67854e1a4e0f98282879b1a4c1e645298d2614a220fc693083d1d36349874c871b1a4c1c643c78d260f1a222c6930889298e553868a94c3267442e4a5f93fe0bf425082d507a9080e2b5820313f129762cb868a90af215c26689fa819f27cc01980ce94b702c4250406787e6019c1f44a558a1e145c3484a519a822272410c9f5009e2082523c5ef0f261e32521c9010fe522266bb8d910ed205f43bb833d0652222428f867f08f238447018945137a368c3da8a418c9a360a41ccc8b0c4e195441c4a3d8b2e269c1174a3b9276222c17e4a398a86321a498c88b126128de6a38d490282214251ac005061524c649d8930946702040684881940622042698a31815a127a4f0c9ff11722782516c2a7048522064408a028d3705940c9869b0cda1a145094997812a265a49eca03027a24f212bc25704a2283a075c09501d528ae4fc8253026a091a513c4d311c928964fe836d145a0da2511c7130e2a0bea510cd470aca352250fc9fd09ba013c1b144b1942a12c44a74a1d89ba27f250dc3b10d1d1a4e6548295194d0d663498359143230821acc359187128666158c2d1832295460b4a179abe0ec46ae4a1589be280a509c7b9104528362cb89a507a5192e322864b06150a8e11582a305f513ce2cb84f30d21282e0438293045e295c1164a098092009c0d045058a0a281e47e8a0093e327cc14481ee82d705ac42f49ef94021bc455786c893db27f4027845306c507360e881cd141d27ae17e8559010a0186034806d00c202ea4f4cc050bbe30d461b81d3182e119a4f3c6eb11da10de21b89fa93cb27dc1a085508fbb273c3d685ef0fb91e9e4e784990f5a1e6e2f7878c80ab367c6d0864d1b061e6a029c05500a627d231dc9f50f4e18ec31449e3810e08ba4f0c7d90675277e2198a0e93bb08d44edca37046d077e04282fc83af075c0ef84a093b331f41368c7e87af27fc1ea8a3707ad206e4d2891a8e97257440d47478e961d1c63e8c7f18ea31a452e8c6693af28044d3855e93ab004400b839705c2112c1f4491b940a18bc554868a90df17d42fb835c8edf2e4c5b5832c8b13351c6a4865910de27ea23bc4770b11116e23b876e879b0f3422d43c5878a30e2349c3591875162648d858888c7246c6fa446188c21a4c2318d2e935b118469548f988c234a2234cdb508d1137e26f89fc893b1274501482f8b1626b237ac1a50de917460d285d088cb119450041718bde05c23efc53b0fbd20964dd89f9104a23e23bac1ab0ee91c3e2258303084d17163ff882e8b7f1c3c2e285be8fc720043f146198c3227ea2bfc5930afd1a7e7058e0d0b621a7a476c8ed13fd125e50181110236125a2efc5e50bbd274e1cd844b05ce0fc24e8c39b10c10cae19589f8939b1f6c4ad8696938f26ec31949c588da11bc17c49c38e2218ba4e0c9a5140926f66d984688a331464345490b940a242c25c49af809a1b424d6c2fb06821a1438387f2933f267c50249a991fa2694345499f90ea26ac385810c933321d450247f38cde19923f1c5930fc50d4e2c983528de722f41a6432b854e120a10ec9af0655085e10e82170de5166e3ed87f282fb05f43b7438793260e1c50740ef86021d142a281d3182d015602a859b13ed03ae4fa80eb145a03ba030c06100ca08ca48ecd9f0a4b24746d78524925f24bc70641e198560784616452393ea013c29147ed8fda27e2036c06d00ea08ca034c06900de08ca4cbc021003227e4153855a918b1aa43ca87170f191c663d6878c8e2f1c6438b82fa81fb) (ReplayFast.packedGroup 6 0xf965008a1d005a14d47218a0514061efc40d850f13f227f4173844b07ca00044258a03005a287429a8a051c861efc40d8d331a3a30144908359065e2b7418d8abd16fa2a344f48adb18c21d1c42c874d0e9e27ec4fe86590eb627e46348711153a328420f88f91a7e355444a875d1b56150c629850f03fe27cc4648e19102e123c30f847b1c1637f46f58b0e9097059c0b18a28902f112c18d803112090f963918d331a3a30144908359065e2b7418d8abd16fa2a344f48adb18c21d1c42c874d0e9e27ec4fe86590eb627e46348711153a328420f88f91a7e355444a875d09ba36ac2a18c530a1e07fc4f988c9142a386427d8817027e37f43f0861f006e0b9c1f2847b1c1637ac58743e587ca28ec7068deb161d187e56f884b079a187c2f38a2d14892bce6fe85e2957b27ec01c8af2943b00b45018a150a6a281454186b311a728744fb44cb8932162c4a7435180ce054e02e8986805b27f44fd81530072285429a8a05005a2acc541843506a10d5e61a8ada805b27f44fd8153007200b421a835186a20d12016c5351c86281450189fd09ba305c4fd865909b234cc0a9828719263474602892106b22b741978a151c32215c2658a011bd61efc40d89a511fa07fc4fc8c690a3625442a1890306361d243b7838d13d2119c3a78adb0eb6318442c8c9f083e23e469f8d55112a1d7421a844b05060b8414c835706e61a7c0168905091e1f846fe847f11a6326c1e6884b15be36ac587494b92962af44a34b37907a25aa583c58b0682253a541c857140e253a4bfc44b13f9214e5be89f3180a151407788290b9d054e5018e1913fa112c6fe85351c862cdc0a989fd13f60c0c4fc85151506059c0b188531bd625fa541c9fd13f60c0c4fc81f3006224146f5897e94530e5c54149058a2a2414429497f93f207cc6d589fb13fa196468e8c93180a24841ac832f15ba2df454689e915b631843a3838d0e9e34cc3ad8859193e107c47c8d3f1aaa22543ae89f90a2a31a44f9848f08f628b44bf415393f627f432c8d1d192630144908359065e2b745be8a8d13d22b6c6308747071a1d3c699875b166e216464f841f11f234fc6aa88950eba27e40f98c690a6a390c5028dfd140627cc26c84cf050e285470c8857099628a45008deb11fa253c5598a67050627d45c98299119203bc5838a8b02a6326c34f83cd10962b7c6d58b0e966f14d440d8a00966b0a64201481b940a23f440d45e39bd6360c6c7876902fa28046bb87b51b1626f42f1497f9c1627d45c98b0f119203bc4bf45e39bd6178c4a28e0b1c1a211c3bf8b33895e2cc6496891c962b2c542944905824e2412429c2e7072e214c5414b2f8c8e30b2127c099049d2cb66a88ade965728144d587150c5d0d461a88342806327ec1838030954b35dc6c541ed9b2e3664573840d080a07b252bc09d07d125364a68aa512a1091652b8244948b2e4c0774231846229141194b298a8a3172593c5450bcd21b61cd84a10b4516266a38d490b1221b45084b2595a2321c2a2840b03cd2aae55587989647349c69d4b218736109a58fcd5115be35da1bfcd4706fe352244bc89715bd2b864d28ae0963b1f6c54044a7850607fc2534b13850e056c4c8497f95be2a2c589451f8ebe23e40be8d3f0eee355419e8895065235ec2128d8f0012368c4bf851e96372a7c58cc00512d52c5e094847e962b319c4fc8b7d13e627d45c983db11921dc4315865518a51bee6158c2d03ce0c8437d4b139612212a568cc5d15a12c4600285ce95a3319c4c18c7115a12c3e6c18d7d06992c366c5891c8b470fcc1f782db0b45266e4d2899a961729d46924b0999360f32469c01f004627640f38c870a8a3174638434987e6019c469403793f600dc1bb834887b72df44f989f5172623242ff434d9b1e1da43da817d137a1ddc4a28e031c2211e41ed42e1869a27ea167c2e1059d2c1e4fd830313be22f41a546f393f60c0c3794b0580ce11fa581c84b15bd0d361a68a29069515a62b4852881cb02740724b019222150257fce0b15ae383257ec2c90a81285e6bc8d8b00aa285c6cf4835820620d257dc0a101c92be650087db12b626c42af43c7878e11143cc8af78cb2346a57ac73f0f312bce4fd84350689270e50289ab13852bc61ae859e8e6313bc3984aef8d621692576c0050af12bae04a82fc8fbb1c6c3ee485d8e3a19963428664833b21740ce4ae5982e2b944fb484b9a6627f44fd8d1d0cb2212a521c6af0d0a290a572c91f15c91fd62e687f495d3235c3ed869695cf211417e84099b2e10246cc4ae58a8a221407748979a6627f46938d3b112d24b66cb8d99108a24b42aa4ae38b861cc2570c7db0ac116b62e485ac8df71bec37f830a8a37146c288868a953f31f41368c7e8eeb15e43ba858d152b2a5431448f791ae23da39bc0a30e6d1b466cb84051b3100c64fd80310da20d5c1a44a178a5635b233fc67f0a3d0a16142828291eb1454501488991ea2a7a2f1c5e3111103be47a8b6b01dd1dfe2f1877e80772dac47a803a918323d45b588c08f33285c3cc403f96d623d401f475d942e1d72293ca170a4d00a65b58028878f2dac47a83c68bff2dac47a85fe88bf2dac47a845e923f2dac48f456996d623d42b4477196d623d43b8474596d623d43a2430196d60c02196cb6b0659151647a8544887b23d45b5843c8e87)))) (q (q (ReplayFast.packedGroup 6 0x35b43798d25145a1dbc6c78d770f6a1da46c589bd00aa11dc29284630efd25fe26f89f713f614e430f405580aa367c0db81ad0aa925ae21a870e869b14d41a6489d907225ac41e8356869b37ac500802d140a21d46d58877076221e455c8e431926137c6028921182e30844fb8c6713f20d640058aaf13f6347429c852d0a7638641a088fd167e19ac52a8dfd16fa2a342338a1718c231d43a38839084a0f9447c897f1a3a324c6028921182e30845be8a8d08ce285c4fc8c6706b2318463a883907ca23e40058747084a27ec33584b11c32360c6d5844f161e35b44fe8a650cb200dc43080670eaa123c32f85270a8a20646998b091a7e349444e834c92ff25fc3b98b0f103235b458489fd1a4a1964528876f0eaa28b43ae85e2869b1dbc1a64aaf940200b4502887710f227dc25d834111fa256c29d88e4929b314c63389f9142e1ff44a6496b99162c644b54799872e255a016c02d0a6a2812016c9f9005a1e644dd8a0111fa2aba40ec163072d1dbe4fe8d330cb21dba3ccc9a5140100b625d802c80ab367c02a8409103a1e625a1c9f5172a0cba4b5cc8b1072102c5a145d792d6000c54f432993ea2e4c2eb40098652002251ccac3147200fa1e6c1ab079911a66cf8468968f0a943494a97909a173a545c9ad1a7d29165228a2090471ab441148bb952e1482197cc6713f2314c60b8c0516fa2a3423389f3065e27da2a7cba90a9e2e9a2e4c5c911762282197c32f0bce2a2a5a2cd3313fa349c5698d3b1a361964596457581460fc210cc9f30b0a08642ba4b4383ce0d5a2e1c5c30ac1260e4c18b088c972ea43258ba695172a8c426840b151604065d48ba70b9e04040028a9e966f0cb42334b259aaa28b24a6c94d164a321c2a28005166d2cbe01c8435018d2bee281808704652b863828a4695a3346c56947af982e27dc6028b2d15a61ebc1bf8ad0869b290c1a64add98a6316c2f0894c95b736446d1487390e62cb20f5cc2b03d630b2569c5f915be34cc39f4ad18df6117c551426798a6117c5518ad90a51099613382651179156e01080950ab52b1663e8c7f04e62b12545cc05154614a441b8931965e30aa40ec81d0e7d225670589311c191f76231877e8e6306940aa87308e9b1e543ee469b834e1c7434d44618e9a11821c6c38d08c11d3e3a6874e884b0e343a74329865210923aec8950eb9290e44a8d7c945b22546bd43c5878a2b721acc35915b9107e650841e942f30dc56d49958a2e280a4b4cafb13e524f657089fe81cb03944fa493792d227ea46dc93d1405232e4658a048f3f0ff428a839b0896026417383f48deb05fc37a439d873a27fa2e8c17f0ba108763cf821c8e0f1c1c52147f58fea27fa435cad3140112c642b84b08b8b21dc2e243c382560f0a0a7c14f15a10cc650b833090332a2c56842a384220a8a007c167001d03d66c78818811b27d407a808c8e7701ec39d410797522e9c51681068f8327e42ed89368dd321ac374409b80fe026a0acc1590f811dc646d899482bb05740ac82f88a531dc42944a77860629dc55846f398fa31fc13982690de5087646d821c96831eac382878c956b090c032824a8eeb321c561414f829e2a2a1e6c9f5035a1dd201fc03f07991b66500895b0fb6157a361c6d9156a1b0a349c2870d252cfe4fd866b15062af254ac9f50af22a542be4b3d8a8a1782580c5e70df61512487c90f16012cee2d985d98bb2147256ac31b084d16863688ad50b410d6e1ad8ada9087112c42149e993d22b6a56fcd5315bd162e4ad86b90d762a142c54b39940a0d7453c414f9472321a0a3c14f028e283a425ca051096246a1a8c35107e52c3e1cd8b05885e109a4afc9c912be1e7c489465f985630b40f381eb0802101c32f48e191c2190a57dc5790b6615d2579c2e716092a7647e84da920b2ea40808ba68baf15144828c2c8b7f175c2df4a79940a273c4e14a578a7614d431789ab140929161918a36947319546344905980a2412315c62b0a5128b6002864a94530684095855e9213173c1e3488995f627d23b9cb7d13e630144fa8b93119203ba318c44f084d098e51c89f884c331f463f877304c60984318485388c6380a40ec5290df618ae593862a865f2df460288530a8a001444442239a3a27ec4fe8d330cb22bd2016ca03005a088c19788d314011dbe69d8b2c865f14d45024223805a28a4111853b142a1a0c47e8a00844714ec500890913f2150c602892106b20cbc634874919260e3456e8ab3050e00b45148a670ede27a456d8c6110b2327c20f846103e60a0c15289f70d5e280c28a8a151c321f6c47e89a5103a0c6c5428dab13fa34cc2258a2d13e614d472187bf165613841118a9d1ada158464d8809101e0f346a48d1b135a1d6c692852714a234ec44a8d511af62b7c5794a2d91ae170c2b088a114f2274225bc2a7096d28a629a8a04929b2b442a18c8691a7273c50a88fd0d061acc469458b8b16253250ec44f14ad10166cb8d99080a1034507485f8ede2a3442f8b7c921314ec29a881b1401221e18c8886920b1514077872d1855212e48484ef15c60d7240bc35d0c3f0d0434143e5993e107a016c53b14020f9429a802d142a1efc3c3894a891f382c51d8e0c87cb28041f289f5143a14d40168a030f7e206c0ff850f13f202844fe89d514fa0ebc30f89f9091e28b230fc989102d) (q (ReplayFast.packedGroup 6 0x280254bc2d1079d2a4618b89fc9513011c0e0448b90fa21ec24584ea8f772a2434a441993fe141c20c87ba94d3171c2f44a4f838a01240de41bf949e06fa532c08507fa0f4a528c431152128c65188a049473256c01c89fa91b327f426e804f11b2287a51ac8fd1599093612689f89463045c55f88dc940f19cc4d386c88fbb390c3ee439593fa112c1ca49e5810a08c2419c6a910651da66c8876902fa1ddc19e80090cfe11e47088e03128a26f42958da293c7165c28186908acb07cc143857286f306a40d5856506f1271e4ad8598935f0d5c34389e8892b28c424a49a98512140c0fe89e2931b07f428180b09317054454b8aa2893b130c0e280490939220650182e7110126060a78b0885b328941b3804500960bf416c82f8927f27f451586d585fa11fc16e8a2480d70214035823086f70dec12b43158526278a139c31504e5027604e86d4833f04ac339819e836727dc0af84d70a9106c60d981b106c523665348364907305b44d743d193fe24fc1e8406b93fe01d449f806a8cbf17944fb8c191842197a37ccc5b10b231dc41c406b80ea01ac1e841d98df207644fb443791b210da4bac3970b79254e4fe82e70896287c04e882c80f3280c03c89f5140214e443b88790932273c4fe82e712ca27b203cca0300f20b9c4fe40799402280c03c813310ea273c38d88fd1572295429c887710f212641d889531402280c43a89cf0e3623f455c8a5510ee21e424c8539076227f4225886112ca25d24a9c9fd08962594492895306c525fe0b2848a92eb04641b64079940223f44e78ab90e36295403c84f105ce27f2492c44b05ce019a03cc875139e1c6c50088fd1572295443b8879093214e41d889fd08960b9c0338965084e0d8c1b68047069228ec05b896713f60cd421a8079113a27ca03cc87504ea09ec0cf835f039202cc03c892492cf2c74500496586360c0c50d89fa887b0d245038a54829f2a342f28c2106ae317421e814f007d236e50182e508da236a410c9f508a620822e4c8d70b9125867058e0d108e12bc4964955839e00cc514440d881a365a294c45f147111066348528887710ec220494d93f20be42bb813b049515260e780470a9124be2968533141d00fe54685e518420d5c233854515ba314c22f803f15b22b0a494c0190036007430a46f5950a1bd417d49258896011c02683970691214650289a510a114de358837f0a6d18064fc813d0c0121463dc862e87130e2442840ad816e02b40e4490786ce04441b14825940a18bc34581ff104922763d6871b0ee5222621a870e90330ec454847e989f618ba1d0c7e9074101561d58054900727cc1498b2e86ff0dc41bf47f38a4e1d7a3b8c9650ee109961b8837704c90e062ac838104ad1e9e3e181c884e705ac17c426998fa31fc1398a9f04d20e04492479b8536200a132c26b04c90dfe16d836c82832cb45a2837f02822a7c551459b93f6235c2cd89fa8eff176c4fc40618ab2018417e47738f2a1e6a336ca0112ce19b448384da822f281438d89c681e3045c0784755808e0d9a37bca0112ba23f42af410b820a042c17e44a58956129450746f382562a72078c0f109e107560ea8a0e8d5b26a4502428f941e095c14782328d2f12bc1a6468180f608da12dc25b117905de17e847f008e0dba0b7c17702dd09be05680b7125109ae137826b05f9197e0e983568b0f27d402782b30b0d17fe4978e0a80c3020403045618abe14fc2b045e3822a15622d0c053009e10822c4cc5b13022c221aac5df06ae0d5450b40eb93ea03cc075458793ea115c44445378b4a011c1bb897482df05bc17c451f93f6161c4b08a850d2d12ee29b89cf140912164d8866f0fe617343c9813f090a092a10ac215052223aa016c02d097627f226fcc87083d13663b38a3504d912ee26e8a0289171a043348a1287b721e43d340c9807210d406442cf8bb61bda036c06d05f90a7e6aa875c84cf2df44f989f517260f6c464823d9546195413341db89de0a7c2c7415184ce17fc32a8aa2805b00b450140078b12001c1c3412190ee13ba02ac313059d00b629a802c806f20dc018c40b126100b64fb89f900aa1eac26f802d180a248460b8c2118ce0d640058a051c8621d443c83b110ee36ac35684bb02a227f426984cf0cb20c0c2258e1907ce273c2338dfd1506285c3878b0f18c210cc21584351ada31d43a389f310720a0411e80311a3a00dc3a784d909a627e438d89f70f5621d41d8844b1bfa273c70c84cf14ca054443c88770d5a360c6d58c67024211d4245847b11ca223c43080671c1626e432f8d33140237ac4aa8959081a15143ad88190a4e107c28f412189a627dc13f8281139e299443c88770d5a0ec426f82cf140221d42258877076221e455c88fd129629544478a1d05f20c7c09088eb0692083c0ed89e489b327d43b98ae1103234cc629841f0eb62b142f388f90a4e2b0c69f8d251aaa1dbc51685e2881b366420685a0897727ec02a8a0513fa134c4698a00869b28dc1908a20847b015426988d31401015629a802d069a08f464984df180a248460b8c2113ee319c4fc8359001628147218875076221dc385898d131636ac6c18c5318be31d43a3889d07ca11844bf84bb1c32187c1a08d1d0962251c33588f913fa34cc1f384cf09b219642258d3f08ce1d546aa8ad5129a1d7421784331612) (ReplayFast.packedGroup 6 0x2e8c5468b7d065a2e4c04385cb124e0be25d1c93d14012bee50087df13fe19ac5ad41f7968a0be457d81f6974325cc1aa8a8d16fa0cb45c9882b110e27f24b9c97313f6005c0088355065a2e4c5468b7d0c1a181c4fe84530626192449e8a009467056c262497386aa2a345be8435061225cc1aa832d089e2e4a4b9c3ab084d0cae06f832a8d9b27f42298b688d83206c4ff42ff85fe2802079c0f31465184e36686c112910fc61f886130146265430e454793ee305c3438b8e8a6f1be41f2413193ee056c09844f792b61f4c2a3448d932a13dc347419b910e27f207bc9ff010e034424680f7082a25ca024c9fd089614da013c0270092066a572cae50bcd2e7e09889f68f2f1e3c3cb8a10896b0c6c42b84b50b312e7659f82fc958f2b1c5004b9b972a27d44f988650075038e4fc813d056607cc4cb8a2b0486038c3aa47518ea234cc69f4b99951a119a2f9c13d156d17c62f985f1105d2e5e06f8362924727dc09e892284c7098c5844b91985a2e3e610835695f7269451e89ff024e120252ec08704662bec52e47e58f561f92044c9ff0a8210dc0444b8d905a29425c5c2df14052e261f389fc85530a641548a0e970f31d46454b85967e0d224edc38506c91ef64828b1a8f531ea43de8a10926f0c6c49b434592b60d121f7c06500ea0fba182c9fd06d60d9450a83048d1b1a3450042358256276c11a4b8388920fdc5504b8189e60f4a465c3b1073e232a5bdc499150a286a06cc39b01b12de64e78a3486ff112c1bf4b7788962b0a5bacc530a8615a25b9cb131585272e029831b05ce112c26e836292271e5c4e5891295c330644fb8c0515c12dc638d86909297165c56583ce8a03257428048fb940226944b3430586360c144a546cb8ad623ea287c50f14a91a36095868d157e1b2a5b7c39b075a0ec44ff8a05139e206a5b6c9950a261a42098c1310396071a5b5c9ff073610bc1fc43459472215c1a289fa932f265c4fc4b6993fa0b8c50f4ab7956e27da5b3c9cf14092d964fb804f13ee04e455bc4dd03790d1655b834495d31604574475593fa11fc26e8755116d2c4e011801f02521f0c589457190ae25742b84b63839e2c4a574cae913f50d2e1b8834a868b215c51c834496c32a140474b5f93fa34cc51b875a8ff31fe44fa4b5396a62812570c1d3007d21b6225886c958727f41818ae089e7265427947cb94e61f2a540c6a90ee50f464ff84a107a128be1ae89468ed3390c3b44a1393ee073c5444a098b02273246dca090992017456144d585ce280a10fc23f07b2087c185449d86362d421a5c2d5069505be4fb8a03027a135446d809902de1272445c51511f51fc64fb8473038d1cce51d8a80887727ec4d3867311fa1b621d9c87910ee14e447e83b30a761d2a1d9c87707620c6c1d98a231002084c10389fd13f6112c51743b38a760c6c47e83b10ce6269c4fe844b084e10ec44589f90fe227cc1d98733111d1fc61d8844b084e23f421a86d913f510ee21d887710f20ac447e86730a62284c2768a85040e27ec21a87f091170c6c1d888750a72257443b8879056223f44a78a15027e27f4225895d11fa269c501851505ce13c459f843d11162592517c427086a10ec3f84839805e20e20e3c9f7038a28bc0e347198e361c625aec6a102d21aa44fb82a505052d4e47e8b528a9b1534001841696b7113c5874b5982660bf25abc39f0c5d2146502887710a12d56502887510a12d4e4d3876a8027004c3cc44f58b2e13d43484b5193fa115c1738a1e81131bb419d8089018d22de45b82fc8eff27d415582a50efe1082122c24504852cbe144882b05051da66bb876895bb14942958d9e9523021c1178acf0a061a2a541ca0511fa16ea4cdc9bb10ea23f44cd4a65939e0d7441947bb834e064c0958a1314011b7e4fd87bb0dbd00ae01582f89387281447589c28f4b280c17387a4872b2a441ca4a5393f2008400c81f30b4d281e0f98289116126fe1738b4a90ff279c3a2c2d70689192e0da81af10ca192c4fa470d8a8620dc4fc43c5878a30ac1ac8921180a294c61646bd93ee058435e45179406145c4df43a393fe0e8c43f45378a6e27f2242c70d09090b6616c89fc87b71c6c1ed45298a5200fa0a7c745029d20e6008883893031d144c04141828227f210cc21913f51e66006879893471c4456e497994ca27fa4b2ca07140115262a489f691770c5c4b2437f86fe27f2064c0c913e51f1e59789f28f43131c5414771942a25e23b5ca050d222aec31740a5814a2812384c9f911761c2239dc3190f8d13663d08770863b1dac26c41f783ee1cea0b5c31d02d5257e4d1895e882f105c6cb49af935e197a1aac35513d12d3e00e801903cd2d36011801f03cd2d2e28a83ea969327dc0ad889e87f327fc16a83f907ad2d162cb89a71596249a06cc4a11541023e47e89c6804b0364012808e967f0db4028836293d715944f54ac191fa2b0217fc2d705a20bfc4ff4b1d8b2e0f3a54bca9713fd29864d08a60963328544a74ae188fe22fa3f4c7e9140929ce0e28a4f14e522fe4fe836b145e0db2192c8bf11c60c9256ec9cf02e12b6629c8e18846b04ac33782349587015c0d04aaf91fa2802460c9ff010e0f3c381ca0111fa278a20bcd99108a105a0eccb7f13e62e4c4fa8545118230ac616870303b2041a2cac9f50b2617dc2ca4a9d9472))) (q (q (ReplayFast.packedGroup 6 0xc1c00885e502ce217a008c00d060e00442128839182e27dc649874f03da10d4017830d1842221c0b389f51726217c4d78c610df221641388c530e0a31741a9830f13e200ec4ff864b126215142338c05080a17d41d3440589761f9a1d3c69d0a6a281459c835d028e23aa1a9c705097605c2008c307074e07b4005874718c20044006873b0a8e26241a943a7802200342f2898910bd07b61e2873b182d079663389f900161d243a3865518a6317a0f1c1ed03c60794202423d88be08f204dc3a70135110641989fa847b08f422045a5863629444fe45918d8627ea1fcc087124d0b0e1818b5a856727fc1cd83f881d727d415380ea837f27dc26e813d0ada0acc02781be85730ae4161852089a3112c3a04225844a1342160cc2b185a2d3c57f86ff0577074c4fb410d83fe07cc08689f881d30aec16085ae80a3014402d80e88b1f2b7c699873e8adf2da4501456d93ee013c26e89228a97137406b44fd93f21edc342858e897f252418d80d68727281443e8a3086fb07fc15587390b490d8638f8ae286a7217c4f4430f93e6021c21f828911d10bfe149856e85ef17644fa42f58e421ec43b942f39406271444142f1810e15b2167c9bb09de1a3a162ca1500a6035a0a3c685097d05161e783d5028a051a14ac4a105fa2e2c1f942658636109a0cdc2f505e60bc417b83610dd1055e3b3825913f102b626e847f04ca04a40e58133015a055a0cbc1bf0379061669989fd0ea21d6c57b88f882f70c6c18189c713f5048644b8d7681ef05ec0cb40db86fa0dea060c9fd002630143678c2d06ae1e5436b86d30d8e23240608b93065a179432f85470052056c5a38b7d0a6a27e430386030bf61cec50287b70a7214ec50180db063615fc27e89490dce21a41ae40db93fa137429a8a0501b627f400b844b072e138421389ff086a04840cd89fa81b7035c0dd8b2e81af27f42258392818327f42298013180a030413e81fb03f220b406b89fd0026301406081fb03f220b450180db0026301429c80c103e627e40ff8535140a280c4fe81fb03f220b429d84530dae1b4c3638607110e04844158b6913ee151c0cd85e513f60f9c1d887bf1401036e5be8a8d0bca2d442a340d793fe035c546885f0c922df206bc9fd03f607e441685e50a8e2d4450140c18026301429a8a050a7627f436380c111762802060c013180a0a543ca8a330a8e17945468b7d0c0e1b5c36389f70a6a281429d853913fa1e7436980db002627f46028795052a28cc2a385e5151a2df4443860d0c0e280c229879d1206058c0c38183030a192454c80d701ee114c5468b7d110e058c32489ff030e14d4502831110f22624060893d140103de4ff8013180a0a543ca8a330dae27dc29a8a050da61f8c1ae84da81af2a345be89fd08a627ec55e83e7086a035c089898901ee164206dc9f901b62a345be88870a6a281429685330a7614e42298163030e060c0c2864913fe04840cd89fb157a0f9c21a80d7068e0b144c440db8506036c1678a8d16fa14d429d89fd00720f9c21a83b101a2021c4ff881b14010b3e4fd819b0e6204841d88a5113fd0b16132868083371f8c2a584ef06ba199417d412190f21cc207bc07b0add03064fd82ff157902764e689fa8027004c29a8a048027004c1aa80f70f2a0d6c29c86b3139e0cb45c9844f151a2df43058779013a21e44ff812113f9027613f83b106a61acc4e7832d1726113c5468b7d06ba066c18d82c509c2109c4fe82fb13fe0304443831f10ea02744b982f88337113c1d889fd14060b9c443812113fe21dc43a8ab911d6295418f8a1d05f220b4167412189c222ec50040f786aa0cb45c9844f00260ec45468b7d0c1603dc1aa89210a8e14e409085cb14050486500853b024103de1ad80f710f621f443a835313fe13844fe83130f3103de07b88fd140103de07b831106aa2a345be835b0a72213c1968b93089e14ec270831b052a166421880871402256c51c89fb01a20c2418780db13122cba090c95d11fa16643098c19172103de1aa8a8d16fa182c009835b076214e44278121065a2e4c227852d0a6614ec270831b08620d4c490829506ba166444580010336305c6108357185630b45a681f1153a03da445c44f09c227f41898798909f0d545468b7d0c16004c1ad853913fe048643c887707620d4c17d831f06ba0d041968b93151a2df43cc8015002204841968b93089e02844458a02824327e40908973059e0c4c4fe42cf8682113c29d888f059e280c4ca8a1513fa0b8c4274973865a2e4c227831b171227f44fd853b111e13543418995142a213e5cb89d48f330bec18f89fd110e20ac17c807b0f310d4e1a987e306362e244fd419b855a056c0cd8b2e8b970cb45c9831b16a10b3e1a98a2e83ef26ec167411193da04441b3401383ee14d45d0853b12e60d541968b93151a2df449082951466305c61083571856004c218884f13f2021c50088fd12362b3c0bc81890506036c06840138a6a14ec5468b7d065a2e4c14a89ff0b96004c4c48a6713f2206c500484f854e213c0b38282909f0a9c14181631312120442745cb80f6262453389f9103628020fbc535174214ec4b98355151a2df43068607065a2e4c14a87930f2a1de41ad85cb0a6a14ec50087df11fa27fc317808703ee066a2e5c9f90e622bec4fd87e306ba18bc2cb89fd110e) (ReplayFast.packedGroup 6 0x14d42cf47e593f2319c385883a8e5b305c4fb8b9313e62df4464891f0e5918ae4fc8c690a8618aa2a6c54d1bdd1796592889b0bc916262a185888f9f31c43ddc54314e91e9e62986648f331dbc56847958c9a360c6c543f589420e6c1fa477f8d7225223bcc03b18a61be22b7cd250add0976029825c8ecf349c2fc434b869627ea3aec501164e03f449847518f9e2812126c9f915d609323a1c8d712791cb65948c2d185627d45c9872d0d9d1d0670589331c190cc66c183308e7f28142758a308e6328844fd865913f91cbe51b89fc8e33281443d88dc8e0b1b5c2ef4547897e151c60246ff85ce145422b8a7a8dd309544f245f5982e17d2373c5e50daf34cc69d46d386d229b41b24399950a2992046c9f508a60232025c9f500960e622c0c5810bed170e4ff88790b851b3e594888509ed1b364fe837308920db22abc9f30862155a363c9fd002e005441686cc8aeb18a43fc85748d871b0c501444186360c0c22046c3873627fc50083b1075a281447e89a50d8607fc3ef46c387620eb4333853b12351a8e416836e897f12fc1ab8a1714322e620cbc19713ed1a7659387748d032a8c0f38b268ccb2cf453a856d0cbf150c303454d8a4a15346cf46518026124c5c98b7d052628ca325c9f51726232448f463f83a60d5a16dc44b003a0b6c06c46138636109a306c44b06062c3a305c1d3164d15660ad8b4686ff27f4181837e89af285426b894e8703073c0e5886c86f71f0c200840703990a864ff89b10dd909760278550838b07141c2855884930f940c241c586f60e020e0c53710b10256150825d012a0922021c9f7038a070409980430941181e6338b268c0727e463485430bf731c426f45f791ee27fa196c32d06ae285c50c8b368beb004c6108a170a8e301459b42bb89ee2ca46028687057500be3a1802e815b14a429b8747007602b22f3c5290a6e1d1c42c80ac8053004c01445e59aae28b22f0cd571485177e6ab875c8bb3355452145cb935a1d422d7c9ad1a81161e47c87508adf23e46a0441f9912107a2b6cc8916110f161e28c5e8a8b0f14630400b878a002a1acc35918bd14de1ac8c608a530d6400540ef81de1782280c0ef0bcd13de0778c5c897f2a342ef4493951a1792196c32d0bbd0fc655083f088cf1cf425f416f813e05ba22fc8b713f90f6e43b83da880b292c4fe80d7027220b217ac6a305e90b3e1678a0487cf05943dd414f829e14a21d3c71d12fd05ee18b817a821b07f408642358cde08d21b0c9a512950d5647e8500834b06944284353855a1dfa088c11114090ca65318a04861f13dc4fd419b8ca2066a183c3af12ad0b0e43c836081c30aac05180e10c5107b631f80d083cb23ac52b4147939e21bc38c4111939e2b02071c9fd0606035a017c747005d02b61f2838c805f14dc1c64013865a1792008c9fd005e24841ac800b0022004c4fe8011005e24841ac853503da00bc4fe80110a6a28140a3835512420d640f2874f18c22164388828901c6273c359811113fa0c0c056411193ea05c4456880302b628044ff8229033223f43ef8a03144e01e2071c02f002214d4502892106b204440f28c610e9e305c00889fd005e14d45028711060609c425d80e315620ec457d41ed83da28141aa835b065a2a345ca8b9316fe0a043a689f90ada280a0f6c1e518c21d3c42c843503d9004e6298c5f0e8e1d3c37c8355065a2a345ca8b9316fe004c53b85ef097628140ec871b0e9a23bc1ad41d993f231a42a18b86828f0cb45468b9513462dfa088c355065a2a345ca89a316fd038e4fa8b9302e20cb45bf835508ce31740ec8328807727e46338655170d0046017892106b227f40088c93084a07941aa832d172600ec1818163072e0f9a017c9fd060630144fe802f0bca0d6400580e30222151c63087470e9e216437c827118a631741838c05058610d43828c050f2227dc1878705180a1e4425d81470fc90c3e4fa8b9b103212ec52b890d0fc90b0e4ff88ad05861d344fa43078a6a28120f2c00b18c21d1a0a3c5f70bea0e9a088c0e313fa00bc2f28359001610d41838147005e197c071811113fa17941ac85870a8614d421a800b061e273c0ad828b180a08243f389a30bee17d445689ff03ca2ce2187cc5318be1d1c3a78c8b18ea07b4634430798c21d1c3a7885903db1c3c5b78a0083cb0ec44b54147805e197c4d780e30222273c60286a90bca0d644fc8c6703ca1d3c0a389cf180a1aa44fe840b13b207b422987551405051e6458c7518be314c29a8791168202b44fa889d0bee21bc4568147138627fa056c43502b627f41458039055a013c229852d0a66280c26480f3015907b64ec884d13ea2e4c44e810716fe00a2088c5351409038e01785e506b2002c6028c93084a07943a38c610a8e056c5a3403b992600ec212402f81c627f41968b9314ee2814229802f151a2dfc5ca8c05002207b43a689f9037e280a071c9fd065a2e4c53b8a050a76114c0178a8d16fe2e5460280110d420c1c629874303da09fc13d889d13f231a42a187490e9e322c63a8c5f078a305c1878a03027a038c49482dd049a025426e804f08a627b408884930f4d0c3e50f8a0283db324c481842503ca0f140f68c16860f28144fe84530022268c649842500760f1460b81ed855a15bc597403b83ca0a9c397402f8022058c1cb83e68023)) (q (ReplayFast.packedGroup 6 0x118c3bd45b788c638122d1c9450ef5154e6c88da48a53363c3b245239b1e3692290c5290e9113de29487468017002c3a3433d9c860cf21d3ce430cfd07263d789fc836706cc0e443a5932a2b221bdc37b13f1003600688e082df28fc0b741c58e8627fa06dc0db03890b6e01182da834f069c1d34309874a0c2224ec83313e911c639689f4848b09144fc4095812a27e2077c43d01dd06960bf81a4888316dc4fe443d897e13da1abc43d140100a60148356887b000c29a861a880b0aac31643ef86062c121f6c9f918ce19542fd43db8a021dd2001c53900050f060a389fe82071a7c0818894872317fc3a083910c81096e12d847e8453360c11442eb839e0baa1bdc09907de1fb2175c37b0b450ae647f855284531ed40cb8d8e8417360c3b2875f1b1e14ac6b684c2832f1b5c2f041719752194c5d34003800614d4502415d8516066203ec09907fa0fb2001c15b02ba27f40018711139e01f40b8820a80fb000c152807d13fa2e7c0cb8a02841727d402783c08393152450a84b1128e1a0c49b41978896137417387c882bb27f40018a010d1211d44e789f300fa1c440ae844b117610c44d38365084d057603e89fd02c21acc0018a03027a14544e882a50fe101f6001871113fe26ac47a89fd139e280c26e82e7027a2804278807d02ba268c0ad82a5149e177422581470879057600189fd13fe280c09e84dd0e2223d417384f10d1211d450089cf13e6112c0a389250e760fa404f84710f7e21dc43c849911762cfc51d88fb12d627ea03ec07d13e9051e1d683b10f7d01f628a82e70d861f32001c00313fa27e44e78a0300fa051c4fa8a01093a28d20a3c6a90f221c444e787ad148e051c4f98441023b112c270407d800627fc4d58711139e280447e83b30a6a18ba001c00311fa2802001c11d0736000c4fc89fd00fa112c50182e709ba1c444e7860d13f6257c0ae87ad134617bc0cb885b1402269c4ad8a55104e028c31d86290c7218f43388757057213c42bc813f12560baa0cbc2e709ba013c156819682bb056c50189cf13ea20845008404805720b4015411d841627fc4d589f913fa01f42258a0305ce137438889cf02ea206452a87f700ce056c08e89ff0f261c444e787ad148e0f6c35d8228823b27d402782ad023a0b9c26e81330272112c4fa8523009e287442086a2823b0724278811d0f8503963598b4080fb27cc4fe89f90e22273c50184dd05ce112c0ad828b1402269c47e8b6f14aa2494430807d13e627e44e789fd02ba039450088fd16de1c444d3896b13f61b643378b7b02fe079203ec9ff086214844fd8613011e01f402384a104f61772290ca0300722b0c091813309e110165a882ad12a605ec5b2415d940627d40278b5110720ab418d89fb02ba023c5004197832e11cc1c4c13f07e10d961d48b56841723f45004175875a0ec448d40e590f216fa067cd270edd000e38889cf00a6213406780e51346291c501817513fa101400188fd1401000e42680cf0f261c444e780e50416291c35c89f90e6e27ec42589a313fa014c50182e7089613741b281750eda28041cd89fb13f20b9c26e89cb0896269c4ad8a5513a22494538835109420e2405186e30006148436f4405854a17ca03ec2e7089613741b2843107361db44e88351094221040e1803301a201f4202484b93fe26ac2e688eb0b7e17da39bc0cf109a27f439b860d13fd1f1e1cd844f14d51cde3c9871101ca273c52386b90416280c475822993561c444e7827b0a6a09fc59c884b0e6e1802067c9cf00a6033c3548a03109e2802067ca0313e6014c4e78a0111fa08a44f9828b019d08a6233885712b628e44fd89f305161f1411487c6819f217c4ff86b302c2273c50088fd0e22280c4d38a5500a6033c42f88ad13fd033e4fd88d30eda0e6c4fe844b05ce249414a80cf06c9217e35d86b9140223f438881e490a327f426e80e2909f257447e8466909b27d45018053139e213450088fd08ce256c4fd8838909b1aec42686b911d627fc359805313ea1c444e7816114060ec422780971402269c47e8a5510ce1f0c156853c909b14d40888a0082af31fc0ab8c7c9077008c010872e835706a40d58730836f06d40db87308faf006400d872e8c372814388861a8a4b346c56885f90bc10cc619885248c83382c70685ff118624cc320478d969a041a105c20d04161e323abc8710ce10c9e25283268a4314843eb87568a97152c4fe47cf935621d445047c98a920362371c053027e1b8c0e146e5967a1eea31fc58f1aed1896610863e8c37273c5a9449198d212444fc4617965a1782184c3090f9116de54585e489873494373449196521f3a242cb29167908062fc858e837b316c2fd40e581ca2804100815b0f5a27e437282ab00a6280c09e84c3037a234c29a8a048403056c50180530dca0aac29e853501ca1eb44fc8a01027a27ec54d861b0c4a080413f861716d61f0a100c4bb13f2281447e89a716da04441d887930b9a16dc43b849904fe12144e18201092225ac4fe40e594060392363c3230e5d05b618b844081cb014c15589f5089e0394372883b0d8e05b21e0c9f5089e02841e0415d93ea113c072883b0d8e0572373c5af0dcd20ee4fe8405156d20e64fe82e708ae2362239c9f702b611cc29e455b93f200642ad46cf982e27dc2fa891f0d9d20ce2fa872c9033) (ReplayFast.packedGroup 6 0x2df424983590df227d44f984df083e08f4280454798a62e541968c5b18e227d45be854714ea15b40028a9f120a14023e4cc530f911f361438a328f932cf432f4547865a316c5be89f318e229d42b681570a8d1ece22983ee8bb319346fe8dab0cb217642ff8d770c1a35b2204c40904451dde1ac84f68edb014c48343c790ea0b0c3a1432f93ee314c2498359082a1be46338c5b18e227e460b8c05173206d46998a87006e349469d832f032d078e22083c7164903d669386e70a5218b40be8d770eee2b4419e89910012078c07a45f39a4a207c69d89bd165a2a942f945e58d6e1acc25b40fb9a66053c6338c05172a27d44fe8c5316fa2d0c3b680fb1af105c62cc8801059d04865be8b991a662e544fa8c530cca05c454585e502411d265be849318a60d6420a86f909ee1d3c4fc8b9513ea319c3bd81850a4e34cc5438c5b18e227f43a487b28f87314c5be849306b2105437c8c5b167a197c6998a871ade13dc23081850a4e27fc4fe86650f671db43c8876886cf065c20987b30c5901464fa804500a20d9a16cc0db05b11d263a489f88f7b0cc46f747478e8e1e8a222cc5316fa27cc57a8445036e0c8c4ec89088edb34946998d3b0ed9173e2e78a448f6b0ec443a8a7c8d97314c5688b2d107606dc36545cf835e173a3d7c71d09f911166298af510761f5c3978a9f088903ee60b80fb13ed1e4659285e510761f5c54f8a748ecb2df43b289f28e8f2df44f989f517261d1a2f9c761123a05f42f9476d98a62df44f98b2d028206dc57285cf01fa1b1a222c0fd088909364fc82a703e6007c0108997149a0932365c6fb0c55192e5be864b13e51a065d48ba701fa193c522440998a6211420487af0d0100de629841518b6305c4fb8c05173200da197c1410eda2cb2018cc0518ce27e4197803087330a7c382865911310bd63d889cf15021c8c17a87e307311a765928412878f314c41d87d7036e2a7c37d869c835b0b0c578417198a62df45cc8b27035a27ca07dcaf510761f5c0db86fb153e0f1c5d48ba701fa03ec522404b93ea115c17389f903e614542de82a701420ebc02586ca829f27dc6298b9518ce305c5be8c0517321e444fa841518b631c44fc89f30eea053c41b81710e811ebe0ab89d9125917163f185c505f50f6e6b68526829f27dc6298c05182e2df45cc83db082a316c63887750816053a3c8cb27110a0f6a3a4cc5316fa105462d8c6718e2305c4fb874913e51dee6298b7d082a316c638849306b21be44f984df083e08f4572475d94561d723b6c83b036e2c023b2c9f517262324572465f89be197c20f44bb897617fa3aec9970e5d1b96326891d0fb910462a684108a272654289859e80631b94018475791fa17722f9cdef0be51d2601b891f14ea08f60b887bc835b262c0d6823c8063305c01889f68e870d7416743db96fa27cc3a18b26836b137c2058748829f314c5be841518b631c44f9814f035e06d438683da829f314c20a8c5b18e2305c5cc89f712621d740a743db8b9e0f6a0a7c14f0f7a1dd23a4c4df083e20dc4988b268e8f23242224743905214043ae81b50b9d00c6133803115451d066298c1713ee1dd4018814e8e5b314c16088c3164e1b963868aa28d93006c00f848e8be716dc231c4630be517ee01b85450dca221407745dd92ba1a844a745bf9bfa1df22a3c5cf0a0115163dd80368967199453a891f120a2a7a11ecc5315461ef411e403798ce31c44fc8a75006e199220ac4930a8d0d965018dfd0d3e17ea1abc54510b1067e416844b084d05761ab815d02b62d1a0aec9fd0a6a28144fc870b0516056c50184dd02ba26ac4cf82e70a76280447e881b0e822a0c52a83b110f226d44dc89250e5a27ec41888fb0fb6256c5638955150a28ec1d2813305fa001429c89fb16c225441668939082905764fe8a030a6a28144fc870b13fe14ec0ae801f1402269c47e8b5314aa0d940cf4385923a1df46f7833d067f38040048e130b7d05764fe8a030a7627fc29a8a0513f21c2c50089a711fa2d4c52a836502ba067e17384dd02b610c4225853913a2183413283fb07ee128429689fb138e011c50986d3070a1e6a0aec535140a27e438589ff140223f429d89a706ca280c52a8a8316a627f417384dd0516056c00d81cb026612540ae83a509e200e451c86c9094612a44fd819f096613740ad84310896274430983f70a5a0cfc3cd85dc82bb14d45028a0111fa280c145815b003604cc27883a50166048c0ae89648e6f1cdc00444139b0614ac2094741940a0ecc40d4737874e37bc23c8e011c2500d61bb80348bc31d84596817d0eee35dc19e8adb0bc11cb650289ab12d614ec0ba46e3896a0d0a090c1210c591b5e43e887b150a224a209c75f082519fe41f8e128bc300244de85e088230cf433f41e1874e00220eecc2b185a07840f381dd08211ae60eb8a89094119ee70c847884bf097c12d44158ee219ec4be441188221054507454d9bfa280c7088e131c1638344238e01095e1532209c17d08251a8e29585ff8ec22b6c22d85fe8bf71ddc2fd45f3867a17ca33fc5bf001119c60e98b8e8ca7362c0d58b1e8c83074c01445e1955a178220dcd770c59104e40f85fe81eb03d41d341d59b2e366420b841b08260752316c5291b1605f429185ff8eee26f42fdc33d155a17ce00485e19c2216fe23c83a688c7))))) (q (q (q (ReplayFast.packedGroup 6 0x280c6d58d1b13f627cc20f819710be076c18d87ff0e860f1c1d889ff0d461a7c2238429084d076e4fd895b1c3227e450184dd1bfa36ac5028a1b03b6206c16789ff0ba20c3c3e986a305d2161436f869f15fe0e0c11342258052324c0e98c530f9a127432587a716fa124c1ac86710ab21de43e48d1b1a4a16bc3bb84250b0e1c1410582870a7214d40ad828305362cf429685330a76319c4fc8dab04490b7e1bc859084c726f47058e0d0d3e2ab449d893513261df42eb833d1546002457a83a70f46153423c4227808e1b4a0edc9f910f6076c27542259c3237ac0be81dd9bd6360c629864b164e37f45028d1b083e08a442f89bd1b160d9455686d10709075e16f8b4a836f31a45be8b93087a098a04dc2a70d26026c4c441af8fc6281427f85cd11ae26ac43a876b065212e451185c50fa222943e7419193f62df44f98ad115462b943408872813b27dc0e9815b18322df441b8b27055a28cc0278b990a7a0644602407d940a269c3b5871316c101564ca83e88053280c4f98535140a280429c88fd013a27ec29d81dd011e27f440087ff14462d4c22587510762184c21481d705b6269c348899500fa079c18d84e3044e35bc2958d831a663864299852d035e36ac6f58c931a362df42498a7d05ce27444fa8b9314e215641fd83b9119200a404f8c1708e2015448f853704e2262427b874f07ca161c29382250b82139c6028981050a0c6436381b6850b16c434f82a905090896500808f0ffe200418d88fd134e2d8440b866f142a0fb44f741dd83ba075e0eb8a010a6a281447e853b0a7214b4299815083af27f429c8a010a6a281447e853b0a5a14cc02141af940614ec23a8535140a28044d389fb0a72089404788010ffe288c3b589fd13e602740eb82db0c5e0ec4348899500fa079c18d844b09c6089c6b78d331c3236ac6f58c931a362df424986ff13ea2e4c46480290a6e13dc2128559182e11c4325827107ca161c5438527035e382c706847b07d906be0db81af148a37f434e41b793f62814500808f1002269c3ff8a230c5e089c6b78d1b16fa124c29b84f7084a161c2938d33150e1dac4fe89f3013a38646f583f313e6130c5928491036e202c39887070b8e25a21f9cdfd0825089611281d687232c942f042258ab227da0eec55913ed075e29a84750a7214cc296853b02a214d429c853b08ea14cc296804313f9054650289f914022a0c6fe8a03134e1c2c3b58c931a3619545be849318ce148421289b9136a265448d83b113e602744fd895f1c3236ac6f5808f063620044fe8d33044e2744492844b05ce35bc1fd83f709c6001c3ad852702a22d4420a853700760f945438b25082603fc44a87b707e5054650089f90e0e28144d3891b07621c2c3b589f51726174c112404393ee28144fc8a011506280c4d3870b0ed6265448d83b113e602744fd895b1c3236ac64989d1124a112c17384dd03ba0ffc0eb8a710146054402782ad08ce05a402141519a3627e432a8b7d0926319c290842513ee3064338853700760f942c38a0514022a0c6fe89b913f627cc4af8deb13ea2e4c32588c91652260c69285af0e0a05442098895072221320a8c49313ee3064338853700760f9468d8d250b5e319c4fc84c30a4a35bc0a8843b1809189e50182e709ba13c22f4c2a50c4d174e4fd89f30b0a1bbc18785b287e727e438585c70c6e174c3ac87fb0bd20ffc3fb43ed93fa0b9c1cd899500fa112c59f886d026a0e92113ca0115f219bc475422593e623245028a01134e27ec40087ff14461a444ca862f13fa02744af8deb1a362df424989f918ce1954383882f09aa26e42908581044a089c1f98dfd084a35bc27383ff180a12fc21e853704e20fb44c185870986149c2098391100a230a34bc9f7027a14543ee458193f6235c502891b058621a4475409d9402269c4fd89ff0fea173446b8af910f219bc54285810139193e34b8b2c871f24043bf40fd96fa10544f986cf16522ea45d380fd0c9e24c2131cc7104c503fe4fa869f091e0a7407f838e909b1d6453447418f262d04383884c8d771aec40089488e2f1e8c56e45e38a562b6a2dcc52b0ec1086e4fd88d70fb6256c10d85b90dbd16b62d689fe879f08c41e985e3079d1c363ba870d0e81199643389f689672e544fa8c5316fa27cc25986650e2e29d23f6cb2d03561fb2434ca851411219e0e780470385217e4fa8d1b140227cc6bb8d791ade11142cd8c0490b329fc117449d93e627d44648b9316fa316c320849c909f301421e8c530bf62b82426c2b912291f8600c87e09097036c45f459b93f6166c33682c315091f864fc80210fc2292457748378c96182a419c9f9054a07cc358426b8fae09ac1c341f783ee27e238bc91f02ae2c42384c9f90a2a1f821f7c48107dd173e4fc82fb0e2e1a1438441419a66346c2a38d251a762e546298b7d0282173c07e8500904327f44fa89531041173e6298b7d097e316c6388d1b13f627f44f9841f165a14040db85ce8be70a1c0ad81a0863311042f9404d93fa1374026831901ad209e3d789f8849f14540f982a5027a095412746d58daa27f2321c15b060601343214819885e2c823f8caf506611ef657a87bc8fdb314c59688970fae2c6c2b447dd8702071a222cb931a6627f41338444883f34cc2b68849028108f66298b95065a316c6338c7113f2) (q (ReplayFast.packedGroup 6 0xf946998a8713f6280450288fd12b6136c6f587db134a27cc46b8777084a161c62d8c6713f2305c4fb8e1914060b9c2258d831bfa36ac40d8175011e05ec43c8877084e200410a81ad09de223c39e8467180a00dc52a87f7144a2cfc1cc83e900ce0efc08c80df091e079c6b6812083b7214c29d84628393111457a8b4d10520d320d6c69b0a3d027629d8deb1926346c5be84930052314c3bb842506b2127413883e50b0e27cc4fa88c9172627ec500895b0a6a281447e8e1914060b9c2258dfd1b560a1c04e85430ab214544fb8c1702f6192c2fd8d331a4a2a1c38281c913fe35bc2b9839b13a22e0c43684c30a6614b41fd8b3f08260a145598a26813b37ac6498d1b16fa124c0148c530eee10941ac849d04e20f942c38a010a6a281470c844b1b0637f45018dab13f627e46338c71013a023c6998a87032e27fc6b7839b0a56149c3c886130a6614b43b0881f082610a40be89bd1c16383442385b1155a12bc562877d069a06b204ec02918a612746338c7113f237ac6498d1b16fa124c3bb842506b209c41f285870a6a38645018dab050e27dc60c809d02b6074c2b682830a6614b4692829b0b5e1c14105817d03b907266f58dab16fa124c6298359093a09c41f28b9313e627d446489f7182e192c2fd8d1b13f628145008d33150e1ddc21285871a4a1c14105817d1a76256c47e8e191bfa280c4d288fb09b620c40ed8a05134a27ec4fb808f1a6634ec47e817b13e627d44648b9312b6386450182e708962df440d8581042a1cf459f81c883b731a4365876504522a8c4de8aad0efa0cf400483a708f238447098e0b1c0212bc6f7834d0fe106b653a833d1a4a002469d83a7165a11e4537867e832f346c5be849306b2127413883e513f628140478d33150e27d44f987e30ffe13bc47e817b18e237ac3bb84250b0e23245c9895b1c32280c173844b1b0637f46d589a51036136c2cd81ad028e295410a8c050fee019c309873d151e14041df8b3f0bf6107c6b6848f1a4a0e640cb841a80a314ec02841c591fa27ec4d285c911f620c410d4055940a269443a88a70a81014668d802913e614e44fd8535140a28040ed808f1a66324c5be849318a60d646d58dfd1c32015440087ff01f6156420a86f907ca2a1c3bb84250b0e316c18d895b11fa280c6f5823908a61794341873d12e225b412c8b9500a20894110822b10fa07143b587bf0a0a0b3c24689a1133a35bc3748c690eba153c293848f18e22b9459282df0d4508960148a010a6a28144f9853911fa280c4fd895b1a3636ac6fe81db1c32015404788010ffe03ec69985590472179439e831b08a609640288b950a5a14cc25b8deb182e0a1c6498b7d16c208944ff809b05c60db406d89dd046a060c0bc885d180a30ac634824d1732123c3e142df883e35da12cca050a7223f44ad85e50e7a14b42998453011e1ffc400831b050e17ac2d9822501fe27fc04d82e306da0d8c06d832a847337ac68d8c9316fa124c0148c5306b2105437c83e5150e1ddc212858718b6305c2a18dfd050e280429a89fb13e627d45c9864b119217ac2d985fb068234941cc8d3b01fe31a43658765032e2a8c11289ff1ade15cc6bb85b90d46178c0be8847137a0d345568af50efa1e8c208422592b6281447e84db052e2d5207fca0511fa13bc4dd87b70bb60f1c342885d0ea627fc12c823481f7280450288fd192627e427782cf0ed6266c43e84eb13fe35bc1a084fd10ba27d448b87cd1bd638343a440559406076c64980290a6a01542a185590a2a059c6f58d1b13f62814500808f1a662df42498c5306b2105437c83e5150e1ddc212858718b6305c3ff831b12b623f470c8a0305ce112c6fe8dab13e627d45c9864b119217ac2d985fb068234941cc873d1a76082c59f817d039231a4365876504522a8c4de8aad0efa0cf400483a708f238447098aff1c0206ac3de40559bd614d450289fb005228040ed808f0ffe20044fc84ef13e6112c18d84e311fa386450182e71bfa36ac6498d1b044e1f3402a82210bd608e449e881b0d1e0e6c04b8d6f0fee14cc296874907ee03fa02acd1b13f62814500808f1a662df42498c5306b2105437c83e5150e1ddc21285870ffe20044fc84ef13e6112c18d84e312b623f470c8a0305ce360c6fe8dab16c20d0418f868510ba1a6c39e8467006e0cbc59f836d0b060e641cb80fb0c46188406f80550c3903ee07d82250c59059e25b8a7d02ce20720e4cdfd140636ac5028d1b10ba1a6c0e48229137a2ab43be833d00120e9c23c8e111c1a123c48b81751249089e63389f913f62814500808f1a6627cc18d84e30ffe256c47e8e1914060b9c6fe8d1b16fa124c6298777084a0d644fa8b93093a23242f585b304e231c41a0885d0d360f9439e8c050b0e2a1c59f836d151e1404427841f1a4a0e64114820b137a116c556877d067a00241d384791c2208967068aff1232161416f41db93e600a41438c931a362df42498c530eee10941ac853513ee30640ad81d30f9a1564338864b050627d424e87790a7614e4299852d0f921e9c59e82ab053617b42f585871a4a16bc382822518ce314c3258b271a3627cc4fc8a05140227ec20f81971a6638646fe8a031b5637ac0ed885f11ae27fc6b785b90bc61a8c0be826283b737ac5028a010f7238646338c530c962c9c4fc89f51bfa) (ReplayFast.packedGroup 6 0x18a416584f881b3159406c419193f20b6c2d3407f8a72025c29a8a05140223f401489cf13f61acc341897112da256c35d808f0ffe13ec4fe88e50636280c4f9821503221dac2cb899d0366114c0e4809d03061eac39f817107260a1c18f868507ce08d451e852d0a660a044c2807f11b6066c4fe856505b1066e2e784c10ec60c7445488a30335072629c8535140a27ec0148a01012e27f44f989cf11fa256c35d808f0ffe13ec3b581b308a6064435988e50636280c4fc82e70a2a02840e4419b833628420d9c99d11fa273c359868312e225b44ad86bb011e1ffc27d89f50bde1ec44778a61079a1e5c3fc88e3064a1b842ea82f710460c2c3348b60812f025c4fe4157937a11dc0ea409793ee27ec29c8a0112b614d450288fd0052273c4f981570e3606cc027809713fe235c4d287db034a170c501849908cd07566f581de812f280404b85390052055c5b781b30a6a281438d89fb12b623f44e78a0313ee056c156804f08960b9c2338ab708e61e0c1c441b3940600a44f985350a7228040ab809713ea27ec502874d11922df45c98ae11a3634942498c5306b227dc60c86710df2316c32581d30f9216bc3bb874f0b0e1c1410581b318ce056c6028d831b56273c70c88d31bd605f46998d3b0fda08a44de81df14de01e440d41b3940a27dc0ad89cf050e27ec0d98a0505b615cc50188d30f3e152417e41b393fe206c50188d300f1025e29a8a050052055c38d89f713f614e450088fd139e256c35d89f30e320e4c5188191099612642458a151176025c5a88a02812f1c6c4e789bb13c627dc4fa87ad050e056c0ea81b30f8207dc09f866504da025a0d9c1b313d507564fa87ad0bde001454a844b0ed9055e4fb81570cce280a0abc1d502ae112c6c18d1b16fa124c629877706b227dc60c86710df21d3c62d86030b0e31a463889f90a8627ec29c8535140a280447e8029139e256c35d8e1913e6192c30587751a4a16bc382820b044a076c0ab89f713f20a940ad86971405076e4ff8d6d11ae26943ed81a50a26051c2e184cb06f6285415286b10e5e2cb41148d771b16112c4fb8dab02b614cc296854905d62b9c247889f123a37ec0ed41d593f614e429a8a05140223f401489cf12b61aec27d87870571055e4fc8157037e280a0abc9f713f200a468d8b7d0926314c3bb8359183219c437c874f18b6180c2c38a010a6a281429c89cf11fa055c3b589a51ade149c2cb89f3032231a4638854313f6192c30587751a4a130c2b286e90a6614b43978225165a35dc4fb815b1b5638645028a031bfa234c44f854903a2075424781dc844b34ec69941578a6a00a45008539140a273c4fd88fd12b61aec27d8787057104065be89f30f92137c48f8157020108866c189ff0a56207c3af89bd08ee37f4501841303be382c70688470c9e29ba10dc89503521cb210cc9f5112a230c1fe86390ae908564d089631225077e6f785b70b7e0cf46fe833e832327ec50289ff11ae21d40c887db134a170c4ad87bf0d5a1c844528a8515d21bd20eecdeb0975072659f8a2b07e9071655f86328307281447e8182832327fc4d2865a83071a6c36b809c81ff37f45018e191a36082c6c18a0513f637ac2cd817d13fe35bc29584c3103e104c4de8e0b1c1a211c55684af069a1df4596833d14de1cda07dcc1713ee346c4fd8d330391026e41d87d7070e09ac283809793ba08c409481de805327f429c802880a30b9c59f40299bd601446b78c931a362df4249802918a61ddc212835901fe1f3420a86f907ca161c29389fb0a6a281450089f71a662a1c62d8c1708a627fc4ad88fd1c32025c6fe8a031b560a1c07d84b70bca15cc04d853b0a6614b439e831305c62cfc1b6841701b627740958179030630ac6028b990f4e349469d8171049a1cbc247839081f727ec29a8a050052280407f87cd13ee386404b8dfd1b56346c07d4171940a023c40088fd013a217427540fb8a76023c40087ff01f503fe0288d6f1926346c5be84930052314c3bb842506b2127413883e50b0e149c4f989f511922e4c4ff8e19012e37f46d58287140214d44fd8deb02e2150c2ac857313ee305c32585fb1a4a130c2dc817d032227d44f989fb0fc6280429a8a050a76023c04e87ff01fd064663481910eca35dc55185e3137a2ab43be833d0a761a8c0048847074e34cc1a6847915ea1e8c2a6417193ea025c5008535140a27ec4f989f902e21f8c3d784eb0a7602720b8c02918a612746338c7113f237ac0288d6f1926346c5be84930eee10941ac827107ca161c29389ff140214d470c80971bfa280c6d5828713ee30640ad8837050615b4157829b098616e40be853b0a5a34cc20f8d770bc6098c35140ff90fa13ac1a080fe813b256c50288fd011e1ffc0b84051812e01444fd8a010fb614d450289a510ea27cc46b895b11fa136c41881c510021ffc3ef853f1142086424d40978a72280c0148c931a362df42498c530eee10941ac8a010a6a02743e68167082a319c37c8c5b18e20f942c381dd1ade149c6998deb13fe35bc3e689f7050e324c68d89fb150e1e4429d844b14060e6c04b895b140a23f470c8dfd1b56023c20986131c16383424785330a5a10a42528045053a119c559828283b726f423b81da83bb00a429a809d0f9a280c0b38c930a76048668d8b7d0926314c1ac84150df2))) (q (ReplayFast.packedGroup 6 0x27dc41c404396fa124c4fb8c190ce214dc27b8c93018234742128b930c9627cc4fa88c9057609c41f28587024235b42938a0513fe26ac6fe8a03000e28046f588fd0ea2051c1d98a551b56301402181d31302349410585af0bf2163c07f89f702b636ac6fe8a0309ba0c0c2258861124a109c09b84330a7238640148e0b1c1a16c424784ab012d03fe69885391c3200a44b080fe8243001c30689fc82030bb41668770818303044fe40ff99262df424989f7183219c429b8c0517322ca413883e51b06001c5c980431302349c0678a8b01f708a46bb80f5961a055a060c9f71406281400382e709ba03040ff8aa70e261c543858a8513f2145409e82a50d12280455a824309e2215423a815b0f96027c33284ad138a1ccc4f78a1b102620543e987250e4e0a8c30840c1940227dc50184dd05ce281400388fd0ea20ec4181844b06da0ce42134007800e27f2021c9f703a630646028c930ab22c52014cd8306cd001e003827f000e07cc0038a590a76010c29c852d0a6628140148a0111fa0542021c00704fe001c0f98539000e296429d852d0a6628140148a0111fa010a04bc79b142501fe6c1852b103d00c60e987a6805300a413f80068053280c014800703f207ec4fe882d00622d440f981fd140214e429d85330a5a324c5be81211a3634cc2498c5306b207e40fd89fd105a2d4420a86f907ca2a1c3bb84250b0e07cc6338c5b18e207f470c844b1b5627fc6b7839b0f22149c21384291bd627fc6fe8d1b13f6104c11085b11a762b1458540319402001c0fe8a050a7227ec03f853b1c3227cc01489fd089607e40fd882d09c634cc0f98c6713f22df42498c530eee346c64984251b56360c1ac89f5172600c468d8d3319262df42498c5306b227cc4fa88c91726190437c83e5150e1ddc2128587000e07cc6338c5b18e207e4014804d072e27ec0fe8a0500fe280429c853b011e27f44e5844b13f236ac0cb8dfd13f227d43db80291402135470c89f313fe35bc3c885271bd6104c113885b043100c624e876504e231c42b6841f07ca34942c38a870e0a08a4105815714de0cc43ed82c3035a301401880fa80ff280c4fb8029000e07e40fd89fd105a2d440e98c9316fa124c6298359183219c437c83e503e6319c62d8c7113e6208441b856d1a361ddc21285871a662a1c1cc820b1a4a34ec20f82290a7238640fe853b13f236ac50081570662111407f8c048053001c13f8028809728140e2868e805327f46d58029000e07f450281f313f226ec6338b7d0926314c3bb8d1b1926109450081ff13f627cc47e895b0a7614e4447868f0ed6166470c818313fe35bc43d887d134226744008d33180a0d045b08b07097e37f40b884fd12da25c462d8917172a08f42a381410a9e31c46f58e0d0602161c54381e307321da2014c53b13fa001c0fd81f9105a00a45018b5113ed00a629c800716fa124c62987771a36324c212835913ee306433886f907ca161c0ff81f313f207f45028a01133635bc29389bb11fa1a3c43e8ad910f627fc4fd895b1b56319c62d8c710c96182c2b684c30b72012c15886d709ae14c4699841f1bfa04fc6bb85e302ae1c5c0ad8665005237ac351404b96fa124c62987771a36324c212835913ee306433886f907ca161c00381ff03e627e40fe8a051402266c6b7852713fe319c62d8c710c96182c2b684c30b72349456c8dab180a074c1338ad31aee178c222871702ad00a657f848f0356102c555400793e600a40038535140a14e44e789fb00fe000c4fb86b300961d04500404b940627f44f98a05000627dc4d1804a80ff001c29a80290c362802003c9fb0a7214d45028a0111fa00a44e7895b0d762df42498c530eee0d6470c8d1b13e636ac04b808f0d66280c6fe831b0ffe23944fe8d3309f601fc6c1844b05ce119c1b68b3f01822d4460b841518b61be43a780f51a362df42498c530eee0d644fd8535140a14e45008029139e025c047831b140601fc0608b51082a1be43a78c5b182e23f44ad86b311ca27f422582e7167e119c34189710d761ffc27d8d331b5627cc10a8e190dfe0e6c29589f918ce1eac63882750c2614b4299819113a627441f887f701be034c2868a550fd61a145ca8ba7133a13b43bd891f000e23142c3814f1a4a34ec596888f033503d64ff8d6d11ae26943ed87bf028e143c2e187b5128624941f489f918ce16b408c848f01be034c53f81ad18e229144988a9f172a2e9c2968533050209d4602814f0eb604042b48deb0a4e03d20cdca871b0635bc29381e30416207c537815683230ef41dd8a5a818314d450280290a72273c04b8a0111fa27ec4ad86b311ca27f403f844b011e0c6c50182e7167e0db434182c512da1aec3ff84fb13e608544fa85ef0f6223bc3c7819b005214e404b86b313f614d45028a0111fa273c4ad86bb011e1ffc27d89fd11ca01fc225831b14060b9c59f839b0c2609ec0c880c10b3e0efc3fb40c19a3614e429a8a0513f600a450080971a66314c5be89f313ea23245c982f5180a03bc24983590bde273c47e895b0d76023c3ff84fb11de030437c8a8f13fa01fc50186b311ca112c18d82e7167e1ec413d819101b2319c0da8a870eee1d3c2c3839b0d060b1442d82191bfa36ac70c8d6f0a4e078c6f58412833727fc4d2859f028e143c13d886107d2046405185a709d2) (q (ReplayFast.packedGroup 6 0x19ac4d2850f089e38646fe8b7d13e6003c01387ab0e362dbc0d28dab0c1a29f438783e91ada319c024803b0052113c00389f30ee6037c0164029972a00fc602802d1732034c5d38028807f1c6c3d587ef0d36245201dc7930be2039201bc00d089e281429c88fd0082269470c80031b06280c0038b7d092627cc64989fd1a6620e432c82e70606003c60b8415004e14dc6d5860d1ada00ec629816718b61be40178c670a7614b429983e50eb631c440d81750a4e21e443b870f0682012468e8a87164a14a401b868712ba177426c803f140a010429c881b10ee000c43c8341000e27f41818a0305ce003449488fd13e625742ee84d90e7a25b44b8837f144a2a7c1ba8a75081a024a01fc73d12da25c42598a25160634941ba8d770452103407a40378926105429b8c530df20f946998d1d150e319c60b8d83180a00dc5cc809e8077280c00689fd05ce001c00780270a72000c3838a050e1601043068d6d1b562df42498839082a14dc60b86591a66324c22788fd134a38646c18dfd02ce00ec05683e50eb6149c29d87df03ca05d404b8a5510f21ad438783e9180a2d845cc8d1d150e2c94294802d01be2e5407e89831bd60212016c9fd05ce038c1828333005900c643c8b2a804f113c4fc80a1054e080c4ba400d93fa112c50182e713e6000c4fa8a050a72003447e89cf000e1acc3358041134a143c3d885ef050e00c44fc81f3050209ec529855d0eaa11fc1b5836d00a6285425885dd0aa20adc01385b50b4e2bb43144031801a27f42258a0305ce001c32c8d3316fa124c5c989f313ea232409085370006281429c89a318a61be447e89cf0d6619ac02089a50a1e13dc70c8d831bfa1d345b78c051b561834387892510c22a3c0778d6d0856012468e874f0eb6149c5b98c170052319c2a184df150e2c942948deb010a00fc6158c2d03d6079c0f88407125d00a6699800713fa19645be8493024214dc62986f909ee34743a7875b0a4e30140778d830a0206d45438b250a521c346f58084801b324c5be8493172627cc4fa88c9024214dc0188c530df20f940178c5b0a7614e40208e191b0637f4003800d13f231a42a1855918e229d44fe87650b9618345518d6d1a4e149c2d786e70a52225c6d58deb0051024e50289fd1c32360c00389f305861a6c6d5860d16c235b468e8b031a4a03ea006c03119262df42498b9313e627d446481210a6e314c37c83e5005e316c502853b0a7223f402089a51c32000c6fe8a03000e0b0c40d81751b5621dc1a0866b13fa34cc0c282e7089618343878d6d0a4e00344fe844b05ce0a1c0d888bf0126056c19a8337094e068c4ca812915e5003660b864b009234740068a87041637ac042409f960634941148d77013e055a024c95b06721cf41b6403193fa324c5be8b9313e627d446481210926280c00180410a7201240e083e50bce00c407f818507b500c64f98a030006010429c804913f234cc29d8c9313ea23245c98e191b0637f40038b7d0ab2305c20a86cf0c960d5c3018031151618346b684410a5236ac06741218c82105207fc60d000d033e6b68a05134a37ac06780859a3a2c0c69280288093112c1738a050a7627d447e89a50f6e0b0c40d81750e161c1c2dd887714aa07942d98048805302143648028819f1f6c46b85c30b9a23f44d287db12b61f8c56385f6813f362c19884091239024e0dd885080930fa41a08593014618ec314863d0cc6253c10e896d09f1010e09a84f10b5212a4154404193fa27fc3068006806331a463889f9092229d40068b4f107a0982006cc5313e627d44648b9316fa17ea001c0071406000c4fb8838800700c450289cf1bd627dc0188003140201044f989f5119230643258b9316fa124c338853718a61be462d84f71b0637f4003800d13ee280c502800713e6010c4fc82a503e614e428a8b7906aa0c6c50a8048801b30145898ae103a61f2423085cb012627e46348b751a4e16bc38285391c3203fc0038a0313ee00c4001809313f20a940f985391c322df42498c190ce214dc62986f918b6192c0e987c9172627cc4fa88c915c230146348b751a4e16bc27b84610b961c14300809f049e04f40ad8dfd019e36ac0148e0b091e003452782e508f60c2207fcd6d0dce14a407f8d270f3103fe6d58084812700c450189f71402281402089a5000e23f42878b1316de27f4173892516ed010e502871b113a0b0c0d286a6808300c450289cf13ee00c40018093000e280c02189fc801b056c5b1812705f201040064093940a27dc0188a0111fa27d4501800713e61aa43a6895d13f2145415281f301262de439e831b0091024e4fc89f7054a280c09e8515048a12f40b7403193ee280c0188007107102166c182291aee00a40ab8d8b108e2cc2021c9ff085e0acc1438b1305ce1374181844b0c8605dc1fe808513a60e74049806505f220ac330403193ee37ac018855913f100c64fe8a0305ce281429d8c9316fa124c4fb8c190ce214dc0218c530df20f940178c5b0c9600c42e58a011b0637f400385390606112c70c88fd024226940ba8dab0c1a1c3c6b685271a6622fc5458441067214a468e8b031a4a08a46bb802902ae362c07f4121800e18344ff40ff9c1638344238b32818327fc1cd83d0808714ec0218a050e1627e42ac89f6812f281447e83b30ea1010e00380431406) (ReplayFast.packedGroup 6 0x1d4428a81ff0085003e04b818d0a7614d44fc89fb13fa0c0c01c828b140a10d450185330a5a280447e87510a2a07fc173844b01e2010c3cf81ef0132044429a8a0501f614ec35688fd12160c0c14584350072022c4d5815d13ee003c45388b5115e00dc00686eb0f4216cc468860512da0b143d48634822326fc20180750532120a021c44b14060b9c4fd83030a6614b429d8043096203fa021ca0301e227e4366837f167e010c17e40ff868e27e423f813501f209e407f409793f227ec4fe8303031a025c0c6853502ba27dc0a0813a812f27d4153828b0a6a28144d5853b140205dc04b811105ae07fc55e8187050504ee4fc89fb13fa0c0c1458535140a06344d58435140614cc29685390a7605744fb8a0102ee025c47e875712ba0b5c3ea81ff1446145450a8965157a0b84186818706e60a0c14c84a505ce25ac278813b072d06364fe89ff0c1a27ea0c1c60d13f505de50086730ded05060bb8a04819f0e9c0a080ce82ef1c444e787e710de29e20b8c7b9158e0bea0b7c1ef0ce903be59280ee82cf0b24044416385ae0a32084c28b094a2b5c14c825103d204220abcd6d098621246b689ff103e148c329855481df03bc58f85e301f9054608d8b9c829f2e4c2fa414b9b0614ac586414795b61e542a94041923e2e4c4fa8b270f1a01020a0cdeb107d002e1e2800a826f1eec303856c826320ec3eb8a9e822f256c2c5894e801b00344ff410d903e03f207fc25f049503f60be89bd018900c60188a04812b1d9c31f407d80fa290404a40c5955a168c04f80c503c103ee4e48959043903d604c840f137d03c64fe84cf06ea0db2001c535000503be295807c81cb121432f40e3892619c420a40d38bea004c31240cf9c2619ea062ce110cf502b669385ae813f386419e40958bbe14a2049c5270a51021614f876080fb177c3b040558d7227da01bc8ed006d01262f489f88083182c572403f8da627f201dc53b09e900b60c981a680530d0c25a82e0801b1f541504003940a00344e78002804f30ac61681eb0b55003e502899d13661a2a001c02913e628140018a01004e003c4ff88750d5a00343df87210e4626944ff88af114e22d419d85950a15003e5018a0500060034500802713fe269443a81170d66001c47e866b0f7e07fc49489fd08a627e428d8a2b0f02003c153802d08fe2854264825d027e183a014c027001a28040018a0513fe21d451889f91406269400388fd0f7e146c0ff89f713fa137418189f9027a2d2415281cf03a2072c1258ab50a6614b412b844708bd009e4fe860d000d003629d800c801f0064126400d93fa001c1818027140a00a450089a516fa124c629877706b2000c43a8c931406206c47e810d13f231a40ec851b07ca1184006845314560a9c2ad85391c3206fc01d8c050ab2179425f8c170a5a14cc62d8b9918e215142e5800f1ada149c69989291516117c0428a150d062c0c0038deb0bb1003e25b8163001e114c1f7403b860625743508a2712521b52006cc930052314c0138a010006281443a881b13f2150c634855913ee305c3b28aa30a720034602803b0c1a001a01dc0030c9a2df42498c5306b228045028875103607641f289f90a8631a45c989f313ea23240908c5b18e229d469385af0eee11842e587051ada1b9c70c87bf1bfa37ac01d8d1d040235dc6d58adb0ec227e42a18c691402314c2ff815705821d1c48e403b91fa269443a800713e6235c04788310db21f6c3f188110ffe0a5c29f88a1117225a2006c0070052000c0138a05140221d429c8e1919262df42498c5306b2206c0ec83e513f2150c6348b9313e627d4464812118b631c453a85590eca2a8c69385af0eee11842e587050c9a00ec5028029140223f4013800310ea206c4fc855913ee1a84501895d144e001c2b2800c807735b437387610ede35dc56d803b04461e8c23484771b561b9201dca0510ea1ab446b87db00a900a60148a00806f21fc376402993fa2814001802710ea26ac501802913f2001c47e851b0f7e1c540ff86ad13e6173418180370076114c1538539001e01f429685330126114c18189f9085e1ecc1f783b502760b841238ab506ee0dc44bd825a8077001c32c8c9316fa124c0018a05004e21d40148b9313e627d446481210bce23f44d587bf006e06bc68e81c107ca161c48587150d5a26dc4d98d33150e0a7c6d5864d1bfa37ac01d85391c32010460281b71a4a34ec01f8d6d13c20e4442385790091024e4fc82a70142229c101839713ce109a042ce0b1c1a123c2558095156a22f424384891449012645788b5114e147419d87d50b65010647e89f309b21e74339895d0bba11944b68213040e067201dcdeb000e19646498b7d0926000c502802710ea00a45c989f313ea232409085e711fa26ac3df8037035e34740e083e50b0e242c38a86ad1a662a1c14f8dab0b9a19346fe803b180a14e40db8e190b32349469d803f1ada0e447068911114e1bb201fc60d000d00ee339895d0afe119201bc303140a280c4fc851b03fe27dc152813d09ba056c412853302622ad45a4820914e6031423f81d1031e063407882dd0296277c1a7402d932e24fa014ca0513761c2c0254027800e27f430689fe801b27f418182e708961e7c59f845e800728045018007001a000c0208539006e20e460b89fd05ce281447e89cf0d66)))) (q (q (ReplayFast.packedGroup 6 0x1e6306800680bf02ac053822c80a70034001404d815e03fa021c85712b6257451c8096806327ec68e865900221d6a016c3c501a61be41f28c9316f230140e980e4804b360c049807f08b614ac01889bd04360024021814a8047280429d89fd0896060c001802313ee05ec01284e113fd00964ca89bb140627f4173844b1552280429d80030a6a060c01189f702f614e4086806707d21fdc0068c53004a2e4c00983590bea1be460b84f71a66360c6fe81a5134a1efc6d5896b023a109c041887913f6346c6b684390a66187c5b087db0e9e285434d802d167e0db4602848f0e6604641348b3709e2079c24282410cbe319c0c28a87164e078c3ba809302ae26f423b8deb0189008e29c89bb140601344fe84dd0006280429d844b03060b9c29a8aa9132a04343fb806700be257404889951376280c4fe82e708962aa4500853b021a019c02684dd0006003414481830036008c09983a5028202cc05c805306060c4c4fd882b0245014e0298079001a0a2413e89dc80f327fc47d808a80a726544dd8aa9140214ec08689fd0036008c0a080b70896280c17387f7029202e4251813300be22fc2a5814300a601e40e38a0112ba265450189bb13fa0b9c2258aa90a7604341f480a300060a2401289f5030614d43db869b0b3224bc15e810f0c52084c08e80f913fd0246561804513f60c6c189816d013e05cc59789ff0a5a14cc14d83f707f61284507804713b5022e4b589fa80f30a6c497405f932a26ec50189fd05ce112c5548a010a760434033804d09ba000c00682890306017c00d80230266125458983a5028227ec47d813503f6024406e405f82b626544dd8a0313fa0b9c2258aa9140214ec08680670fee13740c1804502f6030c00189bb140601344fe82e708962aa4500853b021a1fdc4ca806709ba01141898ac313f6056c1f48535027220b402f807902b60a240a9811910820bf401980ed0116034203cc03f008e06e42508b2f00f227fa061c6270cca0d22045c43113fd011645f8b3f130d009629d8a0313760094022899513fa0b9c225808b07d2037c06b8a15072a2d444fb8003030614d455480c30d061ad435780dd01f2280206ec11d13fd030e4fe80250116000c55889fa811714ec1cd89ff030605d44d28a0080ef2c7c4de8d8b08ee24740044025932a26ec50189fd05ce06340c18077004a14ec0bd8a0080ef27f450182e701e214ec0bd8a00808b26544dd89fd0306030c03b80250a7605ec500402593fa280c173818d105a27dc26e804f0d8604e4278804506be00940e1404593fa112c1a48351008a00fa03bc9fd0006022c50189fd05ce280422589a50a7601dc59f89a5018627f42258a0305ce14d45548077021a03744dd89950f7e0ec449240dd944a261c3fb408b823a27fa03bca151376280c5a889f700ee030c00189fd0896060c1738535132a05d448d87f700ce020c34184b113f6186430a40838d6a1abc475808a80ef030c4ca89bb140627f4173818d0006112c0c184d3062e0e545128583167e271417987c7093e27fc08d8b8502ee0bf41cb80dd00ee020c1f5853b02ea165c4d5859c818726544dd8a0313fa0b9c0c680c309a6220418b85831389030e29d8995140626ec4fe82e7031a03c407e8dab018503f64fe89bb0896280c1738aa90b7a043450040f193fa280c4fb84dd026627b424a84f1004a09ba061cb950026319c0788023003e006c191800313fa26ec225818314060b9c69985351b0637f4554899502422dfc0068c53153e0a241ac8b87140237ac086848f02f62d442fa87fd09be11840c28191011e03f440085a50c2629d44ff80c3192603e414088d302521a6c0544121972a004c63380f10046006c0018865024214dc3bc800d18a62a7c3fe84df08c20614001886502421ff400f801b0646060c69989fd0a6a26ec6c18dfd14062aa45008deb021a123c0bd8b5115ca1dd407e896b13f506464b589fa831f2c9401840fd811e16945588d6d1a3611040ab809301f906361d78a1c830f2a1c3c88030830723f4500417793fa27d422b838b11be0bf20b8c1f316b9033e19681bc813f23f43df81a510f2224a004c8530efa027c067800882bb130c0184141940624945ac8626827700cc0e785f2826b280447e8129162612bc05c89fb024723ec4ee89fe81db03b42f98a0110ae1bca088c021003a37ac24780c4821b0e6c1e04103801a07e41fc40a98246068405484f081ff02d411640fb8642041408140e5966e039207cc8eb0f7d03de149885714721f1207ac9cf0f7d01e629d8a0100f2206a078c52109ee1954629835881d72acc50d409793f60d1c23f812901f203dc11b40318fe60432004c53b0011003629a85390a7605744fb800d012e2814500895b011e23f43ed88010ffe00c40b8409793fa112c0068535140a14e429d815d13ee27fc218839b0c26023c500408b89c227fa021cb23012a2bdc58f400d8a6a14ec4fd8435031a27f4007800d10362802007c3b10e1d00360ae89f7001e1ad44fc89fd051627ec21a818d0072022c29a8a051356280c29d8a0111fa1ab43a8851514461f54225800d114e1834044400d8306003407a8535140a280447e86a103fe27ec1818a030a6614b402188570e52275a021c0ff13f5003e00789fd13f203ac04b853b0a6a27ec01c828b140a10d45018a0111fa) (q (ReplayFast.packedGroup 6 0x269450c800d18a60f1400581d313ee20f44148555185a30ac37e8701169a2d3c40d86ad13f231a40ec89950a8600dc40788d710121ffc40088d5119e346c4fe8d3316fe35243f484e50e9e1d6c0718c931bfa360c43687fd07ca35b453a87f31092055c03b4037805214d40138437013e0c6c50288fd169a30ac4fd8039006e00a429a881b13f2027c50288fd134a00340e989f7128201040108a070df61f6453f40419432003462983c5005214d429c881b03b2074c4fb86b319260f9468e89f90a8631a42f28b9301a61ff453a856f13f600442c38829169a27d408382870d6e37ac50288fd016e14b42998283185a1b6c36e8039013e009c6d5843706360b0441e8555185607c439781e70c8e19d4002818b00960184020800513ea17f405e857d152a038411b845904ae280c20081d680832dfc2ab80411ada2a8c0488095010a2b6c0be89bd1bfa0442030c039086e0a1c06480d10bfa021c54a8d6d1b0637f40c7403780d6074c4fb89fb007200a429a881b13f2009c21b809f0636281447e80b7134a00341438b4d169e30ac010808113e2281c37d806101a218240c587d900d22af416483cb006d01ae0f3867509620dfa025c6450c6e0322013c9fd013e0c6c29c8535140a23f401481d313ee2d34615804b076221e443b8875068214cc296896b089627ec132895b085a2c64501802705ce14341a8836c8097027c29a8029140a23f44d2800d03a627dc414883d169a2d3c6168c2b10361efc35689f9132a012c3ff87db12b6200453f8a070c8e0a3443686d9093614fc450404b805214d404f831b140a23f44d281d313ee27ec01c843500d627ec6168c2b00420dc4025864702c60b82035c0290a6a206c4fc809f0636281447e80b7134a00340e989f7050e2d345a78c2b03ce1bec0308a070256062c03583cb1579027e29a80290a72281447e80b7134a00340e989f7050e2d345a78c2b011e16644fd84cd147210d44fe834502f6003c04f8535140a074c4fb8539011e27ec21a88fd0b32256451c84cd005202dc4d2800d050e30b461586fd0e022d345a7834502f6003c16b81130cea05bc40d86ad0df6020446889f9132a0344272886d02ce01a204fc2d7022619d440d88b30df627e4068806100d20f2c164890e80d301bc03482370b2e21aa035ca010fb22bf43784063941a04541b040298a7200a4001806b1406018c4ff8003010e2d3c5a684a100d6027c50281d313ee2804047831b0139018e4fd8039169e27fc5a684a1010e0a1c1cd80c101a2297c284850700c60414395844d004d027608e89fc80d727fc2188002805327fc1cd8028809727ec1a582d506e21b8a014c0cf0a6a280405c89ff0006021c0068287185a30ac0f880b500d60bc40148a01017227fc001808703a627dc011804b0e3e1c7404e81e70a722d8447e89fb123610fc16a8b1c805300a43748255140e14240c480c708620342014c0030172280405a800d050e27fc03582f10a7200a2067c5351409031e0018a03020a018c1548482805327fc0e989f703d630b461581f111fa10c4014808f0c2627f4223892e8053079c4ff8b4d185627ec01c82d507ae054c014409d940202e4011806b016a000c006828713fe095447e8a5c80d702e450089f900d6165c47e891a80d727e450080b90046012c38e871f016a000c4ff81d313ee031c4ff800303a627dc0068a01017201ac4fd85390139031e0f3853916c223f44fd891b087e0b541b040b583fe07cc05a804a8173280429c89ff0752000c043800d03a627dc1438535140a21f443d8341086202e44fd8a1b16c227f42d286130a66111c4fa852d004e25dc41340c393fe141c119814d07a502e64ff84310752021c14381eb185a30ac0f880390cd603444c785330a5a047c0a2802705aa10640f340b7940a07fc0f9859f016b008c4fc40af8d5202ba059c3b107361b02057c169012d02ae4ff88cb1701029e02689f8813f27fc281839f07a5025e14484c481272814345862f03fe265401187e08123130c0488b2480832e4c020409182621dd2041c5ef0a3901fe14481ed018d01e6705889503520422026c04d1409017e4fc854318d2314c009835903b2033a026c02316e100ee04189f702b601e4649800d18a6020c60c83c5169a01344fb8651171e1be41f2802f13b2008c1448087131a280447e80b100760a0c15287e514ea172c283850905360abc1c384c513ea0aac2b885970a761a2c38e871f1bd6007c00d848f1b56017c0968125046e02d430689fb1a362a142b78951129228540e1852b1a66212430b808502fa01fc2ed84eb115608442d0407f80fe26f46fe80c480bf017c03c8c93001a314c0418c19078a2d3402689f70ca22e3c37c83e5005e27640118289010e263450088fd016200ec14182a50fca29d42e584c513ea15c42cb853b003e006c247832311fa1c7c38e8a8512920aac011868b001a183408e8d1b105a195c04884eb1156084410683a0812314ac47e871f0e3a2a144a489511b560aac011868b1b0602446f588771ade37f40ae409189de0a8c158820d0742038417782cb0f1623c4479845d0cee0f0c26d83a280bf18344fd404d801a020c50088fd0512021c0118091009a017c13e8277038d02460ff803a8107047450088fd0a7605ea03cc0230e3601e400680870512273c381827f0161) (ReplayFast.packedGroup 6 0x7fc0378001002e1924519845913ea01fc02a40659056000c02d82930ed601bc2ac89f91466016c3b58069000627d403f89f500b61dac0018065123622340368a850b660bec04f820d0ff101be02d895b0d761e1c15c802a80ab000c149876b00aa1dac0ff89f50bb6013402082830bda101202ac9f90ab21aec0154015862627f2003c00313fe10c407a803f000e005400b819f13f900fe001831b0139001e07a8003052627fc2188087001a03dc41580c301a2280402d80e512b602bc04f808f01ae28544fb80f901ca280404789f701ee20ac00189ff010e10c4068805b052603d402a82a513f2008c0038a01015e2854001843100b6256c0438129024e0be403980df094221041f0803d007d001e054800680ab280404789f7015e285406b809f1056000c043843101a2016c4ad8b2f0a6614b421186bb159a1e1c1c7806f025604a409382f9062202444fe8055012d01be02d800d00060a4c0438315046e01bc502828904fe2b3c026406f827602540378833052903e627085330a5a047c0e68a03169227e407c812701be0be41ee807281f3008c500805b12b6000c1498315014e06844f186a50d8a1aac034809081bf037c04b891a81bf025c06f8a7e81ef280402d800313fe03d4072843101ee000c39d89fc81ef27dc4e3831b084e112c4fe40f5873627fa072c9fd13fe18344fd403b81ca00ec4fc40f192ba2b340ca8a7f06361d12013c775004e2c9a021c0dd010e0064473804305ae0f2c42c40ef8a6a03ba054c32915222812031c0a900c62812059c3ad0165036e28180da81db144428c40d18512034206fc3a901bd00ee001803b140903ae0068a0681cb00342b240e18abe0afc1e140df85ae22441eb402f8df200bc124400d801a000a06ec00d000500960128a04800f001c50240498092281206dc703140901060208a048047008c50240d981ea281206bc0eb1409033e4138a0481931ed450240c796f22812060c9cf140902fe3468a04817b23ec50240b986c2281205bcb61140902d65a28a04811f023c50240b191762812057c12f140902ae40b8a0481532b2c50240a7959e281204fca1b1409025e5068a04812b13cc502409190c6281203dc8eb140901de26d8a0480eb1974502406d90f62812035c71d140901a638f8a0480c31c8c502405d9572281202dc8fd1409015e3908a0480970e5c3184045816201b2015c4fb140900960ff871b1455001e29d804913fe27f4012860d000d0096012802d140100961d8804913fe27f4012887b10fa2aec025853900ae10c40438289008a014c02d81ff03f207ec13e82770e0623045c6882d155e08b41e9811513ea01d417e804700562a5c0658a0113f604ec158874b16322a145018369104e017429e405b809227fc012887b1576012c29c80870512014c1178a010e0623f438d84ef00b627f418d811c80b7056c4a4828304220834455835280af10c404382890a6a014c0f982a5045e28042cb870311fa00b4020871b0e720a0c0b98ad50426083c22a404b804a2aec43e887b00a601244ff89f903e6012c14480870a7208bc500870300ae27f41d8896b0095015e4fd85590e422dea025c9fd009227fc3068006808b27f402489ff0c1a20cc0038539007500b64ae80f6801337f4004402580a601244ff80031352021c14489fd076210c429c844b04ca012c5018dfd09ba0b9c50088fd02b606644a48599004a000c4fe89ff0a7223f42258431010e07fc0f981f903f627e4416802300762cfc02280ab05290096567805b0606346c6d58025008e015c01f40259402123c0298c531832002c00189fd13fe14e40ad8deb051214ac6c18d331ade009c012817116f202bc4fc8c67192619445c9803b084a2e3c0168b5f0ffa061a012cc1913fa27fc50088fd0896014c602835b01b2029c012405b800627f422584310762109a02bc05700b60342012c05318a60f1437c800b0e9e37ac500800313fa27fc29c8d331ade009c6498559012e0f946338b93030a2a1c3fe8b370f2204dc6fe80248097000c02489ff08960ec4218805313520a24503897913f2165c500802311fa1a440ff8061140501261d8800313fa25ac4fd804b0a5a14cc29d85390a6a2ae443c88771406280441887db11fa256c2af8699016e01244008893143601a410282c70d2901a60ad89fb12b623f4144800d02ca200435d8b61078604bc50d8097050619e4166820504220834155847d0d2a087c1778770809314d405b89fd05ce112c55c887711d6010414889f9009222ec425406585561eb4597404b80060ec4035804b10ea21dc43c853913ee14ec29a8ab907620194034807700f605945b08a0080f714ec50185150006003450381f30a5a14cc144881706ba285402089fd08960b9c0cf882d10c20db459f811901b60bf42d3823704f202fc05440778a7614e44fb88790a6a2ae44fc8023006e2802035c9fb12d627f2034c53b0a7227dc43c831f16c22802032c53b0a7227dc43c806502ca2d8450040658cda23aa030c003010208dc03a80650e55010601180408097000c1d8804b00061cd44fc802313ee14ec29c8535157221e401b8a00809727ec44489fc808313bc348403791fa2d8438e8690805301ec18340278a76000c500809f0052009c21b80370762099422589fc806f027c0138dab0a7214d450288fd0052))) (q (q (ReplayFast.packedGroup 6 0x460018dab1a3a27ec008800d000e305c62983c50a76280429c84350e1e02cc0ec83e50b0e37f42258303103235b432c8deb01a600542b78021109234ca003c0230006156439d800713fe00b429c8009010a1acc501813d09ba112c39a86890a2a0b9c500801308ea189c01b806708ce007c0dd8253095e253403b80e7011500b629c8a010006008c2ac8a0309ba04f40428009000e27fc01d803d0a2a1cd43138013005a1f6c3998665008e0584233402d80461564501844b006e00244fd830310661d52009c02300061564004885712ba256c51c815913f620b421a8012800f008c00180530ab2280401889fb0a720004042803d12b600ec3ed8967140629fc28a8a0b07920edc430806d008a0134016800700d6045c03980e1020211f433c40318006008c50084310e760a4c2ac8303007200fc0ff81f50aee120416880750096057c263807b00e200d40368031132a0e04549886c8097008c001843100a6280439d803f0aee0b440fa848100ea07fc1818559000200240098085007a020c501806d088622444e88a7f0792282a01fc0030046014c04382ff0606156429c80091406112c3aa40259406008c001802513ea1cd401f846f08da09ca01fca010046000c50189f5009627fc03e802509a60c5c3d2816b0046000c0508397007d012e00184d1004900fe42180550095009600480011402008c4fa8a0300fa021402b803d0a2a07fc026802d004a00fc0bd81be807f000c0118a03011a0bf416e89f508a600fc0118003007a021401b808d13ea1acc03989fb086a11fc49f802b163100fe4fb804f09ba04f424b836e805f2e4c0698014802f005c010402b8056000a011c9f90a72000401f8023140214ec03240218002185c0178b1f02fa00844de807e8053000c415802905f100fe04889ff007e01240958093011e27ea049c003076225ac4fe409193fa000c2188539000200fc024800f025627ec047ca01007a1b6201bc535006d01be29a806e800f14d400340858a6a2d9a012c5350049012629a8048808314d402040238a6a008a041c53501b101fe29a80c480fb14d4064407b8a6a030203bc535017901d629a80b880e714d405b40718a6a23f4502406d8a6a1daa035c535014901a629a808e80cf14d405840658a6a1ab2031c5351035018629a891a80bb14d403d405b8a6a01da02bc5350f7d015629a8074809b14d403040458a6a266201fc53500b900f629a805a807714d44e040318a6a1a42016c53500ad00ae42b8a39068d009e224810b08d500860a385e313fd004e4ad8012803f05441b64013800600e442b802d162e0d1a004ca01108a008400f80190002000c01589fb1a3a037401c8c5308160204149843501e62e4c009835913ea00ec29a8b6700b6270401b8a031bfa27e463481d91b56143c4fe8d330cb21e7c0188d6d007a07fc1be87e10e1222c46f589f7182e17d409f80f10d661ff460284df166e2a1c0f18027010a21240be8b1f028e26f400480c5123a2bfc6c582170b1a1fe46c1403d80b600f201dc5ef100500ae501895b000214d45b3805b13821aec287803b0ffe27f4015803d85ce112c086876b00cd00ee4ad805b16ce1aec00089c1011e0e3c4fb807b012500de0008b6700b62704026402f8c2e01f200bc849002b27e46348588800f031c02b80611509000629a853b000627fc0008033000e128401d89fc800f03d400189ff0862280402d80e512b6001c0068087012e0f4c1eb82d70abe1a6401f80af013e023c14886c501c219e433e85630a5e1e1435f80150f0e013406d82ed05a6145a00ac9f70ab21af44fc815502fe0e8c48d4007940203d4003800313fe021c21880970b2e040c149800d000200cc031804501ee02e441580d507be1922003c0e500b61dac037800303fe001c1498283002a039402d876b00de27fc2ac89f7007e023a00ac9f9123601a4035806d002a008c01b8a04802b2a1417d89f7013e0a8c10688ab06a5001e07289ff140200fc06b4001801a314c001829313fe021c07a80e51ade28046f5895b00b636ac218855701a2001c0008ab302b6035c15c8b1913ee305c2d288010c2627f469983c513ea2e4c22c8451023e00ec5018dfd050209f4296807f0bea324c06180150df200bc1f280cf0a86005c500859700c602e404b80a7051e20d416b8841017e06040bc8326802f1dac0208297056a31a44f782d7101a201c3fe83d51a36352453a8071150e212403c80ee8003001c00189ff010e10c406885571402016c00680f7052603d40728001138e0c6c2d287ff1002184c4fa89fd08b201fc01d801503260c7c0558017019e28542cb80b9012e07cc1e78841007a0da4065896f00e608ec0518083165d005e00080e51402256c00189ff0aae001c07a805b138e1694218861308b2021c4fa807f002a37f4501800d18a62e4c00983590a5a034408f89fd08a234cc40087ff1b5637ac1498d6f0ed6010402a81ff00de27e463481d90bea324c141854305321ff41f2802f14ea026c54582b5101a1a7c68d884901dd00564fa805b138e1ffc59d80b68003001c00189ff0aae10c4500805b01ca256c07b8293010e03d44fb800113ee001c00189ff010e10c42ab80e5140203dc07a8065000627fc00380f7002e00541ef864880cb20ac03280b505f20f8c0394001812e0f5c3b5806501aa) (ReplayFast.packedGroup 4 0x1ad435786a10a7601740bd80330016256c02d87db145204ac46d8059083a034406688b2801736ac0118003000e27dc00486b3001a0a2435b8a6717262804000803b0d6a1abc02e803d03e614ec03086a1180a017c6498c53000a2d3c60b8b370c5602b4005838d0b9600cc0bd852d140614cc6fe87d7003a006c00c8deb13f6347421a83770ece239c021802b05ae35b404486990042225403c88cd004d00260018a03140200f4002800f0a76280401e895b000e27dc501817b144e0022007c9fb086a0c0c1bb802b0a76289c004c00508960142002c0050a720002002c02300060014500803b011e04ac075848f000636ac500803b011e04ac024803d12b61f6c0038c17001a314c00583c51bd627dc29d85390fbe018c0bd806f0b3237f40ec811d192620043ff8d6d0ac20f9469988d71012203c230818516fe352468d80e3150e005a002c00300460044012800713ee1ec44fd8303086a07cc500853b0a7209ec0008037001200f4359803b001e1f7c50180ed0f12157417e847f000a0b740158a270daa15ec2b383d9047e10842da88c7042e03a418540119926000c01189fb086a07cc500870f0a7614b429983ab0166280c0088003004616c424780fb04aa020404c8a53166a02ea008c011172602841538013110e000a009c56b0051)) (q (ReplayFast.packedGroup 2 0x27ec21a800506ee00ac000803b11ce0b5c2af812b01ba314c00582890012012435b86b300c2299c649814f00290036500800713ee01a440087ff0006008c00389f700020374629800b140200ec01e8c170512002402086b70d66299c649802e8017000c00389f714062804000803b007a001414480090d6e) (ReplayFast.packedGroup 0 0x4fe85390006008c00389f7140200f429d817b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84004004000000000000000000008000010088000000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84004004000000000000000000008000010088000000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84004004000000000000000000008000010088000000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 87, 91, 100, 123, 206, 218, 230, 235] 0x84004004000000000000000000008000010088000000820200004000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
