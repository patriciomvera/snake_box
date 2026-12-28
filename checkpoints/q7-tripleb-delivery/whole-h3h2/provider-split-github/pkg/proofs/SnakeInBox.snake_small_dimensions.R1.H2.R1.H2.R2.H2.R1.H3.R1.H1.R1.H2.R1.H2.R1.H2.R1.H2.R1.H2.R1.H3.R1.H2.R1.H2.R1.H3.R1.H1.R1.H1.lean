import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1548f8)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf616c2981b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10e1dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da334658c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635469893)) (.fork (leaf 0x2022043c841) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x6a054)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1021842c851) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc33857) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b45588b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19a31461845)) (.fork (leaf 0x1d21c434867) (leaf 0x121892))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x15a2744680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b3)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d857) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c434851) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1161a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744d895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x2023e478881)) (.fork (leaf 0x1da2f45682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1151c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1c62cc51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23646a859)) (.fork (leaf 0x11218f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1942a845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2681d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a23346288d)) (.fork (leaf 0x1de1bc3582f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1a433847) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4d81f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x13224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x106a0b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622b45588d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844e821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xde19c17827)) (.fork (leaf 0x1e62d459893) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc32855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722c454889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c69857)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1b434865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c234466851)) (.fork (leaf 0x1f61ec3585b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x4e01c)) (.fork (leaf 0x1622bc558a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0x124818))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23746689d)) (.fork (leaf 0x16228448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x184f022aa)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d81d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0x1de1bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x17e2844f81f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x18622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x79072)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ea1b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744c821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be35c4b857)) (.fork (leaf 0x19e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14227c1081f)) (.fork (leaf 0x1762d459893) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bb)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c457891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca19431825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b435865) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646a859)) (.fork (leaf 0x1a224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ea2d452895) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x116a2b)) (.fork (leaf 0x16e27c4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3446684d)) (.fork (leaf 0x108a0f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce19c31847) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4781f) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1aa34c62895)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc568a9) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c31843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239c71867)) (.fork (leaf 0x10f19b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc78881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c64859)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d454839)) (.fork (leaf 0x10aa13) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1111e3)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2744888d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ca1d432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x5a034)) (.fork (leaf 0x17e2c45782f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1942682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13625449883) (leaf 0x132834))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x181efc2a8)) (leaf 0x1722dc4b837)) (.fork (leaf 0xc21742d855) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c69893)) (.fork (leaf 0x12622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea15429815) (leaf 0x73066)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5989b)) (.fork (leaf 0x10218428821) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1cc2b837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a433829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19a2b44680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e2d459833) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b7)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x2023045c8a1)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023c470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a232463889)) (.fork (leaf 0xf61ac3182b) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1101df)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da374688cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2bc53827) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235469855)) (.fork (leaf 0x19224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c718c7)) (.fork (leaf 0x17627c4d81b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43b869) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x14e29451883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e27c4780f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc59893) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d432855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x112a23)) (.fork (leaf 0x1d22e454889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c632c61883)) (.fork (leaf 0xf21a433865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10e1ed)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d436865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e234466851)) (.fork (leaf 0x1021f43d875) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5602c)) (.fork (leaf 0x1622bc5582f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43582d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a22c448889) (leaf 0x107607262))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x20238440861)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x185703604)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xfa1742d855) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c31847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x18624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762cc5589b)) (.fork (leaf 0xce19431823) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10f1ab) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434865) (leaf 0x122814))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1121ef)) (.fork (leaf 0x1c22844e891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0x130830))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x1762d459833) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2bf)) (leaf 0x1822e45b899)) (.fork (leaf 0xfe17c2d857) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce39471863)) (.fork (leaf 0x110197) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61ec39833) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c631461883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1962ac45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c457891) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xda1a432845) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x1f61ec3985b) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16224446889) (leaf 0x106605262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18c7112ae)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10615d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c436851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1c61ac33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744d88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e434839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2b45582d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61b43582b) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1c629c51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10d18f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842e859) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1d2394718a5)) (.fork (leaf 0x1722844c889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c6588f)) (.fork (leaf 0xf21dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c69897)) (.fork (leaf 0x19a2b44888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f841) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x5d03a)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3582f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1816fb2a8)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x20220438841) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x72064)) (.fork (leaf 0x15e29c4782f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1021842c821) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ca38c62865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762b45582b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f821) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b5)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d84f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3746684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce19c23827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219431825) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c71867)) (.fork (leaf 0x1ba2744d895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3585b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102151) (leaf 0x2023e470881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xf61bc3582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12223c46889) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2e45a895) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x16a2744a815) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a23346284d)) (.fork (leaf 0xde19c2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee1a433827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235469895)) (.fork (leaf 0x15224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xd619431823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43b875) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21e434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844e821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c6a899)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1d439865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1d22c454889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433865) (leaf 0x120890))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14227c4e821) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15a2744688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219422825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e234466891)) (.fork (leaf 0x102a03) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1b235c2c857)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1857032aa)) (leaf 0x17e2dc53837)) (.fork (leaf 0xba16c2a84d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1a433863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1111d3)) (.fork (leaf 0x14624c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xce19431843) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee19c2b837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x110a1f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1822844e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda19416825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2bd)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718a3)) (.fork (leaf 0x10d197) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39853) (leaf 0x12781e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a631461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e899) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c457831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xea1b434865) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2844e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1f61ec3986b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x107147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b23544c859)) (.fork (leaf 0x14224446889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18bf102ae)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a23344684d)) (.fork (leaf 0x1021c437851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce19c31827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619c31823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc70881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61b435863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62dc59893) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842f85d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b22644a889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de37c678cb)) (.fork (leaf 0xf21dc33857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x19a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c456831) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca19422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x5b036)) (.fork (leaf 0x15e2ac5382f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc35867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1558fa)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc21742d84d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da374668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e634c61853)) (.fork (leaf 0x14622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7506a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0xce595242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15e27c4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1422741081d)) (.fork (leaf 0x1762d4598a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [97, 121, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2b9)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4b817) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xca18c22825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744d81d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c48851)) (.fork (leaf 0xf61cc3585b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1b232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15787e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1151df)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12689c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xce18c23827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ba35469855)) (.fork (leaf 0x15226444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c718a7)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43a869) (leaf 0x129822))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4748d1)) (.fork (leaf 0x15629451883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1161f7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19a2b44688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a233448851)) (.fork (leaf 0x1021f43d86d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x5702e)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ba3546685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd219c32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c31827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a473869)) (.fork (leaf 0x13e26c4781f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b2354698c5)) (.fork (leaf 0x18628c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d81b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b4558a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227448821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x63e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2b81f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e6394718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61cc31833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc8589310))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xda1a432825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234466891)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a224446889) (leaf 0x106605408))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb215c2a853)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(finish h)⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x10815d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846e8d9)) (.fork (leaf 0x16e27c4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3346284d)) (.fork (leaf 0x1021c436831) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10d1a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1aa3144a855)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e42c839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f470881)) (.fork (leaf 0x1622b45282d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xf61bc35863) (leaf 0x123896))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c62ac51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x11018f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec59893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45a839)) (.fork (leaf 0x1021842e821) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x10a133) (leaf 0x1da394718a5)) (.fork (leaf 0x1b22844c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433829) (leaf 0x121812))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c48821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be35c69857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4d81f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043e841) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x6704e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x10e1a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1a626c49883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2e45b837) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a2174c33916fd0b963eb8b88813b027430a8b8085b32ddc0c6850703550b565bd8b2910250b3e0c684a4859b2e243e78b0715d90b165bb870f0f150aee1ea83d102d50ace1598b93045e08443c642b3842a08d43c642b195822b0c157c20516ed0aae5bc895512ae1fb43fa8aff15f22e5441a82a990660a82153c94b1882253a152cb0716160e72151ca33146a05a2150c95912a605b214fc70f146a1b8a14dc97912fa05a214cc94d16fd0a5e5c089a30286269a14ac37106da059a148cb71082e0a3604c810e85172dc420b809d021d09fe19f834102d509ee80f902e838b07147444279838a3a1a138c1c51d0909b60e28e8284cf071474041a18342364a131c1a11b2109860d08d8e84b706846c642578342362a0c8c1911b0909560c88d8284a706446c04251832235fa127c1911af9064e0c98d62849b064c6b0424b8326357a124c1931ab9091e0c98d5a8483075467d423f83aa33e211ec1d519ed08ee0ea8cf4844b033c66a41cd839a3312101c1cd1985073e0e78cb683bb073c65a41a9994e07740d48c9883ff077464a41fb96de1c7205dcb6d017501ae5b6806a80d32db403441f9970a2c9446d8a6e83ef2ddc3ca8c0b0f2507ce1bc816683e32dfc28282e3066107be35d86bd1729077e5c188c71502292a0ebc8c7150223da0e9ce9f1d42072e46e82e516fd071673e80011cfd06ee6b286f91acd06d64108823104a209c0b6896f12e62e520d5c20116ed02e631380b916f5064e6ab81731ab106466bc8d7b031f063c38a871716f6064c5c2418f96ee063c0c88b7b0e322e120d3cd65179a359a0d2cd951b2e068e0dd81c516ea1cf45bb41a19b0e065c6c4400b801634f4695400b83be06940ea8cfd035e33bc0e98cdb039a332c0e581a3034e06ac0da81a1001640b48158c5a8017002c63441a1834231da0dac1b5190106ae0d58c8e834f069c64f41a3834632ba0e5c1cb197906960ea81af019e07340e78d111a26340467d8ceb19da337c66b8cc5196e075c0d481a5192e32646498c8701a232120ebcca71946075a0efcd271a2d07760ee8c8302de32120eec1a5190d075e3458b7283ab33c40ca8cf2835f033c0e98cd8819f07540eb81af035206946548cab1946325c64c8c93190e033c64241d7839e32e20eac1cd198d074e0e981cf039632ea0e9c1cd1991073e65880031965073665f81711981072e0d181af1959068e0d381a31939069e0d581a7191906ae0da81ab18fd06d60da81cb205640a462c41cb8016319a0dac1a118e906be0d181a91935068e0d381a31915069e0d581a718f906ae0d581af2052409c62b41af801631920d5c1a118e506a60d181a51911068e0d381a318f5069e0d381a9204e409462a41a98016318a0d3c1a118e106960d18c79034a069c811902118a1069e0058c5e834b068463641a383460694812902318a506960058c60834731bc0d0cb6d18d5002e5b48c5c80130024600800a833f00245ff800a833b00245fe800a833700245fd800a833300245fa800a800f00245ef800a800b00145d28006832f00145d18006832b00145d08006800700145cf8006800300045ce800282e700045cd800282e300045cc800282df00045cb800282db2dbc5b58b9082d72db45b48b8e82d32dac5b78b8c82cf2da45b68b8a82ab002c5af800882a72d34005415195ae002a0a7cad500150536569800a82972b440054149943e002a0a3c8f5000d05164788006828723b4003414191d2001a09fc8b7000504f645a8002827722cc00141399162000a09bc8af000504d64568002826722ac00141318e6a001a097c731000d04b6397800682571cb400341298e56001a093c727000d0496391800682471b8400141218db6000a08fc6d7000504763208006823718fc003410b8c7a001a084c63b000d041e31c8006820b18dc00341038c6a001a080c633000d03fe318800681fb18bc00340fb8bfe000a07cc5fd000503de2fd800281df17e400140ed8be6001a075c5ef000d03a62f6800681cf17ac00340e58b5a000a06dc5ab000503662d2800281af168c00140d58b42000a068c59f0005033e2ce8002819b001c2cd80048197001c2cc80048193001c2cb8004818f001c2ca8004818b001c2c980048187001c2c880048183000c2c78000817f000c2c68000816f000c2c58000816b000c2c480008163000c2c38000815f000c2c280008157156c00440a98a420022053c51d0011029628d80088147111400440a18882002204fc2fd0009025e17d800481270be4002409185e60012047c2ef00090236154800881170a9c0044089854a0022042c1ab0009020e0d480048103069c002407f834a001203ec1a3000901ee0d0800480f3067c00240778336001203ac0d1000901ce067800480e30334002406781960012031c0c700090186062800480bf030c002405b8182001202cc0bf00090156049800080a70244000404d811a0002023c08b000100ee04280048073020c002403781020012018c07f000900be03e8004805b01ec002402b80f20012014c0770009009e03a8004804b01cc0024023805e0002010c0270001007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e00080170005004600080150005003e00080130005003600080110005) (q (ReplayFast.packedGroup 6 0x2bac5c4457990b62df22bbc7ed16f115d65228b828adb2bd45c4456b95e22e222b0caed1711157e3518b728abb05c4300455b8d4e2dca2acc69d16e5155e34f8b728aab21745be45538d422dca261c85716f9092e4298b7c847b12f42618b928097012c2e28b74839f092c11e8d4d1a2e2dc46958d311a36073c2a8ccff01c6340211ec23d1a550ee679a83b91e6d15265be8855185621620f2c1e516e9151e188831902cd14fe5c48b270fae10da29ecb850a962e140c681a08a672ddc0e08187035514be6e687a11b9d0e9e1b282bb074d0bbe1778b828a5b114c0b3452b807205aa291cb8717d6139a262c4c5194908f611e8d34866f0cdc7fa4521866e3fca0dfc1bf19a108161028ce08a3f06dc0de81f28a3b2e0446589f71345146e5bc860f0a1d14463c68b768a1f2de441287f086873bcc1a18ef48a1338944148e268a033cd44ea8f36852b0a54207840289e71ebc119816d09d300140b544e39cc6089473044dd9c6638d47128e271c322f7470844d99de6256c77a44d393c22e52268c81316f5133e4458852899b219c42a44a98a1e2dfc561850917090fbe17184ae86a717545b9420984122dda16acaff15f22e52149cb83160e2c2c5c082c908fd08fe5bd862505a90896112889316e508965be829316f622645b941d58c4a1a720d7cb770e260fb2073c0e701da249a0d3c3ef13aa2e020d1c4a91709068628981a2832705bc2d741918dde1fb2078c3d3079e2e4a067cef306a63bd2005c1a7099a06840c881cd1aee064c11f82250016033c0d781d51aa6355468b84cf19fe350466680f116e1133e66a8ced099e34046a18cdf0cfa2dca267ccfb19ce33e46878d231a5634e2112c2251a12345c68f423f9a2e08fc6918d3b00163552266c1a51b41069e6db8db5099a368c0d38da4899b07346b9825504c609360d28d9e839b0934266823d1a76073411f8d24899b354411e8d351a5508f60e68d1f1a2d073e0d48d04839b06a41128d0a835308f426684cf039a073c26281a8899f06fc66944cd840a338a262c4c516e632842ea8ca2898b2dfc2628b731946174c65044c596ee328c0328ca0894739bc0038e7089433ab40028eae862f3aec2508ebb062e3af2250cb7f11fa3af224fcb731ec60dac7b24435886a2e0c7e48aab1f8d10d67e383f91f910cde19b8ff108623fba19bcb83066e3fc421a8fee866f0cdc5c4449da01e067c8084241a02e002480c423f844a343c1208205035e33aa112c23f093a06fc112449d840a339a0dfcccd16f2333c04e8b70834b36540df8d95034a2df43a18d96837f2dd46cb81bf170d074e75081d3170a0b9c74f425d84ba2dea24dcb7916061bdc3f6449796f61c4c442881a840b337405c8cde84033bb477f8f011de63bd47738bed1db901de5bb820100ee081224ac19502d5124e5c48b030f862bca248c2dd06220ad2247c8c9135512360ab816a891727cc4f68b9488fb209441182a0860b0004182847c891325945ca448396fe251c4a885c9088a05b44af8b94888b2574222447d857e0ad2230c7f316f1117e7d584cd1f5911164b1816c82373eac2608fac82072dcc081811b0d3d110e21f883505f111064d08b80846b08d45c9443f906e20ec150443d96ee225438683ec887702b40b544399e6a3cdc1c789e91701078e11981e2886f2e245758c4715e507ce1ba81f2886b14cc2188b828867222c34e41a385c61292094c1a30e862df2092cb77024a04a43c64431962a2de2217c86710da2dc45ba8049022110a60248b74884b12dc25c816a883f118422f8166883b13ac27a8b9288372dfc19d836b16e5104e4b6897702d903fe5b986a101fe1a72206c9a31701101e5238b82880b3eac5428fac87f727944f5816c814b000c11880a5010d0fe62798b8687e705ec17b43ed8f162dda1f5cb8505b612dc1f4c4af17a212a20d6c197097205ec11581ac87bf0b6c1f083c284eb389413a8e2686ff2ddc5bf837f0a1a0cfc1988201011e01dc0b54035806a2dc21eccff70a9e3fe219bcfef1fe20cdc5848b80877f2df444387d710b10ef65c2850509cd0ee64ed89d902d90ac65bb82b10a22081e5e78206876f0bec5754335866a2dfa1dacdd31bd10ece30c881887632df439d885c875f26ac5c043ab91b62b04179430b96f6225430f87db06150ea6386881285ff2c7417f439589a62e4a1c9cfdb03363f721c8cb4516ad0e3e79a83d71e6d0e2e7d58fad15222a4c0b64389963a2c8c17c40b981722dca1c3cf111e410e167b781991ee10df67fd837c8707232c5c14381903a2dea1bfcb7f0a1a0cd2190c32120090df61909002868b0d145c0437194fe29f45ca436b942210d45bf4359963e2c645ca434d94ea2e12165c2cb06990d3e5a28b1f11222d5a1a6c8cf17050d2e5c28a71189e29d2185c30b16f50d1e3e386e2868b0e845f083a2868305b415088f9117624b219fcb770a1a0aba19ccfab09763eb219bcfef0a723fc2197c9511816253a191c9291886249a190cfff033a400218fc7df0fba05a2186c2a315d50c2e593871310250bee4c282fa85ff2c8c5ca42fd81f605a217dc98302d1082e1058b7685f325544ab8b948397072c5c242f789062f8424242f59c4a09ac71342f396fe2524621894685e30d9420142ef91962c0452341f9970a0a8c0fc42ed89562f9c25642eb8276) (ReplayFast.packedGroup 6 0xaf615e82b4836300f406f81b10065196e0bd81ea8cab21b45b880dd0521193e16082b48c9b220c43085a48c97083c10982ba8c930a0414385a48c8f083c109816a8c8b2474491840687d30fa45c24539886214e45c1403f807e071c01946438ca2157220cc41913ee2e0218ec31b063a059a320ca2f146205a231fca2f11aa16b231ecf3f1e820e3c7948f131e3118ee5be873b10ce15e231ccb85096a14ec257463796e2045c5d881108c6b13bc18184e68c672e142a5818b094918c65b8815b0c5f026c089462d9e2e3caa315cf171e4d18a677b8f0a8c4f074c77146239d9a3b8a251cecd1dd10c5e25183168bcb38ac72045e39c56391a2f0c2571c29177e6ff8e148ae737fc70d424f849e37a20d2c1a51b89138e6d48dc4894306946df42679b5236fa124c20309c63be2101c1d309423b920e9c1d3040609241338e9283a7074c76742038ae6080c2f28e588ae713142f18e42898b12742f08e2c893b095c2ef8e1684af095c2628e0084af093c24e8dea849f091c12b8dd4848f06941278dc0834b091c0d28daa899b070c5be81b3039213345ba451986d6284a279c7a7045613ca21acb7d0e8e222c3298852868f1d1451581730e1e1bbc1a34393966a28e21b1cb4b14290cde5a48a0080df146403741dd8ae60d8a0d4c1a91a62077421a8d48848f06a412383931a6509e613c83368bcf179c19b461b9f523ee230acfa71f71184e7d48fb68c233e9c7db460d9f0a3e5a304cf851f29181e7a9826c8c073ccc7a246019e623d122ffcf331e8517f67988f428bf73c4479145f99dde3c0a2fbcef11e0517d67788f048be7096c76c41c59c9a07122f8ce4f038917be7118e368bdb388471b45eb9c4638e2131cdf51c15002e0058de084ab002c6ef41a984aa06a468342559a063472120d00704810936803900a839b07346e441ff839a371a005c1cd0016372a0e7c1ff1b5907362f5824d04c609540e781cd1ae917ae0ff8db28bd307fc6d74241a0120902190cffd06410cde7f583368a433f9c29042799f8a09e22f3cfc304f109c67e08270893f3efc138426d9ec209b2130cf5f04c10e167ae8385093e3da21c2c3851ee9138e77084a183a63b2a12dce9b04b5094e74b825284a33a5412843179d2209220e9c267062e128474781d31d4512862508eb0862f0c5c75f41c59cbe071211dce5d0475081672d82048947395c10142678bca099c2518e5509c63992251c4a31ce5179671f85e39c52178670985df9bfa13166f3849d9ba2095e6de824f834a369a123cd4703b9069621a81a504ae093c6b48d45048d06960d28d98886b34bc1c9cd031a3106fe64981be84f732440df424184f6090424e90148483090480e427b84f60e4c24e90128727090480d427984f23f6421a8fce84f30e4c7f1427184e23f5c21a8fcc84e30e4c7f0426d84da127c7b6426d870a3de2130c261093e3daa130c3851eed096e12d826103a63aaa130c4a11d71096e18b8ec684a7094c12d81d31d51096e2508eb684a70c5c762425184a2094c0e98ea684a7128475a4251862e3b0a124c24904a2074c752425189423aca124c3171d8107160e2824909c639b2124c4a31cf508ee13c823b09c639aa11dc4a31cf10816138820509c639a2102c4a31ced080e136820309c6399a101c4a31ce907fe0ff8261039e35bc12941ff834a36720eec1dd04b609441248d6a83bb06946cd41bf847608140df820303ba07fc26244d38df62de222ec04b16e1115622e8b8508aa28b45c144899fa212a47e9448394621bbc3e7858e86d70dac5b9444590422dfc41288271046120c469816d0b92252c222848885632b0415844919e6a3cdc21c84d2891f2e044ee848e889b0004248417582e611340bc817485272c0c149409582e202cc04a43f3970612e41f943918332277c512400980120e421d5c3ab16fd0b3e5928b8516522cac1678b7a869f00241a741d7800a075a2eecb89160628bc576429f82e60a7a2edc7a70456350c6a086b909e6056c5b845d9878e2f9c1e445d780b601cc1e245d596f21fd460887f28b9f226c0048ac7141e2d5a17bc2f717050cbe1978b7e81a7065406945c58f1e2dda2e1c79516ed12962528b848b83206c5bd45bf8fe22de22ddc7ef16f116e63fa8b788b6b20645bd45b3902a2dea003c007115116c63c98b768b5f1db45ba439d873a2e022d6c001117116ae5248b828b5329c45c245a7928e2dfa089c11316e1169642c8b7c8b4721545be45a1832a190a2cfc9a5170107ee0c781fa817702e405d42b580020ad22cec9a71701166e0cc8a24854f0a9c5bf459992a22dfa2cbc94f16fd16564a58b7e88ff11fc5c1459382e605d21cdc39b17010e7e1cf8b8087430e845c043a5874a2e02223c199088d0e8e1d18b80821b04345b84117822e2dc2087c10f16e104460888b70822b04545b8403382de00ca243c487170512062408b82890b12145c14591894e2e12257c4af170912b62568b84895712ac5c241ed83da2dd20f3c1e716e9021e001808683d307a45ba41eb83d62dd2273c4e7170d163e0b986e284bf097c5bd42ad800e0ab2132c26516f50cce1998b7e8b1b292c5c1458b949a2e0a2c4c76316e9161e3b58b748b0b1d945ba4583949e2e0a0cfc19f169d0cee19d8b7e86630cc45bf458195de2e222bfcaf3171115f60048b568af7))) (q (ReplayFast.packedGroup 6 0x154a15ec36705c20af21cdc09f02d50d4e445868e80cb01941a98b7e861b2e24593830c849f06a469541938ca61d042e68192811b2e041cd8bef073902260468089055d065e0cb816c837f2fac17841bb837636e45b881bf1a2e12845bb83b50e7a093a0e7c1bb1b762ddc5ba8da50df6073c6e18dd68c0f1b6430343858db20e122f4c1bb0bd10c5e36b831683a706ec36b86db03a63ba2128c6d704a113160dd86db098a391a129c6d704a517ce36b85f283ff06ec0ff47a18376073a0d2c6db037606920e6c1bb0399080e0dd86d70db6080a313c6db03761b5c31345e183761b6c2f0449d83761b6c24e42498db606ec36b82491e151e7e36d81bb09411d4e36d81bb098a39022f3c1bb0db6093a123c1bb0db6091a0d4c1bb0db606a212bc1bb0db6095c70d42638016098a244c4890bcd09e6244827884e31224138449f8912127a306c7530c1918263a9860884c31b64130426d8db23d54136479d8ea63e023cdc7531f050b2e46682cb170100be0f2802f03d51e665c082c908160d941ce44cf899e2df2132c18d04c91e5626e8df91c050d3641e883902d90b9e5c2816d0cce234c1a641cb85ce072a3c9c115174e044a28bc8d70a2d16762cf8c390b391e464bf898102d10f8e5c0836505760d121edc3db07c62e4a04ec09d16f11e3e5c487d7165215ea3c6cb81081e0d122a8c55116e11c6e5c08f15071e1c6a3c5cb7d0fae2df41df88871852214a3c4cb771116170a12ac64104aa05a23c3cfb31f6a10147cd8f9e8f071b6c0dd8247076a093c2978dba8f032e1c27b81b309cd1df60c682088ef32df426185790ca60c7a3bbcedf16fe3bfc780877586861dce7738ec91da10bc620782f08edf373437d87b716e91db63a986d91f122e0c76f8b7f1da63b9c7808f0f1e3a3cb479f8f4f04c23e0c7c881051f1a3e041c28f4b1e763ca478c8f0d0ed73bec77e83431d92188a082c4891f4a041430d8279093e1da6190852106fa1d322d9c5b3185a134238cc8870faa1c623b3c8f911f605a23b2c7c516f11d8e54284cb17091d86215836507811d2e4338b7884ab2e0c58088c3080d002e0dd82550ec236e43ab874b00151d860ff800a8eaf1bec6d14753970e3dec22a8f7c837735943a98d651ace1d5c0dd8b788eaf05f45ba47539706134c6b3448989122e1a36dc1bf16e11b5e36b86db17011b6636c8b708e9b4034120474b839e07323a1c05b00b2044a39ec52f1b491ce65c282e301f31414252405181f603e42ac403580a200d401941a183422e1239bca9f153a05b232dc20f0cb51cd637e868902d51cce05c862507891a5634a8b828e6322fc203472f85c610ac1e5472d807a00ca395cb290a9a0f2a351cb7b0c321a8a027c035009e00ca394c42b16fe0dac15086cf0cdd1c9e55583f987f22e0a095c577025616fa392c2df05690bb621282ec8d6f1adc35a8b948e47129425682db0e43020c0b5469396f62c9c349434989521652085c34902d50406080810b0aad04167d98fb506723e647cf40fd820a03f42ab42239b9a088c6e7471d8a5e36ec133471b9e323ca479d43b396f60a8423e83b28e33187c26841a99a2e06a213dcb0316f106fe13d804b037d1c5e15086a68e2b3b4477347059b9a1ed46e746ff9f562a7c7d646fd9702026c1ea83448df7373410b8dce8de73cd41f38f368de32dd40b5864700861a2a376c54b05c60f045f983cc8dcb2c1c5bc46e3970a068c5f284ac8dc33e347cf46df9b9a1ebc6e745ad9bf6380a1fdcf3507f63cda093c5b5024e1342084c3af0212103228bc8bd0b5912d628b8b7684d32e1412f84ad096a1094259826917250d2e0ab82ac8263049c098834a8dbb37343d38dce8db73a2c1658e8c8db33d5c20c8f588daf3a2c4668e8c8d5b12d435646d591962942369ce251072389a368cb290c4a08fc09385b48d9f2dfc1b582a70b922dca366c0b907811ace41086b28d972dfc1b585950d9317445b9469396f6208c34946c7813a043a362cd431a821af60ad816102d51aee2c781688d67209c5ca46b19e5a3cfa357cf3f1e9d06c602e81b081d316140748586834f069c0b546ad89662e4a355c82502d913fe27f8b848d53380c70c45898f721622353c92b187224b2352c60b0ab90eae2e883aa8d4720942da44ff896613fc25646a196e6282c5b986250ba215622e0cb7b0e0e208c2e040eb925203ac498469f8c42157229ccb170a722e0234ec9131232160a083c577020e1182336cb830cce19b2334c66916f514765c08b130a391a6e43383b08d33037406f81668d2f197c10446958dea2a7c2ba46938e161702348c2e713960f02347c8670e76217a346cb7100860584088468b96ea079c5e581ec8d132e0416383d107491a1e25485050b4d1a160b2816317251a0e3a481b9049519fe1258c290b4919ee3a3874502d119e60db81668cef02e42ac46758e821cfc0b441938b6e064a339c197057519c65c18b13119616aa337c16d0542234c2cc466d9706160c2c588c70dea05b2335ca29145605a22aac1c303662dd443381290aa919a630c882507030e0461285b4843f14e4298856a8433086410f82ba8ccf2a04541816c8ccb115422484571706198e58185608cc3089414785a4840f2ddc10382ae807f0c2406f803e8a5b1144296465f85120a745c9465d9702192c323809b0689) (q (ReplayFast.packedGroup 6 0x228e040816a91430e147c6489f87822fbc1e1450f8e360e12095c50f025505d60c58174840b1b5c10243178dae0c5a11dc6d7047517c636b85f0838b1b5c0e242038dae080a313c6d70c4d092636b8248913b0b8c1974197832e05aa2aec09d0aba1f445bc43498a0a0d2244dc36705a70b4c15a489996e2010c31b48978e1a120a449cb870892224627884e680ab0634258404d809a01541e0488f879601841e045418a8215342bf488d97122c1c4bd858085eb3bb417a474d9e323cbc301882d0c221224190874d06fa148424f8fb31f461ffc41b88899e7e18f4440c5011e4916b671984dd0a1216b223ecb7908fa175243ec6f307f6000c212487b97121f5c5a28b230ad51d8e264876302d5115622a8b868f7337343dc8dce8da71b4c5bc48799de6259c77a46a19c6237e42ef40bd8ec602f22e1c6a1112a2dca2d8c8950e26207a085cfab1f5a2a4c42c40cf9de63bd4067810a8b5f170c2d8806509520cc22c3c5af180a161a0bec17d16f11fbe5bc860b0fa215da05ec4c90fdd01be03780bc90ef2e1407c850500f301e425748758a0a12c2439c07f090d21c6310855890df0a1c2bb40f981f22e123facb85031a1fd2436c861110215e2434cef308263bd2432c7110b1d218e1bd857a90bf14e4298857e8daf394c1438e50839b1b5c0e6885d1b8507360e68dda90bb37346e78dbb17b636e242dcf0906f63c1a42ccfab0cfe3eb242bc6410d7520e635c86bf02d9149629c85250afd0a365b881670d320a32418c7cb0ace2e22405cb830b5630ec2c547cd8f9a2de2404c6510ca605a2402c21504222e4a3cdcb850342144c1718bf70b211a5e6d284e316ea375c6ec86fb1b72099a339cf9914d63e6a095c12b02d909c679d8f3d0a023c94315406580ca2dca110cfaf04e1086e10d822105751836443824a8bdf15bc5c345eb8bde17ac7128e271c3a38445ee8e0e8adb2e0c581840680272de45818106801b003400981f305ba10ac1e044319712158461a856c874b3bcc4ba8ef484d309a45bd41df8cda2e0c3338431183e2c4c2c681df119e05b433983a48c132ddc1e983cf0c961a5a303c6070c1909b6136860c84a309b43044205840a09420ffc1ff1bb51b5e0e68ddc8c1b1e6c306425b8f363e4a129c2530dae096c76d47ad84a63b5a3d4c2531da909867a882608a2b0e3c5c083fb0f5a1ea424844b58a2a2dfc56484b4850f20141438b70900b2dd443c8b788e471c8c5c2466f8cde2dfa1bfc33506fd1fe606288308a8f151c0b3852d1015095612a8b828fbf1fe45c3427b8a7209ea3e4c53910091b465c487cb0bb9196e32d8b748a2f23e428b46cf88560c0420146cb8da22dea34dc42b0d951a4621586ce8c9f1534348464d8d362df2321c64d16f918fe4c1863e8c6b1f243058642889718d45c3431188960b843274307862220e215ec30708b20af238ccfab1f5a046c404467f89ae1f7a226c45106ce0b04226459d8b3a2e0230bc71916f5129e33f8b7c811f2e140478097094d18163e486170c0a190a3b7c76f1b9d138e2f484e290ab0d9421582e3079118be3178b7090a70d9439745b38b662dea428cb250ad9212e583856a90932ca42b5484788b2116c0b348458f96158241fcb01171120ee32085809073116439246af8d5e3e4241bcf4f04c120d62e883ec906320c45c1482f8e1a20ba419c97b171120c633386f50b5520be377858e81c7038c5b8482d8c0e1822415c4051709174e12385e7076a1bec6dc406580ca174c5bb479d9e760e163ce8f4b07091f5654b8fac8fa71f543e98168904f007400d86c516e11e1e5c18f871f1a3e9430d848906421d341be85210f0e127a40ec88716e51abe3cd8f2d0d5e09821a8cef306a23bd240dc4d916fd20667798bed1de90d464ad835116fd205e44285788f272e1c27b84e70f021d245bb45398a722de20afc79316e10566356815902be109240ac09302d5204e5bd8e0f0a12203670c8e2e895b2e1428384ab17ce1fca17ac2010eed09d613a82f51725024625280910959137671a84dd1c1e3862405c2dd06ce193a404c4c717250e567d58fad08be0e521a6ce25069a389a37cc03100720432118c22d04622e4a0bec17d0df22dd23efc4bb09aa2e140b58a910fbd2016583827a90073cfc7d98f4f1f4609843ffc79b1f211ff6433886d16ea06dc3f447fb90d62a940cf47f98a1a18d23facb850a0e12923f9cb850a0e12b2264c4c9150a2e123f8cb81058e0e7e5c083a517620e7a13dcb810fe20b2413d8b828fe32e0420b83a48fdb02d405787ed16f90cfe44384d0866b2dfc5bb80570a1a0cd401d833e813b02745b847e996ea13dc3f447ef8e6e000c0b547ed90ce19d42d147eb80060f840b547e9809207923f3cb070aed1f7e001816c822b2dc4022841702291f6e09484e68f9f2df43e588670a91029e116823101e1028605080a717251cc65c181690c821cc23e0c7c116f91f1633d824a85fb0bf45bc47b3944e1eca3e0c8850c751ede5ba817d03d11ed6433886d03cd134e024807a85fb1f2c24d417d82fa134c5c140db81b604ec17e47b3964a0bec57b476596fe136477d40eb926203ac0a2816c846f1d9411b8b7a8db72c9c2bd4233821e018c088422b9b9a373c115823302d50a9658182a50db30b245c1407b83ca01ec0f3468f831e1c4c0d144a18ba2) (ReplayFast.packedGroup 6 0x226a0c9c8fb03250c461b3831080d3019403445218a421c6a23bc07508ed26c63ff8782862f26c418b451d881e1472388c711067d09fe024841104fd26266a18d4113121b1219fcb7b0c4a0cfa168c2d1056906460c88b788ea71d4c18b49499e7e3ca44a4491192223eaa48fc82d1e7e247a4d4c8850f7a092a262c9a90f9908162628204876b0ed42b949358bbe24d41da49b19bf21d4a2d9cb7b165e189444a87130b6526be0f58ba703d1073e0e78768935710ac37646978d2e1da2474cefd11d110be5b88049085e044414085789353257471749a788220c924d2c16504e91c962a582e308561c9418788aa93470d94205840284ff09fc19248b7876a001445b822a89af0ed426b8dce890f10845c944819706121c5e58480934308c40b5499f8c1e27ac2ce49998f7a1836404860c9323187c31a46c19a86350436086c306b1263e4628953125d262e5838b8892bb142470844d79b4a25745ba44959f563eb41c584d709aa12524c4c005107107b634581ed02fa101a47bce251c4e09be13788f685cf033406380cb05cd25ce7088e2f0d4225cc1a642739c4a389c1a6827304de13a248ecfa3020a186c7c68f89080a24724c3c28711b110fe108843e92f3096c7d1414f9f563eb4547814f172923061ec8f190c7a3eac7d68f29106e135c54987ff0fd6230408245519de63bd443c855092e71b7c1da467f952619fa4b8cda516ea2ddc6dd86fb12651d9647488190ec925be77387d082cb350c0b28d4092db20744b3c0e301c2092a13ec0e304fa092a4b2cf351e6e0f741f28b9292c70d9407885d8902b2dd4024881487970d9407883ca92bf05740ac495d876a08dc2ed8dcc92a3392411d494f9f561d8c7d6494d9bae1da2455c1f31155252e7c38f251e5a180c4168b831e3218f479488371f0e0f643ff8fab1f5a1bfc3c184cb0fd61e724a4c8371e761ffc1c287828e4b0b8c0f987251155251e2798dce8fa33bec474466797122c1c3e8856083df07bc333493384ce0ed23b6cf351e6e23d41f283dd04611dae7c487770d563c747928f2d0c0620b47cc8b850ed61db44748f351e6e1bcc49989eb021524464888fac928b0ed47024943876a177a4a0c36508770aec21d43a59de63bd41d289711729065e79a8f370de6065a49eced31dcd065e4f581969277177c2f249399df623a478c49378ed623a2478cb0111e1171e2e38510926b37346e7822b032a1e9a471ce051c1e204c70c88e292673c9478f8920924f3ca43ce443b87960f1c16b843a924b39141024923876a381470c439b8796223c1cd49219e5a180c31e882d123f20dc30887ff1f4624767d9891b893e09e2035c06500d5245616e82b49223135426b816a8213232c580810891cb3eac4728fac8e5b072c34745219e363ca413885211e7510fe14181e6833b218443587b5172a067440242a9887e0aa2195c32b0e59243e4048626921b05a4483c6210c69189e44584cf185e130a101c627040618a41a18ec89207188c314484597122c1c42249019c4a20a471348ff8e1a163a39ecdb90e7a2dda47ec7c316f1064658981908e7b1e7c39e42218c221ffc11048f7905205aa1b8ca0f140e0dc247ac6f302d623ce79a83e11e6d1cf61da873d046d1dae76f8b7f1da63b9c3b542219f463e347d98f9f044209e23f5cf351e6e1bcc3f583fa91e3232c20647a78f4e1ebc0b648ef9c4a38ba476c19502d923ae5838b7890b7189c314478796ee174421e474d96fe0a6460485988ba72a440b6455192c205b2290c38f1e250df6290837c809b0ad4026816687b30f643a64237846e15442e9478387b21e1a082c3d902091db61ec885b0ed906ee2a8823703751b5e11b85510f0518a642d862883a708dc2a886d703a513162a88237098917ee42d85fa870f216c1c341a58aa20692313c551046e189a2f0c551046e178224ec551046e12723cfc5510f3d1d4e2a882370ea5179e2a882370bcd091e2a88246835315440d443b5846e0ed212bc2370aa2095a131c23704c5002e11b800b1bea3832190c3d906410df61ec837c91d3216c78648e7846e37c23b4c2371bd91aae42d8f0e88872dfc50585cd0b4d0aa622182a905f1092641186aa840708dc42d8551040618a4466824884f30f6413c876891cb1d8c0ca873691c738c46fd85de91c3009419e48df96062de23fac54b0fe92376377856c8bc7178c10248d996ea012446748d197122c0c42248cf96ea05e440ac4f903c9164e0bc81e488ef027c042816a88eb01cc01c881482ff11d423b839c82ef05fc0bb8592919b3b7440c8ede87b30f644668b851fee2cc47fc43d987b22dea466cff70a9a3fe2209ce1f09b909de150841316fe141418982e308560cea10dc22504ee169210cc219043603c2464c0b90ab520a6414827316f508de6f182371bc91e565bd8e111c3a1e52463c5671711230e01b816a91833cec45048bb8ffe3e8a022c417008919e60de86788bcb179418b4045808a0c921e4c3c917760f2a45cce2504de389a45bc2731bf2389c701880c916b2fac20148b382f607a2458cd431a821b0c3608b94915f159c5c3424f8aa2093a3e6ce051c321a8211bc2370f9a2df2456c7a91dd522ae0b380b30781065e1f089e5032d22a65be87cb0a91229e0be85b884033bfc1008ef31dea21e47688961069a22961028e2f1c89)))) (q (q (ReplayFast.packedGroup 6 0x219c5c18b130dee285c3f785690e821cfc55482548ad32de450b82b50ad2274250bc567171128565138b849427104434c86ce942317bc1df430f86ea0c3a504c3870bf9280e0c0816a8dc71b8c1274a0197062aa437b82ee91fb3b4477f88fc93fb2e243e58b07137d07be2a980ff03dd27ee2a582e300a9269e5c48b01134d21265c487d7109127e65c2818d0fe5087610e816a93eb131c2608b9290972e243e5884a923f3b4417a8eed0ed217d479685fb0c06247a4f8c1b31125276e34c8402921b0e1c17a8ee70be522460d9889085370a6c48641c7838e276a4f7c72709cd27a637189e78eae25324f1c87f0af1277e7dd849e8fab1f547d547d38fa618324d8cf1b1f0e148479483851e8220dc12889b083df29f453f81ee8a872c4c203425d96f6150c0c6825c84cb2dec2a18264901b2034492471d8d0a0ab2371c4e3129a1c742d745f38fa217ca0eac88703a912e65c2818309721b8a4edc1c102cd275602e803e93a31f2c43385a28d23256434849c59bf2380c4e28b788a2f28cc28b49bf8ad6313c2b049a196fe3eb427084950afe2564467ca5f0e99168e2d18c190af119be072811f0f2113864df8b7e829f2e24513853e81af035c2b38b8681af27545bd814f1342035c5c48981056a2e1c5c485070a1a2e145bf853f146a1d9a15ac571170d053e0a78567170d053e06b814f0a1a2e1a0a7cb7101ae2e1c2838b85171212a44ea8b7b134215c429f8a27170626041518a350ade3e6426f84e117ae3eec4bd8f2506f625fc7f2814f16f22dcc5bf8b750b86256c208804916f62c9c3eb888710121a8c3a686930c92072c39488cf056a276a0a7ca271f1228d47a38b750df63b2471d8b7b16f214247078da50f4207346fc8e071c3a38cc4a887a91dba2dfc26c800b0bda0c842fc8b270fae2dcc695888710121a8c30684350c8606a434985a5054203544b884e30cde21ac353893b129a283c50387cd029e24942f049bf9f5a125452a89590e9926864ea80d716f626845c38507170a15c44e8471196f62cbc38848578f5226fa381c7030dd2215a4eec049082204421c0c38116f5102620484211169276e34c88b4895312a45c349d9802e275e00a80190de127565be856f170d274e77f85fa935b3c4c315491592e21f34492476b8bca14245bc45e19da60bd477385fb0ed6248221ecb790bc210f23b5c4d90fa110f628485e4849b1a2c3db886e835f1dac5c140d781ae2dec5c3856f16fa1ef45bc40d796ee2dec4d68885087a2e14562824d170e24540d785670ade15c45c4824b0a7e260406b82a2922b2e1c5bb89ad049a1d1c3a287910ace2e22187c30f122926b65c3856f16f9204e5bf8edd09b2240a21ec43d0ace2e1a21ec43d16fe14145c344b5819e0654434443d96ee204c5c4824d130225fc33d8b7b0fae12d45c3856f0ae22dcc5bb85d1087a1832417c9810f221904417495d88221b3a47ecee70bf6274a409cb7d0ade2e1a2f9cf870ed23cb4300882d0be51b964928e0310250d0e5bf8edf068625ba126c24d16f626844ae8b89165223f4372856a92bb15c45c3440d881a26b41b2895c849b3c945c389a11fca3eec4ea8b7b13ae15bc2b889d1170a3e6c2828b7f1dba13645c18f8916ee2dec7a383391c7636943d08db91b86383c0e6800b16f237e42848e070bda345c70e824f1c66099c4a885af04a6380c2fc8813124a1eb47758eff0bf624843e88ee71da624ec12649d796f62e1c4d08b8913aa2c042b785710862275a1efc3df02d5275e5bd8b7716f228bc51887d713ae26445b949d78cf618345b949d5970e15bc5be49d38fa224824e8cb890fae2c9c475856a9277383c49d8b7a939b20042dd49a78c8210c24aec3d70bb1208e5a1886b0af109365b98d2b09ad0906126824084d709ac15647bf96f2208c3df86e70b7508e63d7851082eb08e40ba45e38c3e15621d5cb7f14160eaa2e1c4f70b8508162f1895d040921c644587450cf6202443845c38092269a1f0c0e30b850f761f083dc8cdf2dfc150866f0b920a9a4e4caa114fa160a4e3c7ad1dd504be097816c8d7719ec35d466b9dbe2dfc76988b71dce3b241a187d0880f05a433586ef080d17563de82490ba927162b984c491df1edc2bb47098e1216a2350c6a111dd270e40989248f4b350c41c8d408f471e8c3d28b948147028c5c949c18352099a4dfceeb137b3bfc3b449b98092104408749b79a861a146a047c796f21f1c0c848798fa223a443c8623069a179249dcb791bf2142449d49a18ace2e1a1eec3e707ba26824dacec9116d26a604f82d7078525ce141807b0eda079a490c8e7124125267978f3e928f37341178dce916f128c3e888e909b23b7c31146a19c222dec4b988b70d41246e4a38dcc8f4f3eac05e8fac8d5737343d38dce8be73c644a445f184b61e0c7d183391f66186c48d42538be2094a0e2c1c504a50c860e285f2849b0c8412645fb8d5617ea473c6ab1e3d1da63558f1c83ff07fc47341cd839a239a11dce4b047516be6ec87688a9f15345c28b310a9e2dea0fbc1f70b5d18363068b7c933326645be490f921e2df24cfc9a916f923c64cf8b808feb23c45c046278c4e2df2084c10917010e0e3fa8b84864713dc39384f107060c8a3fcc0c90ff126ce1ea854b06ca10ac05682e30799226e22a8a368437038c10d43678572) (q (ReplayFast.packedGroup 6 0x3eb437f86031362132c31489890c46345c3b58df9093904b62be897f1302154433d812d12e2093a096cb870ade38ec38189250afa36943d081cd00162dd437d898112fe154433d8dbb1b86253470485eb036611145c182bf170a141c2b38fe517d63eec15a8f4712f63c947028e1f09ba254412987ad1dd617d409684550c821e0429180d51d920c8c26c8ed1131a265c77f8ee71e6e3c4c1c385f2825b25ec1bd82b5170e3eec2b38fe5057e2e147cd84450ade38ec38189250afa36943d081cd16ea1bec4c0897f0aa219ec6dd8dc3129a38247028e1f09ba25443d68eeb001617ac12985f5105e2dcc443836b03662e0c2838beb188e04b44bd82b50fae0afc5c28b8714220dec7dd85671fca3e6c222856f1c761c0c492857d1b4a1e840e68b750df626044bf85510cf636ec6e1894d1c12381470f84dd12a21eb4775800b0bd6094c2fa882f16e60fd420481b31f0e2e0c2b285631e8e136c2a6804900863b2426c8ed11dfe3b9c2fd87d111f915364438b751c763d1c4bd8f2512fe311c3eb843f0e3217843358b790a9a19244c3890c8a9b07940be880716f21b1c2a6466b9c7624ea096c7810a461c9c32d88cb0b06047c337812d0f2220242e680d501fe1c5a073cb7f08560b8c01981f106762dd402b8b731a5627c40d981a90eee2e1c5bf80331b4a1e840e6800b16ea1bec5c2842b1a5606a4271894d1c1217ac5b988870366141c4f881f100ae01947cd8e3b1f76038c4b689a10cf61e04291853d12e23b243938e0f11c638141908e1d124a137476889510f523bac2fa82f50bf6039c49d866a81cf2e0c4658f871e4a239c490894b129e239478983d5132e215407388c88eef22d40df84111e263b243bb845509b628442a0872b111e024c0b5864712ed1dde6d287a1039a002c5ba86fb09c6253470485eb1c760c845c18b7f00ae2e144bd82e31f363d1c4c08c470a7a383c70e85ad12a21ea43bb89250f9a25c421a81fd0c82150425249778306230c03f85908eef3bac2fa83871f0e2e0c7928ed10eee3b9c3b4894b0fa23bd44bb819713af239448f49a188b6116434c49878dde2022486c28708c2201c49d443f887e2dd247ecf8717063c94473892112961c644a78f130506055c317482f9e8e22d40df84111e263b241c384d91da23bfc77387690fa2252a381c57d130225fc2a8867b16ea1bec6d287a11b76370c4a689c512e2093a307cb8505c211641c1455196e615f422282b50fae36943d081cd00162dd437d824f09c6253470485eb170e2e0c4bf856f0c1a28c4508897b130202c43818e3b0ace3f947dd8f471e4a2de424186ef105e203c40089711c1e38144718e1d09ba249411d87ad04a63bac2fa854d1276266c4c9860f1da63c4c79b85511219196e39382ee8afb2e1c2b782b512fe260433a8b7313a22de2222cb87057e2e14283856f17d60ad44bf898113e22dd433a8b7313a22de215fcb870ade159c5f582b512fe26043eb853f029e115451a8b83057e141c4488b750cea18345b942bf856a2e1c2b3814f1706260429f82a317d615bc7cc82bf038211145b88b730ca60efc3c58986888b2dc45c381c116e63b244c0853f0546053c7c48b83146a115471d8fbb170e3d1c4bd8f2512fe311c3eb860d086a194c1df874101ca36ec1438b751b4a276437d88910f4207fc254850d1b86002c5bf8edd049e253426c89711c1238142f58e1f09ba0c844a889c50bf21ea44928eeb11f90afe7cc8b79056a2e1c4c0856f12fe2dc415f867513a22dca182cfb304f3127c13c42bf856a2e1c2b7824f0bd2073400589810ace14fc151814f1f122e0c51a8455164e38ec5f58fbb1e8e25ec792837b12fe311c3eb8b751b4a1bec27881b31122138c4a684a90a1a38245bf8edd0bd60afc4438b72857f2dcc30684350ca617340728971077e1924702886b0cb6275c70f84dd12a2094c4e289250f5a3bac2fa88fd102a012420882bf02fa0dac1ff857d0d8e11142dd42bf96fe104445a8699057e0c142e181cb12b60a6247ecedd16fe3f9476484d9134223f2508c5710ace10da4f7cb770412024432346cb96f6221c36549af96ea084c02181ec92af2e1c28384570a45081624e8204926338443a948c3935e2dd220ac651094d0cce764881284f30ad413c422b96fe0ccc5f482e8844710545b8421d9b9a373c1158b750a5e2ddc111821c8db72e243eb86da91671a2c03d88c290cb084c02b82068ef32dd415d864b11650dbe1b788628be32c9c30c881e8a9b2de458185ba8973255c55d829888bb3e6c2f88b8480670c4c019444b8d6625ac0da4033856a159c5c48b7900661154422844b16e500ce2b38b8916f20ad401989fd130225fc33a856f13a22dca019cb7316f200cc2b38b89056a11744338a1088bb14f45bd444b92fe15bc4c082558cea2742019c0330a7a2dea019cb7301c62e142b38b8916f22c1c4338255056a14343288c19006625fc2b786750ef100ce422884b109215342f784b90f360b8c4e88189095e04a439f8675026a21cc4f7844b05c610ac0f8833d12b61d9c353893108ba27dc019886490e710ac02b805d03e60e6a432c1f308051b465c48b010c82158223fc87308fd15a6151886484ab2dcc5c18b7916261bdc43382b5142e1fbc12a85690e821cfc33a87910da115a65bc82b5142e15bc4e8425596f2) (ReplayFast.packedGroup 6 0x220e5c184f107e50d3e507834e8efb2ddc283877c90e3072c46d83c88daf2dd40bd820f118518ce5c48791108907c65c282e30c6505660ac81f08cdf093c33742378dae08dc5ba404196ea010403d47a5819603243d28b72865b0dac19682f283ff07fc6e681cd0f4236946d18bd91b9d0d865bf895b06c11e065b88b81081e27fa32bc0e30cad112e2258b828bcf1e045bb4205840a2de2203c407170504b62f3812c8ad302c42b445778bce15da049c093170d1d2e4388b728bab17545bc42fd8e960bf22c5c58b1705196e278865a882b2df44418414897312e45bf422384462e1a432c86516ed0fa61f48b868a8315045bb491f86262e1a289c51313f522464488b86922b27445be490d93ba2dc20eac1d516e5241e4dc8b7091ff27245c145c38612170a411c82316f923f62548aca8bc32e242bf8c490ac1130e2618b7c862b1d142f041b1862a06c22d1c5a316f9145e4bf851684fb0ad413e48e392fa241a0d3c1a71e691a0e34180e6890f121c1e5485190a22e221dbc0b501822e2459283b69193159c5c348a38032005410e488f803e006c10e48778a960f0a439c9191d9121b65c2854b07d520be15d83c88e43121439081ea8e7b21b45be4331867600ac198466d9706289c581866c8cdf1cf433747018da22e0a374c2090356228a169c9bf17110ade15b82d28d771c0437486ba89572e142578bd309550fc61f8880480c301d4030825e9033282c5b947e7858e12020d3cf370de6069a3e6c7cb160615fa390c02f0e4105661898b7e82af05644af815708491ab65c184490d5a0bda1cecb81081e02641ce4781840e082402b8a028eef0b2c1d141ab841200a40d544c3898630bc12543a187aa0e823b1c7631711039e07386968ec72124626878e8e2f19045c445818f962c0c2c0401396f21f2c5bc86f710ce004a17ec09d05f9162e37b8b030b151ace61a880708c107c65bf842b03e10e065bd86b30f7a0e02381cf2f0c0620b4308848904820df424f8fb31f461ffc41b841b871e3cfa174cb7f06d6106c5d782e887f32ab41fc4683929a14bc34b41b983721d245be466f9b722ddc5ba8da30a5e24ca03cc079094919ae1d68f348c530b6410480290e4517ce5c282e310ed17863ee829e8afb2df43e5863a8aef04b4492456d9e7a0e122a8c09d0e9615da2a6c7e716f1126e24d8b7887cb1bdc2b643dd87ca0f72225c80b0b061c9c2254541841e060410444dd8e92139a24dc7cb10ce126a262c09902bd112e0be86f703d511163da83f583661a0c5bb43e98a1a224219ec7cb02d2190437786ba86471c9c27342bf96fa218443f85a484af2ddc0d9850d10c9024e28680928447141c3c041fd96f22c4c3f78640836b112c4b481b483db2dc420b823281cf17a45bb8dbb1b8627a2050ce030f2a387c2d6409f80ca17440f84093806622445ba40898a960f32025c2b512f60dec62387d7170e3eec2b3856f17d63f9415f8b851f36141c0738edf1dba10ac171803316ea27c40d98b831f0e093c04987810a7a148c707804b1d9238ec0198b750df63694271894d0f4207347048e0f1c3a16b44a887a9001617ac190872712f60b8c2158f471e4a0dec4bf8981188e1f5c00a86f3111e15043208a3111f6027c33d80d512e20c8c35388e3132e25644928f1313ad012e0258019003e02247648e3b00662dd437d8da509c625343d081cd1c1238742d689510f52002c2f5832112fe26043eb8a3103fa249404f87cd0cf625c2044c54104ad012e5c382bf170a141c0738edd00662dd45f580930f023b242b78e3b0df6369412784e3129a1e840e68e0912f614f47078e1d0b5a25443d4800b0bd60c844f88b83119606cc291872716e23e1c171842b1dbe3e6c2b38fe50aca158c7dd82b506f6311c3eb864701121c9c5ba837b12fe260462387d70cf622144b68579049622d414382230646012c068864103d902264b888e3124a07f450885410b061cac1f4873910ee131c3b1818910e626bc19e80890141095e1cd83e883fb1c9c764803316ea25ec2158f471e4a25fc4c087d70c8228c447d809f01aa0c8c353898d132e256c79b8f13067a247c02b894e813f18345b94093970e039c76e80331b4a1e840e6800b16ea1bec12784e3129a38242f58beb16e206c415f8b850a0e27c47c38b8303663b7c40c897b05c610ac7cd856f1c76159c7f28fbb056a3d1c792837b12fe260462387d708aa136c22d8459134228442a08a13115606fc395888f1d92383c78983211c3a2dcc2d689510f5217dc1c382571b4a1e840e6800b16ea1bec271894d1c1217ac1908b8505c63e6c00c88f3013e024c4a78591067a247c0fe891484af191c461817d04ae19ec47f860c84af2dd437d8da5049e138c4a687a1039a38247078e1d0b5a25443d4897111c6249476882f50ed2252c49d88b681cf039c5b8412d849e17a46e1894d1c0a095c2628b7881cf2e1c15f8b850a0e159c7f28beb0ade3eec15a8f4712f60dec4bf8981188e1f5c0738b87057e2e14283856f1c76159c7f28beb1f760ad47a3897b1e4a25fc4c087d7088a15f45ba8da50df61e840e6800b025a25b433d8d2b1b7606a46e18971129a38147048e1f09ba17ac4a88253138a24943d68eeb134217d43c08ec909b23bfc2fd8ed112de34ac5b986fb1f0e2e0c7cd8b851c76239c4908f2d1f56))) (q (q (ReplayFast.packedGroup 6 0x6cc29146d38bca1d4c274c6d309d11d9678a8b810c5a2562175c0f705d51d8e5bf84d91dba3b243d48eeb1dfe17ec7928ed11dce1f4415a89208cdb2e0c5818a270cda05b461d87f8898b2dc434c84c48cd32dec3de88870cd11c8e7d58fad153a13246e68dcf114609744728b750f5e1bec5bb434386861d943e846bb8ace2e22350c50712f91a0e3a485228c471f4447488cd0c4519c65c489850ec5160659285808cdf0ad43c145f797062c0447f431b85462e22188c31b062117d65c186ef0ce116165ba80b5015e2aa42db85848bdf038c2f7824a8bc73cd44f08f368b4f115422485aa8b072e244bd884a89db1ffc4bb44d787d22e0a250cb771b7214bc100402981422542012c0250052079a1f0c66f0bbd028e0518b7687830e6c257436191ba2e0a18ec4ef170d0bd62fa85f7119a3baa176c4a116e5099e127826685c31a5c1274269970e13dc273425f8d422492100cdc3129907765b988090bc605a20e3c583170507065c080f1073d06ee05880b701821f7435d41b783561c8c10441ad8e761d244498b74831715c42b7824a830f27e45c284ab0346063c03641758ba2283c56382f281c306f4449408b822208cc459407d96fe282c14d88d5027a169a034c06916f101b62548505030e2dfa034cb7301c22df4034882f1a5606a42f481cd001636e46e186831c1217ac5bb888b01c638ec5c2854b08920ce47cd87cb0c9a2dd4278806d104e02b46fc80a11c06254412981ad036e062c0ba817911861ce40dd8edd138a15cc49287ad1dd617d40e087471f76148c25485030116072c76e8eeb16e62dfc2e88fe501c22df4071888b0f9619345ba84f102f206dc4618173003638ec5df82b507fe10042b185490dfa3d1c3fe8b070f223b2426c82f31da208045058ee70bf63c941e387d112420f541ee8f8900fa1672045c4490a46140c27d8b7f015a152c1ff84010ac602241e083db00ea0f84045825e83832dcc5bb80e116fa222c13e41ad80d203840368b7316ee037c41780dd177e2e142a581f302ce1bf400082e1038101f630586d080db20bc69581a90bd2073400580691b72370c3418e090bd637e405080e11c7625441298b7d16e62ddc44580e3170a152c22487cb0c9a2dd46d2826703ba0a1c68b84d7138a24943d681c7036e062c46c87391d922dfc76e8ed109b20bd42fc85fb050e2dd42788da516ee222c6dc8b850a9611240db818b02ea05e40f287391fca00bc0798b7f1dba10941768d410ba2136477381a309521f440e582db11ce0bcc10e816b1416127445c807d035a3c947a385e50b8a3cb440988431f76180c31e806c83bb01a40708b7d01c62ddc3e585710a91071e0708b7316ee037406f8b85063a07cc0b3800105c20c445c081c196fa1f2c44580e3056a0ffc13e84350e8a19ec14d87910d9a1a92036c52108b901a60708b7d01c62dcc06e8b850a0e183c0c681c7105e2de43e5885110ce0ec44a080e116fa2de45c2844916ee183c06f882f0f96038c34c81c116e62efc0568015031a152c3f984ff0a7a21b428388670a4613bc27682b507fe15943c5866102ae09a40308069088e01b40ee836092830bb40d585710435214606e860f170a112428381c716ea13c429143b196fa222c1d8482f8ace2e223d8ce1d1c651eae198839a8c3b2dfc76e84d912dd109e1cd8590877337346e787ab0f622e52132c427079e0f2212ec7b9077108361b2882e83df1f5c2bf41eb964e124a0c1c1ef16e506062a785450afd028e0c0820f0145020602b82130419017e5bd818d0356099412e805f030501f603e808103d516364288b8888c305b4124861d103d049e5bd88870c4a049a168cb790f96118215cc2b905a1160e2c18c1f0b1920d621589408a4b153c29244e9917226221a6c8b909d20d320c3c83516ed01a65bb81870a6606ac034469f930a1a7a298c5390a6217820adc15b013604322f3c2190bcd27265bd87d7067d24ae160830e907b2e041b2868889e70a8c428445d906e0e14136845c8743373c6e68e251c4e240441e84f281ff2e0404d83a081db03fc2a980ed02d906d60da892a8db31bdc2c24429970214e458186d90119043e5b8828710ce10a408749bf891a17924dccee710f31f4443c8ef4935f11e439a498d9bf215cc4c3c24f12e11236480848c84ab09545be497d8892148a4bbcfa30c260c120a5c5a70296165a314cb77170a0634283860f015a071c31443bd88aa289c1de44b3970a13ec25984aa91db0dac45a41d596e6282c0ea470982fa1bac40a4705970e25fc4c085710ade2df43e588670cea168c5b946e99712289c468448d8a120d345bd8003117205aa105ca930e11028e5bb8209175e082a01cc039012e1234051407180b601c412f43b98e0a23b410e40a996e6174450588950c4a155a051c0a90145069e1dc8003034d0f1616d83d10789060e374818302d525b65c0840f07c525864b08b888ac31904468436986d215824b4cb8912fe1b424b0c641160617823f3c3f30fcd212629c8531109112b60c184ac87cb2aa41f2495f89fa142c5c945278a72149c2bf489d83962272176cb8508920bb21f2c3e5170521465928851186215ea43cc7d110f225847794959871e3cea3f3cb8302d610943f3458596ea19d42c2493b8a9622aa162cb770ba22b04162434f957a0d3a499c40916e1) (ReplayFast.packedGroup 6 0x222c31d4769914e10da130c90304c11d964de87750ed11c9679686ed900609e235dce190bd119367cd87ad13463cb41c7864c8cc73cb4326c5ff1e7e18b64168271906e13b2130c62d04e23d04130863f84a213b231cc5011e4a3ca22e9ce3b16ee2dd437d81cf128a26342f4456196ea13c436b40878ac22e2202bc21300ae021a259c6eb1bf60282251ced10c5112864e488c688e721ac1c4446f9da6128a20ccb7d0f9619321edc417085109c61388764879b00cc0d88b7486f3138c4a1882712350c3e3318b8880ab141c02a41c9917e18fa0dcc12903922dd40dc8b7684c720d4789424396ea13c4017422f9f562a6c7d641e39e4a1482067c0cf1035045e5c489830f1d04464e980750bf502ce12784a11b4902566dc8262811326f43b48075919a3b9a018c185096100362b786bb16e62e1417184490a0a18e4259831301122dc4006803116fa2e1428283130a961e6c5bb81ad0ae224545bc403196ea224c141851f0aca1b6442e400d970a0b8c2248931001a10942a5879b0e72063c5bb8b7d11160c4c28281ad085607dc018809500ea15c42e9409588560c4c5be808916e2038c1788b8505c614142248931001a1094018854b0f362ddc0d6846f08e60ad42b2856302ae044408b83f7013a02545c28449061e14142918b81062607c407088eb0cf21c94059897b1356167204ac5d316e902265c2850506262df42a5879b16ee06b42b8862716f101d65ba84f103c500c601888e0801b2dcc5c283130a9611243cd8b770a0a07c42b78b7d035a15c42b38b89001a159c5c485630aca15c45c2854b08921ce40c7879b08560c4c5bb809f0a0a0f342b78b7d035a1e2405682e309660de4044807300ea0f6c2e98b75045e2dc41bc80690506090c04a400d938a2e142a5879b16ee2df444581ad13662e0421580ad001a0c3c1ba897b05961bb45bc8b070f962dc41d7827d0832100a4e2c16701c22dd448a8b7890bb158c5c9424384860ab22e9c91516f10f362b78b850a0a0c4c22481f1015a10ac171854b00ce0f340f980e116ea0ddc5c4879b16ee2df40d68b790ae224522d7c745112d135e22a8a2709ad16a62b78b8684172e142d4820b0ba5093e127894d0b5e217413349a39e262e047cd83d88bd337e45bc88a50bd21424708894291df1ed4477498796ea13e4126497d8f7a1f02464ca2711922e224bbc04f057525c67a3838f0bf20e1c2fe882d0c221224120837d093e3ecc7d187ff106e3cfc79689bd138e229470c8e03129a370c15745e78bce2dda48ec5ef0ff11e0e4a6875711fd096e12d891d0f0525be215801905ae08322f3c3d507a2179a4b4c42b0602268a4acc9430eae138a4a0c213041e20d2499cb8106ca1cd207cc45905be03e2498cb850a0a12aa36acaa90da9167e5c08b130b3d13465ba8aa909a1207640e85a4924b15cc3ca46c996fa1d1c31346898ab2036426145b784ce250a268c5b70b590cb6364832c87c72dec44284d080c72e041b283e30d12018c0b5479b8f362e12490c7cb0ace0ad44b048ff835225342d7885d1381098e3dc8dc30b5e12846d289c08053098c01448d989e615cc2f586eb11b123a627985730bd61e5446c458f8b1e2df20d2c7b903491da6780876891cf3c0447345fb9e0217ea3d6ceff11cd0bd63d682f491bb1eb477647a98f520bd2314c7a91dd908ee718823a8bd338c449241ff83fe381a2efc1ff1c11002e0ff800a839b07347034573839a3822279c1cd001508de11b857289c708dc2ef44c5846e3812127c24f09c50abe12785e8835306a4271402389ca137c2968023055d017e02f8b76883f02cc314401180221312102c4f3171104b6096820483d7107c0f5487990f22df2004cb1f00111d4e3a98b868d431a845c3406d8a0e01b2070c0e1170d1fee2b38b868f9b1f345c44429960e10a23b6cb0f0ff50f961f28b828417082c5c240bf817e25a236cc0e3126505d60ba8b7e837728c40dd432d89520cb234bc0e71712159c5c340e78d2e1b6471d8dbb03fe34ac0d480e70eda38240e289511bf2028236cc56f170d16b65ba88670db108a671d8dbb03fe2dec7078229049e071407385ac8f6336ec0ff81cf0eda38ec0e28951130e1ec234bc8dd16fa1a5c39d82b5122a2dca34bc8dd1c7636943d081cd001637e470385eb038a25440508697049d23762b78b86805317ac01448d992a20712014c029038916b62d689508f7306a42f447b19c123814209479b831a1e6a375cb7b1c1e14243d8434d9202228c3dc834c8ad31ef405b873f0dd615a23b6c00b1c1217aa2d6ce091c3a16b20f5cb8908aa211c2968b8503d62e0a114ce0f16f6002c2f685eb0a1237ec70342278eda089c1148964916706042a58a14914f159c5c34281850e0a042d142c596ee1d1416248798e8a133a162cb7711160b123afc49d0ebd21b676e8ee716fe21e41a18ec890a3350c3618d408b0f161c5ba411396e21064089484389522b043a98b768ed702744534009957a00223afc76b1261085e0be81b3042e1d7c27888c28fe7159c5c347f18fe60e123f0cb8107a21fc22c7c7450b1e1f842bc42718c5a09c2417c51702d1129e2b382b513f90a3e112828f094d204e6dd81ff0016073c70485eb049e25c4702841312a2094c2fc85fb1dfe3bac3d689c512491fe621581be8fe73c9438d475389e2)) (q (ReplayFast.packedGroup 6 0xe3c1b2838705861bf42fe8f2d1a56042c4168f3f09c620dc2f2850f044100265bd85091c1e0ad45b98d17055e13cc2f68b850cd227243e588870d2621a45c3856713a23e245c18fe5164e3e645b88e3b1d920c847a38beb112215a44be878b1b763eec07186510ca620246e1885d061a0a8c3408b8106f604ec293857f0ae6103c0f487f9107a2bfc37586fd06d61ca45bf8edd043a2544695810b00122adc1d985f90ec60a9c4e18381135522465c38f471c762dec2848e0f056a2dcc68b82af09e617b4764832113921f2c5c288870d2619a42b389d11f122e0c7f28f9916e23c945ba8da50c7606cc2b985610dd626244a887a913d238ec5bd85091c1e0ad45b982af09e617b4764832113921f2c31d85730dd625443d48b8716ea06cc37d8da517d63d1c5c2856713a23e245c18fe5164e3e645b884a71422268c7dd897f08aa28d426b8653086a266444887ad1b76039425489d904ce13844a289c30ec527a65c08f15071e103c1b283870dfa17f4695810b105a131430889c311d63cb479f88370ffe3e8c7d98fbb04f10d6e47b835b04e9125676e8ed11dce3c4c79287a911d60e1c1bb87d1002a030c47a84950cc5132e768861c85b33eac7d686ff09962622126c0650ba20b62109c043042609324e4cb890ace2e1a4d2c8a5134a091a3d6c7bd110e192231dc63b039d180e79287ad0c0518fe5bf84d90c3a3c944e987ad0c7a3cb441b86010c7d26e647f84c51a2d089e5ba8049044d26c65c18aa90e7e1d0439848af89de1a82401cab70e9901762a58b7f02b20b8c215805d11551e7e45789a2840b0abc6e186810f3e200c102450f9da621b428748e79f761d8a21dc3650856095c051843a91cb270c33148c19f76198a0efcd431a821e9435f816103bd18f6792863c8f4710ac0d888aa8ddb01d41bb463d8c7a01d479646d79e4a18042fe8f2d071e3c4c4754439848e256203ac7ad00ea239a192c4390bc60c92117c7d5045e2e5233fc8a50cc70bd416183870cc513a635d88a509d2091a0c1c371030517567088edd16fe3c9435d89431da226e477388e71e5a18f2276c7a709d90bc67928f2d0c023e6c5c28f87105a252c17887d089f3345c1278267128a3e1c4168b7f09b23b245b88edd1e4a0ed47688ee70fa2239c79689b109f20c167c38b831a863504413816106090bc67c38b83002a030c47282f08a4b1b5424645159e4a20dc3ff825b1f460e1430d852104f20ccc7d9875f1f563eb441387a50cfd102e4df833287fb272429043779e4a3cb4300882d1e2623045c043258f461452113c2271e6a3cdc4f286d70f6e1ed447a80030ba90c1635f894f05e3065c37642c39dba2dfc4e389e8841f20b476e88ad1e2a3e6c5bf8f2513d23b447968ee71e7e117441b871b0ffe1f447d180150186186c472830481ff103c1b289410426083c29280ff114107a607182f0822b0ddc1bd89fc811f221c0ee407f88160d945c2854b031a01fc325864705b60b0c04783c907fa0c9203fc2090f6a086a013cb7516e2012432381e9040e23bc03f809d02d6009c08a4a1388560bc21b9c5c11b750da61b9836886ab0d54402487f9c32131443f8944941f0ddc1bd8430940726044c843439da63b9c1a1485b89b2216a4f1c86113c522864b7816a89f31d7c1994301906e228213fc30117020d942088b7509f21bf436b82c904fd22863ff88a102090f1e21083c691431c6c45049fb803e007406740c38186031443446d5819603344344015802a005c06744bb9702103c17e878d0eed0bbe5548b850daa0bbc25d844913f1155644388090aa927c65c28b890ad619942a780908eef0bf43bb83e492c32e244c2896093d313644de49e7907a1bc24eecb890f9619c44b049d7970e141c224875293a32e24593878e869b0d34769468193ce093a1c0cb7b110e350c4288681070127262f28332938b34ac410415b82b62dc240ac479102926ae4a284c50f3e36943e08dba90ff223c4c448219a2e099c5b889430da5001e430887f1042001a446cb89164a22324d1c829103518b635d87628c073cb4301863d0c5926362b389310b4916065c48a2705f616021dac3b50bd124de3118f188b7303142dc484f9b861e0a33ac84f076e19d2498c7cb17111aee70886ba8e171c2c40f4803898a1d5c4a245a5856a15bc2d2434d90061792130cd2b138237e44a1423b928a08ea102ce19069907e678c8f2d04c104865c28b89040a07e409082fa92071f4447345439706232c2a146af9da23e8c3f886ae8477384470c880304751d964e38764869b22941a685e88f3738443cd8b7a91d73b443f848e18b9a0a6a35dc9450d7522fe4a283b491133b7c769893702223b9c4738f2d0c06222431647f191ba02223cdcdf90d521e6a20dcfe51e2a2e0478c8f2f08361c0c41b8f8904da096c4b087f0914f159c5c3485d97121e444fe48359bf2380a376c6110dd920a64c089fc90370a8c29f48039bf2250a3cdc5e9069a2292227cb87089e0fa215bc2b702cd1e3e5c48a270f99034e5bd80ad105201c4069466d97f2139a2dcc0cd0cd90a962dc82d1013a0a923c4c7f31fc9072647c81c8863b28bc5198b83170e2e1418e81b90d410bb644582ec829f229c0a747758f9637e4701863b16ee36ec37d894d055e370a31dc88b0c76369412741a98f7206a46e18da51b76) (ReplayFast.packedGroup 6 0x2e0c0498217105206bc6dd84d91c763b246d287a109e618ec2b985eb06423b742fc853f124a254445689d31c223eec7f28b8716ea2dc40d985611f123d1c37d8f991e4a0e3c2fe882d1a56270435d8ed10ec618747d58fad0c7a135441b86c504b60e142908333062e345a12ec4950d76099a12bc6b70721085e2b38b86812727245c281a10a2e2c1c5c38b7116ea06cc5c185611f1238ec7648da50f4213cc3e58b730c7615cc2f583211e8e1bec7cc80090ace0c4c7f2882903323c4c10b8c190ca6202468b89a3054605cc7088925030225443d483871f76024c2288d2b0f4637e416b8e030d8a386412384e30bd23b444758377116e1d7c2f28dbb1c4e1c3c2c74217970e2dc44e487cb00122e0c5838b8503323c4c2b388291fca0c4c0d0851716ea06cc2b08f891c763b246d287a109e62dcc31d85730bd60c847a386fb1f323eec04984d708a2114c0c0853f1a561e8c70889251bf20b5c4a88e031a2e1b143d48e19048e0e1c2f48ed111d60ddc45b875f1b7606be33d84ce83433b245c38b7113921f2c0048b83160e2dfc5c281991e26159c7f2831308560f3476f8b75036615847c48e3b1b4a1e842798b730c7615cc2f583211e8e1bec7cc8fbb0126135c2288453030214fc69588ab1c2224946fc82d712a2380c3628d170f5222b470c824712b20e1c2f48ed111d606bc77383770bca14943e8419986260f345ba87f901ba14b41f4415d97022dd40d98561081e0d944b786fd11421bc412b888b0c9104ee2fe8413105a254430881510e4901362b38b86801301344e4813b17022dc40ae82fd16f62dcc207836500120ad40c4c6f716061e2c48a8651025226c40bfc17f0d41057615a8e3b13922dec0268b73170e04ec5c08b711a561ee40048b8313ae368c47f85730dd6254446c8f891e8e3eec1c78f151e4a1e2c48a80e3025220d43fc88af0ace270c0a88ec91fca0bd47968ed1070e180479f861d105a0c020a8cec916fe3b7426c8856827701345bd89c9170e0ad42b3813b16e6280c3c5891504aa194c39f831d0c6504ee5c389c90ace0ad40268b7b0f9604ec38285dd16e6280c12a413b856a2dec026897d04522e1c0198edd16fe13642fc8dbb1392159c7f28b07001238ec5c18f8908920ce40a88da30f422dcc09d8a03122a3eec7a38f9b04aa093c133897f11f215cc425887b0dd6153c58e895107d61d8c4e189451b9a373c3b7825d0ea21eec245898e82a32e0c5c384f103661a8400440d9904e262405e84ac8113280c3e584350b5e1904319405782d60b6c1e0404d970e2dd40d98b71009a13dc024843f1c7636943d082b513921f2c5b9863b0ae61bac4a888d916f6159c7f282171f36002479283090aca158c02b8b811e2a0e3c1b28fbb115e088c5c18f8708aa26843e680891bf2380c4e189691e8e198a044c7cb0faa1c640cc86d9077e0afc43582fe80af01345c38309056a2dd40048b7b13921f2c111804b0cc9013671d8da50f420ad44e487cb16e618ec2b986eb12a223645bd8d17170e159c7f282171f362dd437d80091e4a3b243d48f4701b22e0478a838f070e17f46958fbb13ae2e0c7c3882d04e203645c0838f1e4a38ec6d287a1056a27243e58b730c7623642b986eb12a23b243d48f15070e17f47a3800916ea275c7c3882d17063eec5c38b711a56158c2b28b7b1a2e159c7f282171f3606cc37d850705c61fe44d0852309d6013400b801b00f2253c29d8611136e09e44d58fb313861aba026cb8716ea002428381b316e203645c087f91342148c2758b7b16e60ad45f5842b03d21eb44e487cb110e24744eb8f8717063eec695838f1e4a38ec6d287a10c7623642b986eb12a23b243d48f15070e17f42b185651e8e345c2b38fe5042e1bec044842b03620b8c1b2840f0a9e1cac0d083cb057606240ae804300ae1be41c6804c81131a8c0448ed1138625144dc815104cd02264168b81071e3c547cd8e0f16f63c9431480891e5a3cfc41b845d0ffe1c6c7d188b70c3609e47d986ff0f4e26241ea843d10aa36ec05c877b07c509c65bf8edd041e136445689c3137a26ac79688270f4a3cfc3d3827082a30dcc4c440d9970e2fac5bd8b73110e27242b382b516ea06cc00485070f962c1c50189d71706012c4658845109619942ee887b0da228c458e8323101226641df82bf01ca035406c886b12521a9c245897512d6054417c857516fe1bd417182e901d9085e5bd8b87042e2e0c110c2b50ace274210bcb7513ae002209dc569140600cc5bf8193105d035e10b879680133e645c28b7b13921f2c5b88e3b170e3c9415a85671fca27445c18f8916e619a415780090d2e3d1c20880d70ad225f43c58dbb1f76038c32886531b862174186868117023c541bd8573071e25a46fc86fd0dd6380c085895111c9035e5b88009170a0ad45c389c90ace2dcc2088f470d2e2dec68b82af0f96221c349866913a23e245c18fe51f3214247078e3b1e4a2dd46d2863b036615cc6fc85610dd6380c4c4895113860bd409d8e3b16e627243e582b50c7600245c28b7b170e159c4e88b8316e237e470189c31a2e0abc2b986eb12a2221c3498b75036615844c486fb1b4a0c247a3866910d23e247f28b271f32383c50889a31f76115426b84351a561d4c76e8dbb093a10f406b89c710263b4c43682c90dd904ee5c08f1504fe))))) (q (q (q (ReplayFast.packedGroup 6 0x25443d48b031e8e2e1c5ba86fb1f322dc4792815d16fe3b7410b84d90a2e22b47f289fd13a63eec0f182130bfa20241a38dbb02761aec768861d0c7a20dc136825b070a14841998d2b0331084e4e487cb01262e140ae8b7f042e2dcc7dd84d91c763b246d287a109e618ec2b985eb0642053c49289510f523b7445689d310523f9428b8f4716ea1bec7cc8f25035e36ec09d86bb1da21b5c30e863d106e09b412d83850a420ccc0cc8d2a83c72dd40d985611e6e1bcc47987eb13261bc437a886e83332e145ba814f1c22002437d8da516e638ec6fc882082bb2e1c5ba8b710366158471d8ec91b4a1e8427989c90f962dcc31d85730bd60c840498b85029e24944a887a91c223d1c37d8f9900123c942868567094e3f944bf81991e260e1c0ae8809068e36ec432813b11ea1aec2fe8ed111d63cb479f883704da34ac0f18b750df636946fc882083c726d478c8f291e760e147dd825a82bb38ec7648da50f4213cc4e487cb16e618ec2b985eb0642024c5c2814f124a25443d48b8716e2002425381991e260e1c4bf856710523f942868b75036615847a386fb1f323c940d78dbb10ca23d42fe813b0d7623ac7968f3f106e09b40ae8ec91c76024c4e48b85029e1f2c5b9863b16ea1bec5c38b710366129c4bf8567105206bc6dd813b0d763b442b080090a1a219447a8b031c2222cc6d28f251e763ca40f18df91389078e76488b703c63c64131833282bb0e147dd825a8277369413340939c763b246d287a109e627243e58b730c7615cc2f583211e8e2e1c5ba81b31f3200245b88f2517063e242b0809317023c541c78365081e1bf469580cf023e3b742fc83870bfa20b44538fe51f7604ec5c38b7513922e140ae8b8308aa1d4c28584fd146a2dcc51988091f762dc43e580090126229c7f28e3b1d9236943d084f30c7615cc2f58321036615845c08365081e1bf4067811f1dba17e46958f891e8e3e6428487ad1a2e276439a89110a6a14dc6fc89b71c06028411b8951114a1d8a09dce11124a25440a88f2d1e7e20dc3ff8fa30c3604ea0aecb8716e227243e5800916e62e0c04988a71fca3e247a38b81071e3c9478a8e3b1d9236943d084f30c7615cc2f5832116ea06cc2b08365081e1bf4067811f1dba17e41c385fd105a34ac37d8f991a2e084c0498b81170e2dc40ae80e3037e10b45b98d1706ca1b644e487cb00122e0c4538fe51c763b246d287a109e618ec2b985eb06422dd40d98561081e1bf4067811f1dba17e46958f891e8e1bec7cc8b85164e217c41e86c50de226ac1238283050a37e42098395076a25444734213924a25440a88f2d1e7e20dc3ff8fa30c363eec5c0838f1e4a3c543d0892512a205447968f3f106e3b247cc8b8504b609e41c28fb30e36042c30e87a51da2068612386ba82bb2e1c5b889c90f9600245b98b830126229c7f28f891e8e2e041c78f251e2a38ec7648da50f4213cc31d85730bd60c845ba81b30ac20d9420786fd019e047c76e85f9070e17f44168d2b1f322e140ae8b8106ca103c37e8b750f962c9c3d6885f13cd0576708892512a205447968f3f106e1ffc7d1861b1f7604ee7648f99170a38ec792825b04f20e147d9871b1f563eb4085861d09aa2a443d28ed1091a26e4406411f9702057406bc0e30ff1024e5c38b7517062dc40d985611f1238ec7648da50f4213cc4e487cb16e618ec2b985eb06423d1c37d8f99170a024c10b8fe510523eec06b82a3086a36ec08f82131c763b246d287a109e627243e58b730c7615cc2f58321034213640498edd0bf2047c7898387170a2e0c10b882901ae0a8c21a8dbb146a1d9c28b8809170e2dd422a88431f763f945b881b30ac23e247a386fb1f323c943d689d904ce23d427089450275084e492895104b9047e4e487cb16e62e145c181a10126085c41480d7054610d46dd8a350ece2e1c5ba845510863eec4fe8fe51c763b246d287a109e618ec2b985eb0642136476e85f9160e13c47c48f4703661bec7cc8b71133634ac4e089450826254408f8e3b1b4a1e844e487cb16e618ec2b98b750df62e145c181a10126085c41480d7054610d46dd8b8716e234ac4e089450826254451a87670a2e202422a88431f763f9476484f30bd60c8426c8edd0bf23e247a381b31f321eb44ec84e10ba61d8a08fc6bb0ec6084c27040d793922e145b981a101262e0c10b8fbb10523f9428b8b8716e22dd40d985611f1238ec7648da50f4213cc3e5863b0ae617ac1908f470df63e6429f8769124a25441388c1910120b5c06b8b871c7636945ba86fb1e8e27243e58b730c763e240d080931706085c7f28b851f7614fc3b4827105ae145c4048c1909b23b243d084f30ae617ac1908edd0bf224944a888ad13a627f47cc800916e23c941c7899b0bfa20b46958df9023e2104174829f1b750ba668b8edd1d921e844928951115a38447c48b8304ce208435d85d51da626d428a411f8b46047c2a640d7892a1aec1338dbb0ba219ec06b429f8ba2035e14f870f01ad0b5e3d0892512a23b2427985730bd60c8426c8edd0bf23e645c28ac114b636ec7d682bb84ce18b2138ce3b1b4a1e844e487cb16e618ec5c28b830342024c10b853f124a25447dd88291fca145c5c38b7516e206cc2b08f891d9213cc2b985eb06423d1c37d8f99035e36ec12e89c90f962dcc5c281a10a2e) (q (ReplayFast.packedGroup 6 0x14b43ef400780c6272408f8b8116e2001c5c28a2716062dcc0278b7f09b23b741c78f151f763b247cc87cb1c762e1c79282b50ace088448a83691fca384439d8dbb1e8e033c25d832107ae0f442fc8d2b070e06a42fe87830bbe1e544a881511e5a3cfc41b826d04b60e1438d861d1da201dc24688a51c3237e4701407791a6254c0eb40079f122e0c0278b7f09b23b7408f8b81071e3c545b989c900c63eec7648f99170a00245b88e3b170e3c9415a8567122a3f9439f873b1b76002c05180e30ca23d1c68b81bf0ece0d9420782af0d221bf46e18d2b0d02177c2f583210bf20e1c2fe882d02c62e0c5c0840f06ca1bf45c28b7f03261944151873f0ece345c7a3880918321cec6dd8fe5056a0d3c3e58b270db615fc293813315fe2be441e821d00ee368c3ae875b0eaa24b417c82a9000e1ad433e870b068101de7c48b81071e3c9478a8b7f09b23b74764800b0bbe17ac19085f9070e17f44168b831f322e144e08945082625440a88f2d1e7e20dc12d87ff070a3e8c38d861b0c3a09e47688fb300ee15da0b1ce110f2a25440a88f2d1e7e20dc12d87ff070a3e8c38d861b0c3a09e47688fb300ee0812051c11f17020e3c7928f15009e2dfc26c8edd1c763b2403189c916e60ad448a873b1b761e2c06783210bf20e1c2fe8e110f962dc42078b870ace3f947c48b83170a3eec7cc800906ca1bf47a3882d1a5606a43c185df0f2a25440a88f2d1e7e20dc12d87ff070a3e8c38d861b0c3a09e47688fb302161e941028d1680ef1e94085404f823e2e045b989c900c6219c5c287cb16e22e1c06b83b102ba2e1c5b8811f1702035c03189c916e60ad448a873b02522e0c08f8b8100121f2c5b88b87051e028c2078b81089a14341b2842b062615942b186fd0bce1e341e48099065214cc03b85470d32013c45040a380c627245b982b5122a1cec3e58009051e04a45c38b830a1a047c5b881631b46028c4328b8106ca103c37e88a082c7018c4e48b73056a245439d878b0f9600241478129023e3eec7cc8dbb0f42370c76f8e3b1d92033c1908e11170e159c7f28f891706143478a8b8100122dc47928365081e10ac18985650ac61bf419a85e711420dfc48883c91a56223c45c83270f0627047798df90f36177c3ca85f912863b444a883870bca26d43f886d703f105764e48a2716062e1c2868b8100121f2c5b882b5051e13341b485650ac6179c25d411f80c62dcc5c289c9170e00cc15a8092819f002c2f58df903fd024e5bf851704aa159c4144063856a3d1c6d287a109e63b245b98f99170a27243e58e3b1e4a18ec2b985eb0642024c202815d17023c541c780631f0e033c5bf8edd09b217e41c385fd105a18443f9878913a224944a881511e5a3cfc41b87ff1f463ecc7dd8278819f018c7c38b8702ba2e045b88d2b071e3c545c28093080a27245138e3b1d9236943d084f30f962dcc31d85730bd60c847a38b750df63e64792856708560c4c1108fe50f1e07a44928b19163e190c4a887a9070e17f44168611023e36ec26788a91a2e3eec3bd877f10d609e41d28fb31f461ffc41b8f3f1e5a23ac4de86bb115a091c76f8d431a821e94067411f9f322e14049840500c63e1c7a3815d17020e3c7928f151c763b246d287a109e627243e58b730c7615cc2f58321170e088449289510f520e1c2fe882d0c22159c7f28d2b16ea1bec4e086bb11d63cb479f88370ffe3e8c7d98fbb04f1033e17385b91071018e5c3815d17020d945b8840f1a560e3c78a80931c763b246d287a109e627243e58b730c7615cc2f583211e8e2dd40d986fb1f322e140048f250ac2047c45386fd1dba3f944e880cf0bf224947dd838712a217f40a88f2d1e7e20dc136825b070a1c6c30e8ed10d76345c1238d431a8205940b1816100c6119429a853712be1d4a0aecb850126101471d8ec91b4a1e8427989c90f962dcc31d85730bd60c847a38b750df63e640a7892512a21ea40ae8f8703322dfc28b825d0f1220241a38fbb1b760aea12ec9c9170a06645bf8517012605747c38e3b1d9236943d084f30f962dcc31d85730bd60c840a7892512a21ea42028f4716ea1bec7cc8fbb04263f944148763035e1aec6dd82668427159c5c341999392024c4658b85144e05742fb8f871c763b246d287a109e61f2c5b9863b0ae617ac190814f124a25443d48e110ed210147a38b750df63e645b88b870ace10ac18984a71fca20a44bf81990ca620240f48d170a860d1c7898aa51b760e1c3608fbb04ce34ac35d83171da223ac4da83d8833327245c28b87094e25fc2b388290126232c513815d0bee3e1c71d8ec91b4a1e8427987cb16e618ec2b985eb0642053c49289510f521da458f8b191e8e2dd437d8f250c8606bc2458dbb0eda12440cc89c90f96024c5818b85144e1da45b988cb02ba17dc58f8b190c86122c3b686c1170e2dc4253897f0ace20a40d78dbb1fca14347c38e3b1d9236943d084f30c7615cc2f58321029e24944a887a91c22002445984051e8e2dd40d986fb1f323c944a0843b1a56081c11289c100ca192468b86bb08960c5c7dd8ed10306237444441999e260e1c2fe882d03321aec4e08d2a83333e645c284050c223f9476488eb1e5a3cfc41b87ff1f463ecc7dd827882bb38ec7648da50f4213cc4e487cb16e618ec2b985eb0642024c5c2814f124a) (ReplayFast.packedGroup 6 0x3eec34b8f9900123c942bf8b271c22028c70c80c080472e1c5b889c9170a2dcc003803f009e2e040318b83009a158c2b28e3b122a1cec6dd8df903fe0d9469587cb03521e0c05089511c06105c37e8f471fca3e2476e838f1e2a3eec34b8f9900123c943c58e111c3203042fc80a3070e14e43e485fd107a0f3c416821d00ea2e1c5b889c916e6001c01f804f1702018c5c1804d0aca158c1b2878b1e4a38ec0048f990d2e3eec78a838f1f123f947a384170dfa245439d8dbb1bf207fc1848d2b0f9606a43c180a112a2380c7088e190182028c3e4821907a60f3c1648539073a219c33081290eb2170c15280f109be14b4011854112ed03c629c8b8309de0a4c23f87db03c211d4135895e80eb368c4e082610f360b0c3318f2d08be3cfc13a883700e903067798351002a27ec1ad89110cfd028e7088e3b007e27245b989150e7636ec003804f16e22e0c6fc81ff170a2e04031804d06ca34ac3e581a90f0602844a884170dfa3d1c7f28f891dba0e3c78a8fbb0d2e3e6479285f9070e17f441680a3170e2dc44e48b8516e6001c01f804f1702018c5c1804d0ac6159471d89150e7636ec6fc81ff06ca34ac3e581a90f0602844a884170dfa3f941648f891dba3c547dd88670d2e3e640048f250df61d642e18551020e1e3408583cf07a225c413a835d11ed028e6d189c10f360b0c3318f2d1f563eb44888f3f09aa2a444518837091a098403ac25b0bca0e141a1871a80c727240318b83009e2e045c2803f16e22dcc5c380d7122a1cec0ae4063807e27245c38b7116e6013c003891502521f7c2298b81089a0c0c4ea842b0d320a52027c03f13922dcc48a87410e7e2e145c3856710b900fe15a8da50f4227243e58b730c7615cc03a8b85007e2e045b88007071e3c542028b750df61a5c7cc80091c762e1c792804f1e8e34ac3f987891a2e274403b8df91c221e547c38e0312a238647dd84e90cc5013e03a89c916061f2c00488b3007e2e045c28a27000e2dc45ba8049170e13dc0d980d701fe1ed433088a9087500fe01f8b85139201d45138b03170e001c5b987cb16e2232c02780e30ca2194c3f982b51422045405f885d12ba101c2fa89191216296c467404f856a27245c28b7316ea00fc03a8a27119617dc7a38f87080a36943d086fb0d2e3e643e58e3b0c76190c0a787690ae638443ca8b19163e25442458d2b0eda1b0402789c9007e2e1403a8a27119617dc3e58b030ed22c7c5b986431632122c3b684910d822e1c5b88b75000e13dc6958e3b0c7636943d08573029e1e544a88e11001222cc7a38f87080a012437d86971f323c942b384a71fca20a44bf81af1b76270435d82f500c62e1c5ba81b3001227243e5899b128223ba031cf13070e17f441686111f7609e47d98fa30ffe20dc79f8f2d0fe23b4c18b8d16809f2dfc76e851709b217e41098fe5105206bc7dd8dbb13821aec4e3863f1da60c5c68b403f9c76001c5b88df91b4a2dcc027824f1c0600245ba86fb170a01d44e487f30ca62e1c07182b510ba0d1c6dd84a71a5627041da82211c22208476987a1039a02844a8811512ba3b744e383430c7a1f2c58181e31e4a1a5c17a81110bfa3d1c41b826d0f123e647dd825b070a3cec7948f191e26266c01f404f856a2dc40038697170e27245c28b73009e3b745bf84d90bf2145c5ba8f471b4a1e846fc81cd00ea2c0c37d8f9900121f2c71d8f250c76190c0a78775042e02847088fe510521ba44a88d2b035e078c7dd8dbb02760ed44e389d30bfa028c5c389c9170a2dcc0038b7116ea13dc0d98b7f042e158c2b280750dd220a408a87cb144e1da4024843f00120b244cb899b0b861db44ad8063007e21743b385cd054e0dac503887110060d62051cf1305863cb479f883704da096c1c28f3b1e523c641a18820807f2dd45b88b870592170c4e48b030f9601240d9898700760c24208856109ee05cc0c882870caa1fa440a8469074e148c04d81f50c8e00fc15b4075970e2dd40d98b71000e13dc024843f1b4a1e8437d869716e63e645c2800913921f2c71d8f2517063e246fc81cd0146038c32886530fe61e247a3824f056a15942b180771c06028408a879f10ba254436c895d1c2234ac1ca8edd00ea03043e583150cf60a0438440759b7604ec41083b506863b4c17a89c70c7a01d408888371e5a1ffc3008fa3105a186c7d98fbb04f1028e0038b87170627243e58b7100ee2e1c5b889c9170a2dcc5ba800709ee3d1c5c1804f16fe145c34b84d91dba17e46d287a11bf207347c481b30df63e6400487cb1c763c9415a8567094e15942b1863b1fca20a470180a1035e3eec69589511b7604ec1da89c713a6028c5bf84d916e2001c34b8edd0bf238ec6d287a1170637e40e689c90f962dcc31d80a112a2380c0048b750df62e1c0d98b8509ee045409d83b5138e274c6958fbb10523d1c5838f89009210fc7cc82c91336170c4c3895b0076192c0788455146a0a8c42187670b9a0a9c14c836b10e103c67f2853f0302384441083430c0624441ca80ad078d028e78982c306ee0d0c68b88210ebe38446a18d41104e089c0b089110cc501de5ba8b810592170c1b28411036613dc024843f0aca158c031878d073e09ec04e8535130e0d5432e40638ef20d74078404f800e2e1c5b8841116ea06cc5c289d504fe0ad408a86cf01ba))) (q (ReplayFast.packedGroup 6 0x27243e580270cca0dec4d084090aca158c0118e3b1b4a1e845b9863b089206cc283804b124a25447dd84db17d600fc46584571fca3e1c22d87b10026011476e8b7f09b217e46dd8f4716061bec3078f9b031a152c69589c10d761d8c0248411087e276c0268b8716e20024003801316ea01147a389c9007e2c0c0d98f9b0f963c9416d866b0c8e198c01588ee809b164411e89f50c8e1edc2d3402b93363c4a011cfab1f5a046c2638022804f013c7f28e3b1b4a1e844e487cb16e618ec2b98b750df636ec004804d04ce251420989511a560a741448013170e001c3d88b71008a3b745bf84d90bf23d1c7cd8563005601545c085d3138e017402a8b81071e3c943d88b8716e20024003801316ea011476e8b7f09b217e478a83870bfa36ec6d289c904ce174c3e5803f160600ac7c3804f1fca38ec3d08b730c7615cc37d8945082625440c685070a9602444fc8f470366017c0138ec880bf2e041c78fbb041d01565c38b750366001c2838beb16e227243e58009002600ac2b1804f1fca38ec6d287a116e618ec2b986fb1b76013468b8267128a104c4a88d2b053a0a243d880451dba2dfc26c85f91e8e3e6c02f88270aee271c4e9805d1e2609a45ba86fb1c7636943d089c90f962dcc31d857304ce25142098951170e2dc40048007002601140158f471f36015202fcb75170e2dc40d980070a0e2fac4e487cb0012004c015804f1fca38ec6d287a116e618ec2b986fb1b76345c13389450826254469587b1008a3b745bf84d90bf23d1c7cd805f16ea004c0048007031a2e1c283854b012200fc0d98b7113921f2c581802b009e3f9471d8da50f422dcc31d85730df636ec13389450826254469589f90f62011476e8b7f09b217e47a38f9b071e37e40138b7f09b23b746d28f251d9222b44e985fd1f7613e202fcf13070e09a402a405d9a2e209c2bb80ad1f0e0d941ea85d91bf210843af87191da63eec31f40559b4a3b240a88fbb1f0e3c947968601105a252c182861d0aee3b42013c4f7009201fc013404f8ace2e1a026cb75170e001c0d980090efa0854283854b0aca0844009818d036e158c5b889c90f9600ac5f5841f009a3f945b9804516fe1ec476e84d90bf236ec6d287a10c7615cc7a386fb1c763eec291822303b2076c764804f081e258c1ff8232809f2e04789838704ce2514209895102a20bc477385d31da101362b38b86808b183c2a582e30a7a116c3d1403f9706001c4eb8b748057275c5ba40238366197c402877c80270ad401189c916e6219c00986f7005616145548a2716062e1c003850700121f2c5b8891502521cfc39d803f01262e0417e8369081e12ec0c483d102fe0f94405873105962984328808d0f1e0a3c294805e807f008c4e48b73122a1cec0098b8716e200cc5c080d702b900ae00980231552272400382b50ff6289c3c78a6113ae162a011c2b51c7627243e58b730c7636943d08573170e004c110879512a2001c2b3878f14ce29a45308fe517d63eec0158b81071e3c540118b7503661bec5138b030a0e00245b88f25101605f401f8beb0ac615945c0836516ea06cc0c6854b0a0e0b8c21580ff01ae214c3b0826511860f4c05c84db09d6107443a86090cbe0a0c445809f0102156c23b871c807f00fc34e874d120a242c0e3403f9d9205447968f3f17020e3c78a8e3b0f4223a476e8b7f09b217e41c385fd081e0d947c38f47105a34ac41b87ff0cde0e1438d861d1da21aec4e08dbb0ba2345c179824711da077c4d0832280570ad45ba8b8716e2004c4658023036627245138b030012001c2a585070f961da45308a6914ce16ac0e386ef0e4e2dcc291895708b6116424c863300ba1e8c0b785cd12760dac179402396ea275c0034013856a2e0c5c3802309de004c00384490a0e272418487db122a2dca011cec900562e041c78f150026219c5c38009000e2e0c01184491f12141c4e487cb16e238ec7928365081e1bf410e8b730b463eec4eb81290e76368c6dd87a10dc6002c2b985eb1a560c844e08945082625443d483870bfa3d1c41685671fca00fc06b81511e5a3cfc41b87ff020a3e341c2871b0c3a3b446fc83b4807f3b245c0838f1e2a063471d8f250f160a3c35d81ab11d63b442128f2d0a263cfc30e83008057004c5c380331392024c5b9401380262e0a011c4490a960b6c25b805480272dd44eb8007856a2e144e480230f96013c581803f0dee018c0038b73122a2e1c2b386e90f1e004c4d88415144e1bdc5818b7f07ca19144058913120a1db41b88a5f14b61662009c9150e821cfc1848b8516060bf437b8b7f10ce13bc3cc801309360b4423280f705d61f6c12a84a911ae1d3409882a0804738ec01f89c916e6245439d8dbb000e013c5b88b831bf207fc5c38b851702018c0268365061234ac3e581a90f0602844a88e03082e1bf47a38fe5059213bc7c48b7f069e0e3c78a873f02523eec43386971f32002479285650ac6008c0718651101223b446b80750a720f6c3e4883d013a086410e802b16fe04a43ac82ab0ece165c2cc8065056100ae6d189c1076a198c488804500560d7c3b382b10b3101d65c289c9007e2dcc48a8741004619441518b8716e2001c0278b8100c62e0c02685630aca38ec39d8dbb1bf207fc1b28d2b0f9606a43c180a112a2380c20b86fd1e8e3f947c4838f1e2a) (q (ReplayFast.packedGroup 6 0x27c42ae854f00be076c0ec80270c8e056c030805480bb3b745bf84d91c7634ac3dc84f30f9606a43c185730bd60c842fc83871f0e1bec40484cd170a06342838f9b000624840d7876704aa17346dd8da503aa270449286bb04760b0c768861d1e321c0c37f805d009d0186112855e80bf017c112855900ca1744103405f849a10cc104405d83960e0a02acb85049a01c42ac888b13dd008e001856717121f2c2b88b030bc223245c2850717d611545188a2f16e6202426683230a462e04207803f031a15bc5ba805510ce1bdc17e878b06a60a3c4c28605041206ac2b589f10046153c4fc847101061cdc0b5857500c20b2c1b283a280ab2dd43e589210b5a03443f6404f96e62dfc5058b85008a254c07682a1044a222c0ca854b13dd01365bf8a0b05e5012e2c380e9025d01165bf8a0b0b2d00fe0018b7b0f7a15c42b38beb0ade2e244e889dd0ce200ac5948b85016202d43e6850708aa2dcc31288870d9608fc21a86530aaa266412a898d0b6a07ec344852301ca03545ba886b0e3e2814506872704460cdc3c081b480572e245948582804f076c0ec810c80472dd42de858880270ad42b3878e80072e1c2b780028013175c31740078ace3f947dd827880072e1c5b889c90012001c283818d0026000c01182b517d6009c307845b17020d9420789db16e600ac48a873b134210242248b830dee2c0c27284550ac6159425d880b01560864260865f0ef900ae5c0840f06ca11245c184550a9616441d68776804f2e1c4e482b516e2008c5c0840f06ca002400385070006004c0138b8305fa2dcc48a873b02522e0c37b8b031702219c0c6854b0f9606244d88651051e06dc1ea80d305a1009e0098009170e001c2a589f917d6158c15a8b7100462e0420783650a0e1594001818d139213fc37e8b73122a04a439d87db036e11b423582890381008e4e48003004e1bdc0098009170e001c2a58023160e219c2c281fd05dd009e00189c90012001c0098b8717062dcc7dd83391f12008c6d187a109e600cc76e8b7f160e219c7cd87cb1c760ad42b389151fca04a439f87410e7622bc3c88dbb1d9215ac26c8f471bf207342f583210bf2093c13380a11c0625443b1879b076a1acc3a78dce80472724583800300260024003854b170e008c22a844917061bdc1774023970e06cc001803316fe272443380070a0e008c4eb800680472e0c37b852316e6196c0c981fc80070ad471d8da50f4227243e58b730c7615cc5c38009000e004c5ba802300062e046fc80a112a2380c0148b71081e0d94695838f1e2a159468b804516fe174421a888b1dba3d1c01f8b0303661bec7cd8f2509b217e47dd89d7070e3e1c2fe802708aa115c33289a10afe3f94476840900a200ac27b8049087e158c38c8663076a091c6a18d4110a21afc0b08273114a386470885af16461d9c0ee813705e6052c3bf819d0b4500ae4168b81071e3c547cd8f251d9205441078f2d076a3cfc1238837104e1e9427640279e8e001c5ba803f170e2dc40048013008a2dfc4e489d71f0e000c5c0838f1e4a3c546d287a10f962dcc31d85731c7637e40148edd09b217e41c385fd105a3eec05089511c0634ac68b81b30df63e6c283852309ee3b240a88f2d1e7e20dc3ff8fa30c36009c2b38fe4804f2e041c7820f04f20ed47d982471f5a1bfc3d280d880072dd45c38b71007e232c4e487cb16e6008c68b8009000e004c02284350c763d1c37d8da51f3638ec7dd89d7004e115422b8665134218cc7f2808906f60d843a284830f0a00ac011803f13921f2c5b98435170e001c013845708aa18cc3a284830f0a2dc45ba82810dde0024009804516fe275c2fa81bb0cca0dec58189a10ba2222c2b184090a0e152c2b2818d081e266c47685bb05e604040e5814102da164400184c90982131c4fa80bd04de197c402834a80573c4c02584110612242c48c802a809734ac5bf84d91dba1e8447485f9124a254476488ad13a63e1c792804a80571a6c20140279a562e1c5b88009000e004c5ba804516fe136476e8e3b1b4a1e8427989c90f962dcc31d85730bd6141c0d9803f0046148c27b8ec9064217e42b38089124a254445689d31fca275c7c38fbb1a2e3d1c37d8f9b1e4a01345c38b710012001c0098b75008a2dfc26c8edd1c7636943d084f313921f2c5b9863b0ae617ac28381b3007e008c29184f71d920c842fc8567011224944a888ad13a638447f2856509d613d40c6854b012227e44eb8f871f76345c7a386fb1e4a0e3c2fe8df90eea38640158ed1004e187441389010c7a10e41fe845c809b3c4c025c1511e5a252c300861d105a3b4418281a08057269435d40279d923b744568f9b1e4a3b443b1861d1f5a1e9c31e8a9d0f4a1174246843907f9008e3d88dbb1b4a1e844e487cb16e618ec2b98b8716e20024003801316ea01147a386fb1f3638ec79280270cca26841bd840900562e0478a838f037e10b469589c1128a104c4a885d308ae3f942248f870ac6008c460402b970e2dc44e487cb000e009c332837b1342102422b8fe508923e1c3d8800900262dd40228edd16fe13642fc8dbb16e618ec7a38da50f421bec7cd8e3b1e4a15942b1804b1f7638444928951004600ac4138901009a384471d88a50eea3862026c9c70ec6274c32683431a560c5c68b402b970e00240038b7516e2) (ReplayFast.packedGroup 6 0x277a0c9ced311b9034e7dd80d281cb274c07241918bf603920c6c38701c906264e985fc830717ec2ff405d80ba104a0c0c945082505fe3118f1a82cb1f4478d41499e263c544cb89950b3502be10180ae82671d1c099413b86f204ea01bc03716e902d622b8148813b02745be4081816a02020b1c2b50a4d03ae12980ea82c300a4075415d8cf209a20adcdcd1b9e251c11a404d97122c1c3e1804c82a726043334007800e01da0a7c2e3085624ea0a5c84704d105265c484490cca25845c141418dce0c52088ce0304ce044209dcb771b7604ea01bc4f108f60792016c037005904f6792838f0d6104ee37d85b682532e24094857a826b1a0c46a88f90d0d04ce3a2813110ba2e12098c505035904be1a38580825331342b5412786da0c1a090c2e30661047e451888f0419046e44285c0822f0e842f241119c32097a049c0931f0d04361c78948811f023c5b9402d805a1a2a085c82700c5041e7948015127103fe07f8b86820b073406a40ff8a0a224a07cc0b70fb20c3207bcb770f5e171a067cdb9019e2dda05ec6f3017903b64fd893481af12441928abb0b89033e5ba8da30a5e16da013c0271e31030e2a78545086d02f6479821c81672c8c2e740af9dba216c5bf40a381e218542028f9a81270ce4415407f96ee172c11c4077855e02ca026cb8916520132027c5df0f2901364bd856a804f0d0c013402b8056093a022c9b7033622c2015c7570401008e79480c31271001e47f8757009d000e0018b87000e008c015897b094d00ae5c385671711008e0038b8700462e0c0018b81081e01fc3e58b25008a0c4c03b8b8106ca219c5c3804500462e0c2d4850d00562e0403f87cb081e2dcc00380030aca01345198a3510120ec4049898515d20952049c7f90ac60ad410d80f704aa179c310809280ef2dd426b844f036613c40d883e90ac6159415a845308a214b4431853113b602641ce8423068a0b1c23388c307e2191a026cb8700fe1f2c5b98007000616a45928b87056a159c1db804d130a0952026cb870ace15ea022c003000e2e1c0118b83170201fc592840f16e62dfc46d8a0b017a2dd40228455146628d44218809009a173415182fb015d01165b980070006008c5c18b81170e02f45ba83ab1b7636943d081cf0ae6002c0d9856113ae3e6427886fb16fe01fc59287cb081e3c547dd8f47019e011415a836e808b15bc71d80450ace0e3c37e8d2b138225142098951038a03ac1c382b50a4e01dc2bd87e11d9205444c2865d0de217fc46182810ba6048476888430c3a118c7d5841a808b2dfc1a78a0b11b61f2c32985cd11f6110c022814b0146255415a85e10c860b52067cbeb170d02f60018b7316fe282c00388db170e008c5c18b8100fe2c9420780bd146628d4404819305f602bc0b440bd80062e1c5b9856700fe15bc05e898513060ad412a40bd8006001c15a858c815f18841b289cf0aba0f5c1a2402b800e3eec5c38f4700463e245c1800316f6383c3de8b2f0a1215bc5f582b50ace38ec0158b891e2a2dcc33485b3110e18943888127067e21a46dd82290b6a0abc05e8b751b4a024437d89d70366099c2b989451f32158437589c3034e25441a680cf09ae045c2f088090fca02ba067cb7f1dba236c2fc8387058617fc30e882d1e32252441b88bb0c2a034c12080c1093e3ecc7d6838b14ba172402640bd97121e2c48a80f90ca228cc05e40938aba0d12046c61501e20ce47cc40339f1a03b2003cb871e8e008c7c48b8300062e147cd833913ae2dd46d187a101ae2e04789850100662dfc76e8b730ade0ad42b38e3b171200ac04989151d921cec26c8dbb019e0c8412782670bf224941c3895102a217fc4168611000e3ecc45d883712923c6430e808d1da103de0e181290b4503ae76e8b7f09b217e206bc02317062e145c3844901d614f40118b83170a275c5ba8b8701d62dcc4338b7b110e035c4c640eb80462e0c5c3800301d62e14224838300d20eec0df409393ae2dd45c380930ade04a448a40eb856a2dfc5c38b851062103c0118b8313ae2dd4283844900062dec07b8b2916e6282c36588870c4a1284351856f17d6159c3e0891501f21cfc3ed88d51306045c09a831d03f60fe42b589cf027a03ac38f833702a605244ce89fe81f3219c1df865104a903de4638b8681e31ffc30940ed8ffe3e92074cf2f1e810396796860081b33cb47a040d589e617aa005c00b0bd5034e7f2848881833f941be40bf83062dca02bc057170902f64268674815f20745be40ad835e2df2055c81b1711028e254866c813b1ef44f14093915e2e1a048c63b16f902363cd8b7881130bb45b94081815e1342008c01f12dd003e007801080ff159c5c4407581f22e12038c97d16f9018e02e823680c302d405f405f8eca0b0a02ec24f098901563f187e50881008e0118b86809f06944a6403f870e17fa013cec90995008e001856717121f2c2b88b030bc2232422a803f0a7a00fc001856717121f2c2b88b030bc223245c2818d0a0e28bc51884550ade2dfc01185830a9e0b3c4fc81cb16e6202447088e3099a148c12a872708e22dd446586950ece013a011cb7f007e000c2b38b890f9615c458185e111922e140c68507145e28c422a8fbb1fca15bc5f58b811e2a103c5b988091416133429180230446275c7648f4700ba261431086710ad6)))) (q (q (ReplayFast.packedGroup 6 0x41c32c82c306c6063428c882d065e1844439804c801f2df400487450e8e2e043c88b79170e2c9c0d78b85186a2dcc4c8800f0a0a0c4c0d682b50e01003e5bc8b7d00121d143a38b810f222dcc4c8867b0ece17440d78b23163a30d415a86330da204e45c184b91162345c5938b8516fa00245c3844916ea13c4341850509521d143a38b810f2236945b88b79000636e46fc8e3b16462c741278267001e06cc5b983b90ba226444aa8a070ece1652007cb27170a2df40048b8708922dd427886830a0a37e45b88b79000636e40ff8da5049e38ec050816112a212a419c87450e8e2e043c88b071e263d1c26c8509110a06bc5948f251f362c8c58e854f058606340078d2d0ba226443b3806d17023cd419288f10a221c1c150887d00b501b6358883704da184406981130182065445d8f89056a269a007cf13170a2df45c3844916ea13c4341850516e2000c6dc81ff1b4a093c71d80a102c22544161818d0a0613ec19c87450e8e2e043c88b070e923d1c7cd800f0bc60ee43af849d004e3ca40ef883704da18440698113018206544bc80d90092158c0f0400f970a0ce47898b81170e3e6c358883704da184406981130182065445d89791f121e747948939001e0ee44f68109091e1aaa023c2c30d6220dc04988bb0f3a185479480d3004e044c3af80c10e460652007c75f025a009c0068e0e80132e1c2b1856517d630d45bc8df9164e2dc400182051b72070c71d895104a614245be8885056a345c0488da504ce34ac08382f5133e2dcc32885d10af20a1c04e882316ea3d1c0d78b291e4a3e6c5c28b2300121d9c0b9870d0b5e1e1c0368b831f1224fc19c84f10892224c07081d3081e0c4433c828d001e0744104400997d630d45bc8df9164e2dc400182051b72070c71d895104a614245be8885056a345c0488da504ce34ac08382f5133e2dcc32884350ba215e4143809d04fa208c5ba8f4709b22e14591804716e617446958d17164e2dc45bc83891b4a2dd47a380031b7213646fc81af16523c947cd8b8516462c7461a854f06ca0e3c20781bf0ff20624476869b1dba22741a48abb138e002445882ff01ae34ac6d28b7516f2000c6dc8df90e2a24f4764875f0092246c41280fc81af240c0ea86b11e2a20dc245826d0126078c0b280d70092243415e829102ba1b0c0a4866481af0ccc3af82571235011e5c08f13160e035c1078ec90822012448689070d8e081c023837b06ea147c33287e902ba05f44e6806c840f2dcc2e88389164e2e145918b1d0a9e100c476869b113a2aec17f848b0d86081c2ab420f964e2dc471d8509000630d40488da51b72099c0838b7516fa06bc5948f251f36128c47580e50d6220dc13680930f3a3ca449c81910e2a179476e813b1c1e203c0068b8300c20cf2104c15705ed074e5c08f1301ae0b0c50481d2840f166c4f08732820f36940838b74840b36e40ff80a105c106be2b38b86800707740018b7c833306540d78198812b078c0194091812a02446964203922e0cba100c05f119a26f20fec773127103b67088edd0d52097c38a80ec83531ef440b40ed835203b41d0894283c32dd44b98964839f0ad42b389d0818b20b408c404d9e2623ac5c0804d01a603140e7811283a720b435881198c2220dc06988bb03a6044e15a8240819b07745be80031b72369469589c1012a2dd45bb8e3b0199031638a8f250189033670880cc820707745be800316ee0ad42be40738bc228bc3a540678e860f0c1f3806700e6044c1d7405b8e5a0a6202cc3e70786016c02c811881fb2dcc08180fd0c32168435c863683bb15bc5c340c996521f0c31280c881b30364440879c832f19041b0816881b31e742b68f351e6e23cc31589e5081503160fc80c501b1052e0a58b868217111c11840e994620b3205ecdf91e4a3b747898b810ebe009c79480e9017a0782083c8a50216041c45241179c2204ec5bd8db916ee045c36941078366077403140ed92721b5407640d99e4a3c4c5c086b101b2041c0cb41fb832a06642028f9b0dc107e678988eb0e2a008e7898b810d62036401183fa819b033412f41f58302017444786dd131107763d2891a82db1b1425e89b6827736e44e083e10f4a04ea066c1dd0dba248a064c0cd0192031444a816c83d32e1428283ee83c73c941c78926835324e40d4819083c320dc04941df929218e407441dd9a5623fc43f8b7283b73c540ea41d988521dac14941d78ade2e1a0a5c3030a0a052a0eac38f1e4a240c09e883704da24e40ea41899dba271c0c441d59e521e7415a8092815f09d4057409392f2185406980930481074e0ca80c081db009c49c80ed0bc9024e06081950332024c37041cf906e06c406040bd9bf202f45bc41c5906e06c645d8194817b1e7405e81b08127024c7c4400b836e002a0e1c1ff001506de01585de836b066c2ef41b3917e17a20d0c6b1021a14040d041059bf204120c4cb7f09b206220d3cedd16fe24f40d3415382a62e220c8c46f126d060e0c18881032106c6792879d0ada3cd479b88f30c56279424680ae804f3b7401341af86723e6437041ab860609a20d4c9fb0daa26fa0d3c4d91205069626c816483433c5449c419d871e060a0b6c24902da1c1c40f412d825a1d7c76981d281f32e2405880f880570abc0158076833702543dc884e83333ed44ef41959f66) (q (ReplayFast.packedGroup 6 0xefc5c4413985f62e2209bcb19171104ae5178b88824b28cc5c4412395c22e22090cc49171104664c08b88821326145c440fd963e2e22077cae5171103864bf8b8881af289c5c440d594622e22062cb03171102ee51a8b88806314141718425006102762b38b86812f0c7c5c4406f8fba21e201ac1bd006901ae3eb861f0159019e5bf850502410196222854880a7051c0a185748053048c1d44021971200240f7401f97122c043c8883a803b00742b78b86803b2dc45bc801b970e006c07187f880372dcc00f8b77110a10646d28b7500422e1c2b3831308aa142471d87d70036005c695802915d2159421a83f510f21e4478a856300ae253c51383bd170a3e6c2f984eb09e213dc29d8f871d9226dc6fc801c8053007c5bb888508322dd40108b870ace11543eb80090052187c15a843502520c340294029803e2ddc5c3856708aa1f5c004802880af2dd45c184f102f6230c04182f680a7220c5c24029910a0ad42d281290ad6220c3f285b1170900860108567170d008615a801f16ee01c45ba800909262e0c0bd87d70afe14e40108749170e13c446187f90106037c06e81eb090900863eb88850bde1fe45c3400380062dc200fcb7100062de200ec7b9039a23fc01480a112a21ea47a3838f0a96383c68b86a909c622942f288eb08de24dc01f8949018900260048b7f123e00745bb8b7100062de200ec00916fe2ca42158b27170a0b8c5b8854f003a2e1c28289a1066217cc0f484010735007615a8021186a2dcc21a8b7d003e00245bf801d035e2dc45098b81160210c43c885af16f100862b78b86803f2e0c5c382b500122dfc594842b003a2c9c5c282e30a9e141418984490be612bc3d58365141e2e045838b78803b2e1c0ee800916fe0c4c5b8801d00062de200ec54f164e30d4594800915c22b8c5be801d15ba2c8c5bb888516ee2df45bf845503d217cc5c2850505c610ac19887ab02d60d945c083f7003e2dfc22a81e90be62e1428282e308561eac39c815907ee0d945c0806516ee2df40c780e3004205cc02981ad170628bc4048b7280a715e41f681f7050e053403388fd117a232c5668393113500865be80e302b22dfc28281f302de00845b98651046619041438b83035a168a00fc5a50802092c14381ad1706232c033401d88aa2c9c0048b7f0a9e00740f48b86803b02745948455164e00242a78b8716fe10ac5bf8739170a141404b801d003e0064171822b0676015c4d4831900a6096405d806f00d502765b8800316f100260ee8008811f3c940d28f2903be20dc13680930ada078c4d6407f83ba00265b8800916ee000c5bc405d8322078a023cf8717060e3c0ff819b0142254479282c3008e04f416c811880b72df45708a2f0f89013648682330a55003e5b88b8505c61fe428289a100f1001e1c78f25055e001c2b980d5064217e45048da500ba254445681d50e2a2de42bb80031b7100265bc8009056a01c2004cf471bf22c9c5b88b79000636e40ff84d90a1238ec5be81af16523c947cd8b850a9e2dd46d280090e922e1c007838f1a56066c4e080a1005225440268f151a2e041c17a8a0900b63b7417187f90a0a214c2b2806d0ec226842b184af00f212941e983cf1d9205b412c815b0946383c09681d480b72ca4007838f1e4a013478a8df91c762c9c5b88b79000636e40ff8b7d00122e1c1b2840f1a56066c01480a112a214246d289c116e60ad468b810705ea28243a2874916ea3d1c26c81af1f362e1461a89c703aa1c5449e8ec90bca012427b813b1c1e15942b18807102201b403f886b15fe15242df82d101c6194440486d9051605f4476805b0ece0a0c35686650eda04dc101407f9bf22df40048b871652003c5938b7116e62de415a8d171b4a2dd40018d2b0a1238ec6dc819b1382041c1c78f25009a3c540ff80290142254417a8a0909b206bc7cd8f47138e075449e85e50276383c408880f100e1c5476484f70092017c09e883704da17443a48885186a01fc6fc8b7d00122e1c594800f06ca2c9c5b8840f16e62de415a8d171b4a2dd40018d2b0a1238ec6dc819b1382041c1c78f25009a3c540ff80290142254417a8a0909b206bc7cd8f47138e075449e85e50276383c408805f027a20dc13685d10e8e1d144428b8516462c7461a8665134211244768b831f0e1564047804701b604dc25c88b080ff1a0c254851100b6038c034854917063e1c3da85db008d01b65c387f90a0a26840d5405b8d062e1c1b28b71081e2dcc2e887470e8a2de444281af186a06fc476832d0ab2023c09c8841026e0764218404d96f200240078b75056a2df43a28b2716e22e1c5b987470f2226443b3867b035e2e1461a86330cca1b4409c8b8309e21a0c2548505065a1d340df80e30a920afc239400f96fa00245c387470e8a1d245938b7116f2000c4428b85186a2e045838791001e2d0c4f9886b033e19942a487270d0612a402680ef0fde0a5c2df812b02fa200403f88c2809b2c9c5b88b79000636e46d28c35170a2ca45be800917021d143a38791001e21ac0d78b430c662c1c28d8549170e19944f9819f0e4e1a0c2548505009a2e1c3a28b79110a17444c888090ece04e43a68277024a11f2026cd2d138237e40ff8091014238ec0b08edd0eda2e0c19c89511f1205547898f470a123c947cd8b230cf61d9c09c8d170cae) (ReplayFast.packedGroup 6 0x3c940c48edd138e37e41118f47000e24c45bf84d91f1200b441681170442002441b813d137a240c78a87151096038476481190072012433d828103d900e65c38007170a2e0c224822309e20fcc7c48df9000636e415a822516ee345c00581dd16fa222c1018da504ce2dc40db813b1c7625440758931086a00141c78f251e8e2dfc26c8edd138e0624016882d022e088428488370bca04f406789bd03463c543af898b029a266c3df8988806f34ac0018db91b4a099c0ee8e3b16ee03342848106800b088c5c38f47000e2e1415a81dd16fa08944988e3b000636e45bb8b7116fe016c05880b70e8a02d40d780c117063e2444185df006e02245b985d11116282c0ff82811a2e00e46d28267106604846958f15027637e44a88161000a0b0c10d882d044220dc0868027022e142438680a90c4a032440f85e50c622624080891b093902262078b70805b3e240d3807301ca00b2039cedd034e24f40d040579412015a02dc22516fe016c5c180638392031415a81dd16fa24c40018b7716e620642e8821300e62e2202dc2b5044a2dfc031805b044a000c5bb82b503ba2df44988139086a2dca02dcb7303ba2df4498812900062ddc0e480c50bc217444458a0b1012016c310855880b703bc02d8b8880c7089415a81dd16fa24c40018b7700c604e421a8b7280c72dfc1118b87000e2e1401b803880af0b0c358802d905a00b201bc44909e20ad40ee8b7d00062ddc0718b731032174401b81ee8073345c5c38007170a112411184f1056a07745be82251262000c5bb8b7116fe3d1c20785630aca2dcc2e88a0b1bf2015c0018db91a2e06dc0ee8e3b00ee2dfc5bb8007170a2e1c1118b7d044a24c45b982b51116080c6fc81611b4a099c5b88d2b027625442b28563081e3d1c22484f107e63e2426c8edd17c214d410f884916f6033408b89c7034e24f40ce882d044220dc086893902ca06fc4e58f1506660eec19683990b8612ac01c815e80af015c0018db9036e077471d807702c2089415a8b7716fa222c1018da504ce2dc4695813b12a22e1c0038b850892088c27883f31f123b745bf815709020b1c16486c50d7a3b2403180a9115a097c08b8715034e0ccc0ce817f105a0434016405782be026c3f38899050200de09a874a805b20dc110400780062ddc00383ab16e5001e0018db916ee0ad40ee8b7d044a24c404480e31a2e078c6d28267036e002c048854910c221ac143838f1e4a2dfc5608b87044638ec26c8b711dba2dcc69585d111160574162843502760fd442e840f0ac615945f583ff12a23c547a380eb141200ec0628405039e232400980bf019a0b0c358883704da015c1b28b8709e2001c0218243005a00dc23c83d3073d001e5c384f11e8e3c541b2808b01ea0124079878d12da3b246a083cf07a6223c0bd8007118619cc159408b80f626bc0f240579f0e202c078817d013a1fa46fc81951d9203b404a403b81ba037c1b28b87170613c437e852d00ae139c0128535005a05ac4b6836701ea164c34c402d808600b40f380a70076042a012c36517061bf441e89330e42010c012802d02f20a340f380a5058208b40e0408996fe000c5bb8ac1170e0ad40ee8b7d044a24c41118b7116e6174444582c5086a080c42e840f06ca23b417988d7042620240b481b9011219240b880510d1a1ba41698b830a7213c441e89330116015c01e852c844b159c5c342238446159c5c3422380062ddc5ba81dd16fa1cec5b982b503fd08867c48b83170a3e6c19c81b084373c545c0838f007d0016002821b16ee36e41338da50e762dcc0ff8b788437000c5bc400584362e1c5c2844916e22e045bc800303ba24c45bb8e3b0366228c447852f16ea0e8445286a91c22383c00488850a96001404d896c8437086c0ee8e3a843706cc5bc8b8100062ddc2978b750742229435483651702228c4478b87170a11245b881a3013625b20d1cb851c1e152c70888a3043a109416d83c504b2068a002c00316ee1b7436f88a3043a109400282db0d1e118210cc6a9043101c6001807116ed06a600181a916ed086645281d71c7507d60068b82836318440d841c58c2207120d8c1b1013907160e2809c822f2dc4001811681a714745b8409183ba000c04840c1800601da04ec0c1013a034a05ec5770179001e0038b7080b301645b8413b91fe07d2081cb7102062e22067c13b019d065e5c18197171100a60148b7a80af015c5b8406f96fa01bc5c442178a8a22cc5c4406980d22dc210ac1dd1331084e0ee890e84231ff45b8420f8d8e2dc201ac319006903360668b70841328045c441a1834204f20e1c1dd0385081e0ee86c8840b077439e420383ba15f45c441ff83ba24545c441f783ba208c5c441ef83ba189a0f5c1dd11522e220f1c1dd0f9e2e220ecc1dd0c850746004849280e30774038411383ba130a073c0e71711032600180c916ed03060608112839b37e45bc80031b7207fa060c09d0181007600e8b888037006c5c4400980122e2203fc07f171103260648b8881d303a45c4414182822e22059c0b3171107260e48b88838710645c441bb8b5e2e220d7c921171106ae0dd8b88834b237c5c4419f8d3e2e220b1c1631711064644b8b8882db1c145c4415d869e2e220adc65b1711056619e8b8882ab1fd45c4414d8f222e220a4c78b1711051e1858b888287))) (q (q (ReplayFast.packedGroup 6 0x352032c049107d016e02480c480af01242bf4053809215ea028c0490ad501360248930807b00f45b840338066028c0fd809c80971e545bc800300ed01262b38b8680633cd479b86f30fd627ac00b885901e202740ca88bb1f3211242a58030808f3e245c18033011a066404e404191d600fa011cf25027a008a01bc60b01a500ae0c68881007d009e7c3883704a23e645c28b831f0e10140d84005800a2dca00fc1dd16fa03f40094005970e000c6dc8b7f000a2e0401585df056a3c4c0ee8e3b16fa13645bb8b711dba174444585671262080c21a8b750ac615945f58f4700722e1407385f9008e012427b801f17063e2401b802703721d140d68633095213ec6fc807d01423c944a881e100ad009e0018b7703ba2df44458b87000a2e042b3893104fa2dc415a820316ea011c02484110502083c4c580271e4a20cc2c189bb0b39009e5b88b8716fe00145c082b503ba2df42b38563003e2e0c2b28039170a000c5bb888b04062dd4498827d008e10442178157040a07dc19c844909b23b746dc802b01ce17e401b8f891f363d1c2e885df1c76009c15a800316ee2dfc5c38005170207745be856716e2222c1018b75008e01242088931050209f4119820503ee00e45c2801f17060ce426c8edd1b7200ac07385f9006e3e247cd8da504ce3d1c2e885df1c76072c16d8175043a06044a881d2804f009c5bd84b3016625440e94027970a152c0c3401f96e2000c5bb81dd16fa222c15a8b7f170e00145c0856704062dd402380490822136476e8db90056039c2fc80391f363d1c68b8da5126210d44c585d11e2638ec0308041003e384402789510586009c0028b81056a2dfc5c381dd16fa159c00f8b7b126201840018b771116080c5ba804709ee2dc40248039170a2fac2b28563086a262c0dc87450cf618cc0a6829b1012182c31a84550b3a1924032815501721e4c03d8909122e12a41ee874d0d36072c43b402783de0a0413e8213085e1944107823303561bbc07481af06f63c944768d2b031a37e42dd8117020224f4013891b00463ca441b8607012602f43ce8d430d7e0fea023cb7f09b23b740018db9000a2e040158b8703ba2df42b380e70bf20ad401c8f9b16ee222c1018da504ce3d1c5ba8931086a3c4c71d8ec9008e018402087151272007c708804f12a2054445681df030620dc303809300961d1433d814d053618147928f290f3a0364379891b1bf2250a025c1dd16fa2dfc0028b81170e159c7a38f1309b23b7476482b5005600e402380410e2a24e47cd800316ee36e407385f91c76007c027895102a222b40c181df106e181c0498e111262222c1018da504ce10d40f78651035e3c94794879d01b21bcc479821d1bf2250a00fc1dd16fa24c4030800316ee007c0c88214808f000c6dc81dd0056177c71d804712a237e4050404796fe2e1c0028b810ace0ad478984d91dba3b2407385f9007200dc38a89391f123d1c0a888ad03be060c41b8251044101060018db916ee07745be888b0406369468b826716ea24c45c08e3b00c2010400181dd16fa2ddc0dd80cc8083084c00f8e1104be37e4354403980062ddc0ee8b7d126210d4162885c806f07745be8b870ace0ad40018b771a2e222c101802b1bf200da015c0031b7200aa00fc1dd16fa000c5bb87450e8e053449880091322007a016cb81131607745be893116ea219c0018b770e762e0c1048081119605b455486f70e2e182c2cf87f700a604740254007906e001a005c1dd16fa24c40018b7716f6002408d40078c0e0882002cb71081e2dcc0018db9044a0ad45bb81dd16fa222c1018da51a2e099c0db800b1262024421a80051e4a088c5c38f47000e38ec5bf84d916e23b742b1856517d634ac09d895101d600e407183ff0c9201bc1fa8df9006e271c01680031b720ad41128b771a2e002c0ee8b7d1116080c6d2826716e206dc09d8e3b12a203ac002838f1e4a062476e89c701c601bc1ff8931086a2e1c7a380071f362dfc26c804100d22dec70780090a12033c09485e5029a24f40ed4041844a03140018db9056a2ddc68b800b03ba2df444582031b4a099c5b881b7027638ec4a880eb000a0e3c79281891dba271c498854910d607640378365086a088c7a380071f362e145bf84d91f0e20b40238f15119601840a6816902521a9430589910172103408b864f13da01cc0ba822f038900b601d802d1316053408b80090ad500e65c3800506ca2dfc47680031b720ad41128b771a2e002c0ee8b7d1116080c6d2826716e206dc1118d2b027638ec4a880eb1262024421a85d1071e3c947a380071f362e1426c8edd1bf200dc4e381890072016c112800506ca2dc45c382231a560ad40018b7703ba2df444582031a2e24c40488df9006e00e40628db90016369413381b7027638ec4a880eb071e3c940c48edd138e10245bf88ed0aca158c21a85d11e8e001c7cd8b8509b2014438b802116f6384408b81a7127a075478a80e113360534047867b02e61bbc0d587c706660a042dd815b021e012415e81ed020202641cb828d123619e42e18041009a0d5c4c480ae80b704a4043854f00fe194408b85530c920fd433b81a7127a1a3431883c503aa05ac78a808f066613dc2694039800636e415a822516ee345c00581dd16fa222c1018da504ce2dc40db813b1c7625440758005071e) (ReplayFast.packedGroup 6 0xc5c005813c801f00040098b870626075c5be8b73001a2e0c0018b770a0a116409382cb001e2de415a834701da084c53081b90646071a007cb71170e003c3fc401d809a016c062400f85be2e1c00981d716fa2dcc0068b8300062ddc07182b507fe003c5bc804d015e081c07a401396e2001c0098b87001a2e0c0398b850a0a1154012801307fe00345c18073170a2e1c16f800f000e2e1c0068b8300e62e14001801303ae2df45bb80210626115420082b905be2dcc049806910120ad43a380970a0a00742a78079136605aa012c1f10d31003e0038b85041a152c00740218006075c0068b83056a2df45b9809300d220245bb81ef16f1004e5b887f9170d00360038013001a2e1a009c01303ba2df2009cb7916e23d1c0ee8e3b00422dd40018db916ee2e1c0128b811a56066c6fc8b73111601340048e110d5236944e0825f01ce0734050895105ea103c78a831308561fe41b2838f089a0374071856513b60ad42b1827d0b4a19e40bc8211086a0764324813110d63b2468b803b1f32128c020811701fa004c00f846f012a0e9408540259bf2000c5bb8b731116008402680091b4a2dd4015804d00062ddc5c38b731116009404880bb101200a40c5402580062ddc5b9888b004201340048b870052039c0e681dd1c76012c4a882f5004900ae70881dd1c7636e45bb824f022100260048713104a0302014c00316ee0c4c15a8106804b2dc402680f31e4a2dcc0018b7711162e1c13e87f91e2600945b88b7300062ddc026888b01622e1c15a8a1104fa081401c8115010e02541d28edf12ba07f2012cf2916e2001c7a38f25009a2dcc0018b7711162e1c15a84a704fa062c01c811500fa1fe44048edf12ba0d1c01280490281009602f8ec91f1207e4015882d006100865b9800316ee1cec5bc82b50165000e0018b78803b040404480ac8037001c0f881f2801300945c08b79000a0d945b881dd16fa2e1c0298b7509e2006c05d809100e611540128b81081e02040048313003a03a45b98b7710121c4c15a80990c920fd4056806b01fe148c0b885b1095200842268b80804300840bc816713b61a64195402196e2001c5bb8b79005e230c17b87e301ee082c06b81cb0856083200dc1dd16fa006c15a80208037014c0128b8103ba2e1c00d8b75014a00a200dc539170e2dc45c08b79000a0c4c5be801b09e2103c04083650ff202942158735089a038c06e89db056a010c33c81790c920792029c1dd16fa02040048b8300e60ad406c8056804b00945bb81dd16fa014c5b98055056a2df404080a3086a03e404887d280ab2df4040808b056a10d40554053970e1d143a380a7094e2de2014c00516f100960018b788047001c046809d03e9001e0ee80068017064c4de4007800e36e40018b78800f2de45c38b7116fa2dec00280071702006c207807100062ddc4428b750102002401182b516e22df40028313000e2e042b28b7b00363c5468b80710236000c5bb888516ea0204004800b000204fc012804903a100963fc8b8301c6037c2f7869909e2114c1fa864909ba2dc45ba8b8309e22e04207856301aa0092005cb7100162df45bd800500362dcc4c48d2b096a38ec0388da50f42093c2b984b312a2383c082825305ea000c5bb88850a122dd47a38081001200a405b80fb0c2e026c044860d07ea2e147cd87711bf201b41c78dcf0ebe04b476480410326042a014cb7116fa2dec0018b77110a0014040867b12ce1fe2011c2b500a604040288455170614e427887f9125615942b180e301ba037c2f786790c920094341400796e200145be8e3b00e236943d08d17049e15cc25989511c1e0414129811b05ea2dec0018b77110a1424005808100122dcc69586a3016a0dec045807f00fa3c9433d82b504fa28443fc842b12ba044c0d482131e2622d4764802913ee23ac33e802b1a8601540038df90d5604b401140b580120ad405a405580062ddc0058b7b0102002406380cb118a0fec3588007014e036c068892f04ee05145c28055092d001e0018b771e8e001c02481ba800f02ec003411b80e236941278e3b1bf21b92038cb7916f60ad403840a596e22dcc1898a1301c60ad40524047941226f4023411988de042a023c13d004d00c641b804700621e72087c14b004d007e024801e81cf012407340638092018a01cc049007102ee02480ba80170124005402d809200b200ec04900390086024802080d701245be806b171101be024806e8037012400d400980920022081c049020504360248196821701240ea41098092054a083c04902650406024812881fb012409740f9809203e207ac04912c103ce024888c81e301244e840ef80922172055c049015503b6024878e81d701240e140e98092135c5c440e580920c3a070c0490f99036602481a481af01240cf40d58092058a069c0490dd1033e0248632819301240b6406180920182062c0490bc1030602485f1171102fe0248202817b01240ac40b58092212a059c04903fd02c602481f6815f012446840a9809207aa053c0490299029602481488147012429f409d80921c5a04dc049028d02660248142812f012404b4095809204da049c049025502460248124811f0124091408d80920c6a045c049023102260248108810f012407e408180920b9203fc049106501f602480e080e7012406b40698092)) (q (ReplayFast.packedGroup 5 0x5c00c86c51f0e37e40d982f50016037406f80e31a5601bc1fa875f0326004c0038b7100062ddc5b9800b01c601bc06f80dd001a2e0c5bc805b16fa013410b842b086a2e1c008806101de029c04e829b170a003c31a82e30d99004e5c08f15071e080401f882d0026005402487b31711005609e8837021e00cc764805c80272dc47a38b8708560c4c0008015001a2e0c5c28f9b00ce01b40318ec90231002e5b8842b00062ddc0008b7316fa222c5bc80bf16ea013421a8b87001a2e0c01a87f9170200440398069013a029c0b88037001e22d2004c00300ed00060eb8b8700022e045bc800b00120ad4008c00716fa01340068b8300ca2dcc0018b77018a0384084843500c2153c05e80cf031e05cc1a38075029e2e12004c00b03ae2df45bc804d000200345c08b8716e62e0c0018b7700e601a40498809056a10d405680a7053605c401b8009001e10ac45a400b800e2dc4000800d16f200b401e8b87037a05bc5c08b831196075c5be804d16e6000c5bb842b00160dec03f807d0116029c06482b5017a043433d8023068e030c140818f0e4e2e1403d850505c6109a005cb71170e00040068b79005a05bc5c08b831196075c5be804d00ca2dcc0018b771116004c03480930046002c404860b011e1924008859e802700345c18b7903ae2df402682b501c900465b88007085600040068b79005a00f406f816f17022e1c0eb8b7d16e62e0c22a807300d2024c0118b85053600dc31a82e30a96016405c85f307bd003e5c28505108e006a005c2b500a100265b880070856037c5c2850513420b8c2a5801b0be60e6c0f44001856a2dc40038001170e0c4c0eb8b7d16e6000c5bb888b00121414005842b0ff20d94171854b013e083444f80dd01c6268434c85650e5e158c0c280b907a612c42ad84bf010602142438685001e2dd433c817705060914156400f81c62dcc0018b77111603ac5bc400b801a2e0c0eb8b7d002600745bc40098026075c5be800d1706002400e8b7880132dc45c38b7300062ddc3fc80e300122dc40038f47000636e45c387f91a56066c0da8b7703ae2df45b980e300de0e3c0088f25170a004c71d800d17061cec3a38b751b4a2de46fc80e7009a03c407088f7003e076405480cf0142384468b809510d63c544a88219022e0e9417a8193008d00260f78b788003004c0eb800f16f20ad40038b711e8e38ec0018db9170e0db4695819b16ee2e145be8b731116040c0268009009e25447088001001a2e0c1a388091b4a039c2b2801d01a603840ec80a9015a3c940458d17010e0254435842b071e0b7478a80cd074a0f2408f856305ea0f4c5048045004e) (ReplayFast.packedGroup 1 0x2de400282b503ba2dc47a38e3b000636e400485df0002228c5bb8b7316fa222c5bc80bf1b4a345c133818112a22dd4026843501ce00345c1805b170e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004002000000000001000000008000000088000000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004002000000000001000000008000000088000000010000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004002000000000001000000008000000088000000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 87, 91, 123, 156, 205, 218, 234] 0x40004002000000000001000000008000000088000000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
