import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023f44087d)) (leaf 0x10e18d)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x111e1c436)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe0dba24c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619431843) (leaf 0x14585a)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x11f88e)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x12f65727a)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xfbdf025c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x14f86e)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xb5563234)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11fe38270)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12a8a4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14a864)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0xd4da2246)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1418d2)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x107607262)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1887092ac)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63cc5d8b3)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x117e2826c)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe65c5250)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x152e9e28e)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xcd593242)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13766727e)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x101dfc260)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x1528f4)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x11d80a)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13b846)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xf45e1258)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14c8e8)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xdbdb035e)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x144e82286)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x10d613266)) (leaf 0x1ce35c63847)) (.fork (leaf 0x19224444809) (leaf 0xee1cc1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 38 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 42 4 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee35c5b897)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xb613425843) (leaf 0x114e22442)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xe35bf37c)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x14685c)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x120890)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x133e6027c)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xfedf63ea)) (leaf 0x3703e0600b91682a04c038)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1736df2a0)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xb956b236)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13a844)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf05d9256)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14b866)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd85a9248)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14167b284)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10a60d418)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x2b5)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 22 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(start h 2 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xb155b2b4)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11be3026e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x129822)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1576a7290)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd159b244)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13a66d280)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x103e003fe)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1548f8)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x11e88c)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13c8c8)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf85e925a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x168eca29a)) (leaf 0x2023f470881)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x12689c)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1448d8)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10fe18268)) (leaf 0x1d236464889)) (.fork (leaf 0x1962ac45883) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 47 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 9 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d44e895)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x113e2043e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe25bd24e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x14ce9228a)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc758730c)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13165b27a)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12f82e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1706d929e)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11b806)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xde14427847) (leaf 0x121e3c272)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xee5d53a8)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x15e6b5294)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd65a5348)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13f677282)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10960b414)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x18bf102ae)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 14 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 40 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee39c6b8c7)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1378be)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xe75c7250)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x148860)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xcf597242)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13866927e)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x102dfe3fa)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x1538f6)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc05792f0)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc214427849) (leaf 0x12964b276)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12d82a)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x165ec4298)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xdcdb2362)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x145e84506)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x10e615266)) (leaf 0x1d232463889)) (.fork (leaf 0x11e23445883) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 15 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 8 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 34 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 51 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 42 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de39c578a7)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1368bc)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xe45c1380)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15069928c)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xcb58f240)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x134e6227c)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xffdf83ee)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x176ee65ca)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xbc5712e0)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x125643484)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xf25dd256)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x161ebc576)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12581a)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14267d4f8)) (leaf 0x1ea39471865))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x1338b6)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x2bd)) (leaf 0xde1ac1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 7 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 56 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 41 6 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb355f2bc)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11de34270)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea5cd252)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x159eac292)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xd2d9e33a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13b66f4dc)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x105e04262)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x184f022aa)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xc3d802fe)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x12d653278)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x12e8ac)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x14e8ec)) (leaf 0x20238460881)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xdfdb824c)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14968b288)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x110e1a432)) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x19a2744888d) (leaf 0xde1ac33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 43 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 27 5 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3344e88d)) (leaf 0x15e2444788b)) (.fork (.fork (leaf 0xb212422809) (leaf 0x11361f26a)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12781e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14c69128a)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xc6d8623e)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13065927a)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xfc5f13e0)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x16f6d729e)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb6565234)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1398c2)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xed5d3254)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x15deb4294)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd5da4246)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13e675282)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x108e0a264)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x15787e)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 71 [72, 69, 87] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 6 4 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da394668c5)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x118e2a26c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe6dc6250)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x153ea028e)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xce595242)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x137e6827e)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1025fd3f8)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x17aeee2a4)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xbf57723a)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x128649276)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf55e3258)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1656c3298)) (leaf 0x1f636c5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xdc5b1360)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x145683504)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x10de14266)) (leaf 0x1a232463889)) (.fork (leaf 0x19226444809) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 15 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 34 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 42 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f636c5d89b)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x115623444)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe3dc037e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14f69728c)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xca58d240)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x13466127c)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xff5f73ec)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1518f2)) (leaf 0x7506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xba56d236)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x124e42274)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf15db256)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1616bb296)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd95ab248)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x141e7c4f6)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10ae0e41a)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x2b9)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 45 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 2 7 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(start h 4 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb255d2b8)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x138840)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe95cb252)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x149862)) (leaf 0x1e638c59873)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd1d9c336)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13ae6e4da)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1318b2)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x181efc2a8)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc357f23c)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12c651278)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf95eb25a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1696cb594)) (leaf 0x2023e470881)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xdf5b724c)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x148e8a288)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x110619430)) (leaf 0x1b6334658c3)) (.fork (leaf 0x19a2444688b) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 52 7 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 43 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3545a895)) (leaf 0x31c3384f09011e2284300e)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x114621440)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xe2dbe37a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14d69328a)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xc8589310)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13365f27c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xfe5f525e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1508f0)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb8569236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x122e3e272)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12b826)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x15eeb6294)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x124898)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x142854)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x109e0c416)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x18ff1862e)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c728e3)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11ae2e26e)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe7dc8250)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1566a5290)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x122894)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x140850)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1035ff3fc)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x17e6f52a6)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc157b2f4)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12a64d276)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf75e725a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14d8ea)) (leaf 0x2023fc70881)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xdd5b3364)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x146685508)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x134838)) (leaf 0x1d232462889)) (.fork (leaf 0x19623445883) (leaf 0xda1ac2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 47 4 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 34 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a8b3)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11762726c)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1288a0)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14785e)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x121812)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x13f8ce)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x130830)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1776e75cc)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbd5732e4)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x126645274)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x12c8a8)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1626bd578)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xdb5af24a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x142e7e4fa)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10ce12266)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x63e)) (leaf 0x720dc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 56 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 50 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 12 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 41 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(finish h)⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xb4561234)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11ee36270)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xeb5cf252)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x15aeae292)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x123896)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13be704de)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x106605262)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x15687c)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc4d82302)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13d84a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xfb5ef25c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x16c6d129c)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xe05b924c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xd619431823) (leaf 0x149e8c288)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11161b434)) (leaf 0x10f1cb)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 24 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 13 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023fc4087f)) (leaf 0x11718d)) (.fork (.fork (leaf 0xa212422809) (leaf 0x13583a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xe0dba372)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x14be9028a)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc658523e)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe615429813) (leaf 0x12fe5827a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xfbdf03de)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x14f8ee)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xb5d64234)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x139842)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xecdd2254)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14a8e4)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd55a3246)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13de74282)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1328b4)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x188f0a2ac)) (leaf 0xea1541a815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(bitC h 5 1 5 (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 13 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 44 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 6 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba354668c5)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11862926c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe65c5388)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x15369f28e)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xcdd94242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1376674cc)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1025fd260)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x17a6ed2a4)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x11d88a)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13b8c6)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xf4de2258)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x164ec2298)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xdc5b124a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x145683286)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10d613424)) (leaf 0x19231c62889)) (.fork (leaf 0x15226444809) (leaf 0x1722dc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 15 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 38 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 57 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 42 5 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec4e89b)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xd613425843) (leaf 0x11562326a)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe3dc024e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1468dc)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xc9d8c240)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x133e604be)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xff5f725e)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x173ee02a0)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xb9d6c236)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13a8c4)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xf0dda256)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x14b8e6)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd8daa248)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x141e7c284)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x10ae0e264)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x2b7)) (leaf 0x7a0d416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 22 5 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 2 6 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 11 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(start h 3 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb1d5c2b6)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11c63126e)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1298a2)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x157ea8290)) (leaf 0x1ee3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd1d9c244)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13ae6e280)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x131832)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1816fb2a8)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xc2d7e23c)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe214427811) (leaf 0x12be50278)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf8dea25a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1696cb29a)) (leaf 0x2023f460881)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdedb624c)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x148689288)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x110619268)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf61cc2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 35 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 52 7 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 43 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 27 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3544e895)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11462126a)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xe2dbe24e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14ce92522)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xc7d8830e)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13e8cc)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12f8ae)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x150870)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xb7d68236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12263d272)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xeedd63aa)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x15e6b5568)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x124818)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13f6774ec)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x109e0c264)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x18c7112ae)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 40 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c6a8d3)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11a62d26e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xe75c738c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1488e0)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x122814)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1386694d0)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1035ff260)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x17def42a6)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xc0d7a2f2)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xe214427849) (leaf 0x129e4c276)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12d8aa)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x165ec4586)) (leaf 0x2023f47d8bd)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xdd5b324a)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x146685286)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x10e615428)) (leaf 0x1b232462889)) (.fork (leaf 0x13623445883) (leaf 0xa213c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 34 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 51 7 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 42 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec578ab)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x116e2626c)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x128820)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x150e9a28c)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xcbd9031e)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x134e624c2)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1005f93f0)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x1776e72a2)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xbcd722e2)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x125e44274)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12c828)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1626bd296)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12589a)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x142e7e284)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x10c611266)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x2bf)) (leaf 0x1622bc1882f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 7 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 56 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 41 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(start h 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x11a804)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e635270)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xeadce252)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x15a6ad292)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x123816)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13be70280)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x105e04406)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1857032aa)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc4581300)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x12de54278)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xfadee25c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x16bed029c)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xdfdb836e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd619431843) (leaf 0x14968b514)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x11161b268)) (leaf 0x10d1cb)) (.fork (leaf 0x19a2744680d) (leaf 0xf61cc35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 24 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 53 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 43 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 27 6 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2bc4f88f)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xd212422809) (leaf 0x113e2026a)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12789e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14c691520)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xc758723e)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x130e5a27a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xfcdf225c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x16fed829e)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xb6d66234)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12163b272)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xeddd4254)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15deb4566)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xd5da4346)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13ee76282)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x10960b264)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1578fe)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 6 5 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 40 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 25 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3946a8c5)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13783e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xe6dc638a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1546a128e)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xced96242)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x137e684ce)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x102dfe260)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x153876)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbfd782ee)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x128e4a276)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xf5de4258)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1656c3584)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xdcdb224a)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x145e84286)) (leaf 0x1ea39452865))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x10de14426)) (leaf 0x1b232463889)) (.fork (leaf 0x1922a444809) (leaf 0xba15426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 15 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 46 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 8 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 51 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 42 6 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3945a8a5)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13683c)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe45c124e)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14fe9828c)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xcad8e240)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xea15422815) (leaf 0x1346614c0)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xffdf825e)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x176ee62a2)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xbbd702de)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x125643274)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf1ddc256)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x161ebc296)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xd9dac248)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x14267d284)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x133836)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x2bb)) (leaf 0xda1ac1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 11 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb2d5e2ba)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1388c0)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe9dcc252)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1498e2)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd259d338)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13b66f280)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x105603262)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x15587a)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc357f2fc)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12ce52278)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x12e82c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x14e86c)) (leaf 0x2023c470881)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xdf5b736c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x148e8a512)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x110e1a268)) (leaf 0x1b63346588b)) (.fork (leaf 0x19a2744688b) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 13 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 43 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be35c4f897)) (leaf 0x11018f)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x114e2226a)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe35bf24e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x14d693524)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x120810)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13365f4bc)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xfedf625e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x172ede2a0)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xb8d6a236)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12363f272)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12b8a6)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x15eeb656a)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd7da8248)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1428d4)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10a60d264)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2b3)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 14 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb0d5a2b2)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xba14426845) (leaf 0x11b62f26e)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xe7dc838e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x156ea6290)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd0d9a244)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1408d0)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x103e00260)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x154878)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x11e80c)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13c848)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1686c929a)) (leaf 0x2023fc60881)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12681c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x144858)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1348b8)) (leaf 0x1d234464889)) (.fork (leaf 0x19623c45883) (leaf 0xde1ac2784b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 47 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 9 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 52 5 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5b8b3)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11762744c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xe5dc4250)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1478de)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x121892)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x136e6627e)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1308b0)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x152874)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbdd742e6)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x126e46274)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xf3de0258)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14c868)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xdbdb024a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x143856)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x10ce12422)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x15224444809) (leaf 0xea1cc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 12 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xb4d62234)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11f637270)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12a824)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15b6af292)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xd45a1246)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x141852)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x106e06262)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1568fc)) (leaf 0x7a0d40e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x11f80e)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13d8ca)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xfb5ef3dc)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x16ced229c)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe05b9370)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x149e8c516)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x111e1c268)) (leaf 0x1181cb)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 13 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 27 7 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdac1a24d79842633326bbc7890a5220642924d75860a1e4c17c830f0f221d2c6b84d73819e03446684d718baa1c243764d6f8c4a18a46674ca98f1e1924654864c9adb1e0c16d8d6b80c602b26b4c4ef09e21e2c1de87929acf0a0c1408ccc9acb097c1328cd09ac72f345ee4d199a32293a6b0cd191499357e68c8a4a9abb34645244d5b9a32291a67accf512cd356667a89649aaf33d44b14d5599ea25826a9ccf512bd33f667e89589aa333f44ab4d4f99fa25526a6ccfd12a5352e67e89509a03340449e4d499a0224ea6a3cd011271351668089369a87340449a4d419a2e24b269fccff11a934f667f88d29a7733fc4684d3999fe233a69bcd0b1165341668288a29a6b34144504d079a0e225267dcd07112534464428d1119f621da699cd1110e534c63c0840c9a5f1df41ff4d2d8efa0ff2695c1f70bb21e42694c20d0689349e3c4836706e21e4c27585269a4b130c26287a29a471e442e987090ddd34862e987090be5347e66b84330c5e109a68ec0c70f09346e53085e114c534665218cdb148931562bc857b0afa15fc669861d0c3e1e8a5fcc78501862fe40644cf780c6016a678c8ab115a33ce21e80710f1d34064988cd9126533f64a6894f19f333e427b84f90f1604243c94cf98f120414083878b09f61e4a67ac95b19c22572681c4710f19345648e891b11de1f3c4784d0f920a02ec4834d179a2e245c48289071a12345c6868cff122e343c46288d511ce345c67f8d0b122e343c48c88fd11fe23bc47888e311a634544614d0991b21f3446d4d0f920e241445d87c71179345e68b8d0f19fe235c68688c91a1222e468288a91a0633d467c8cfd1a0233cc6788bdb17b220e2678ccf1108d33ce67988549a03340442f4cfd99fa21b267cccf910f933d667a888c9a07340c44d4d0f99fe34346858d051a0e23ac47688d911b6235446288c7117622f445a88a3112a343c67d8cf710ea21dc438886518aa218a687c88510fe220405e8d0e9a2f33fc6868d0b1202240c47788f11a26239c46a88c71a2b22cc45587c11159344e47888ef11b21f2c46d4d119a22218466a88629a2333dc4324d0f89461e1267fc8cb19be2332686cd0b1a1222da685cd0b1a1a33fc67d8cf7110e2224440887510ee21c44328c5310c5343668388969a1734144524d099a12341c68188989a1334144534d07911e33744484d05913a335c44f4d0399ea33fc4454cf599f233d443d4cf999fa33e44354cfd9a0233f442e4d019a02340c5ec8bd7106d340e67888449a0333cc4294cff99ea33ec43c4cf599f233d44344cf999fa33e442d4cfd99fa33fc5eb8bd5106933fe678884299fb33cc4284cfb99ea33dc4334cf599f233d442c4cf999f233ec5ea8bd3106533ee678884099f333cc4274cf799ea215c67b8cf917a22f3c4174cf999e220f267bccf3109533d667a8cf717a62f444184cf799e220fa67ac84d19e71dfc4244cf18ef620ea677c0091006002a676c0091002002a675c0090ffe002a674c0090ffa002a673c0090fea002a672c0090fca002a671c0050f66001a670c0050f62001a66fc0050f5e001a66ec0050f5a001a66dc0010f56000a66cc0010f52000a66bc0010f4e000a66ac0010f4a000a669c7810efa1e7a668c77f0ef61e72667c77d0f021e6a666c77b0efe1e62665c00b0ef20022664c00b0eee0022663c00b0eea0022662c00b0ee60022661c00b0ee20022660c00b0ede002265fc00b0eda002265ec76b001532ee396800a99731cac0054cb78e52002a65ac727001532ce364800a99631b1c0054caf8be2001a656c5ef000d32ae2f68006995317ac0034ca78bd2001a652c5e7000d328e2f280069943178c0034c9f8b8a000a64ec5c30005326e2e0800a993316fc0054c978b7a002a64ac50d000d324e2858006992314240034c8f8a0e001a646c505000d322e2818006991314040034c8789fe001a642c4fd000d320e26e80029903136c0014c7f89b2000a63ec45f000d31ee22e800698f3116c0034c7788b2001a63ac457000d31ce22a800698e3114c0034c6f884a000a636c423000531ae20f800698d310740034c678836001a632c419000d318e20b800698c310540034c5f8826001a62ec411000d316e1f8800298b30fbc0014c5787da000a62ac3eb0005314e1f4800298a3001c1f38004989f001c1f28004989b001c1f180049897001c1f080049893001c1ef8004988f001c1ee8004988b000c1ed80009887000c1ec80009883000c1eb8000987f000c1ea8000987b000c1e9800098770f140044c398786002261bc373001130d6178800898670bbc0044c31840e0012617c205000930b61018004985708040024c2983c20002613c1df000130960ed8008984707640044c2183ae002260fc1170009307608a80049837044c0024c198222001260bc10f0009305608680049827042c0024c1181d60002607c0870009303604280049817020c0024c0981020012603c07f0009301603e8004980701ec0024c0180b200025ffc05700012ff602a800097f701440024bf9809e00125fbc02500012fd60028023000d2fce0028021000d2fc6002801f000d2fbe002801d000d2fb6002801b000d2fae0028019000d2fa6000801700052f9e000801500052f96000801300052f8e000801100052f86000800f00052f7e000800d0005) (q (ReplayFast.packedGroup 6 0x3aee254878499df33bc1e84d479a8e3aec4928927123a246c68a8d091d76249468a891b123a249c25d8907121623d474b88d91a06236a684c78301ae1e14482890b11ea3a5c682c8d908fa236a75dcebb1a0a241c4828d091a0a24147688ebb1d9e3a5c47b88dd1a7239fc6788d3519f63a54699886f0f7221c2768cd05120a3aec3c188f111ea3b3c74b4d0991de23d46848e969d9f236404888da9d9b2bbc7068af09d9704d43c34ec9843a088c6664ec78132025c6664ec58f06168c21d8d8e9b4b36943c84ec385fa3332760c0c90f093afe34786910f453a5674a88829a0b34144874db79b6e2e9275ecdb717453aee682891099e333c44574e7f9cfe22fa75cc1450a721e2275bc03517f608ea75ac5230f113ace5568267155d39ee66b827f1cf53ac64f6858113dd3abe577867d15e13ab603b86c10f093aae11c8c2d04753aa629b815119a63a9e6718cd09d4b28a46898a269d4727ec4fe89ed13de27843f189d89d4315b43c54e9f8f0602b43e480aa9d3b09043db823c9d370d0c3f6833a9d3319e433a87a29b17362c3cb4d418f0602d43db80b09a1f1d9c2004d138f1a344c0ea85b50f11344e2db878499ff11342534dd19ba21e5a686c78909ea3872685c78719fa070c09a4d17855a19f43c74d3d8816096269fc79105f20d3c18b4d0199aa0fca67ec0fd0f0d33d6317862d199d34465568277155d3a4e7498d1119ea33f46a4894b1a0234fc69e8d171a16343467f892d123624bc46c8d131a1e236c46c891d123622ac456809b09061e0a687c8b3118e343c46d88d9123a246c45d88bd0172127c3c24d0f91aa230c46988e911fa343c4894d3d9a7a238c6a08d1511f134fe6a08d151a7e23f448a8d17125d344674389749d2725e44c34d079d0e25ca6a4cd491a0e341448a8e931a7e23fa683c92b1a0a243c4828907125224743e8891a9a0b3a4c47d88f91a263a5e69d88de9d2734ec69e88e49a7734ec7498e971a0a341c74a8d109d2f33c44584e939cfe230274ace951d261e14440840b10fd3a563c48881009a21fa749c87f00962202748ca3519ca28da747ca6f19c629c2746ca7d1c7a29fa745cb1f0d862c7272fc78716ee0d8c5bc4db79b6e2e8472f8b9e9b6f1e446db8ba11cd22e7a6dbcdb70f2d34de5de8ced177d3a265e28cef178d34fe69e88e91a7e39fc68688c49a7b34f47448cf11a6d3a2673f88c299e322ac678878300de22b2743c9690f0e25ac09187949a37298c5308d1b03fe1e4a742c18d0f153a0e3c584f50b5a15ca740c9ed037627ba73fc8bb1b3e22f273ec91b123a134c2668cd29cf7019402d4e798baa194273bc4350ad539d63c886ef104e1bc2739c6470f1d39c60a987a09cdf1e2470e8c870a4939b60a881329cd7064c3c54d298f2a0d9c6944e69874e399e72f87909ccb0e3c3cb4e638f0a11ec730c5b1094d32163c48c851916148a72fc73b07561e5a72ec785095238e472dc4b519a539663ca8359023e0cf272bc2d10d5a395624c87829ca71f0c0b84e518f0e046c3c380f7028204ea727c19701ee05ca726c0370f0d392e6b98cd1006602da724c15700b5391e3c8835105f60c5a722c30d06163332721c34d06ae1e82720c25904ba1ef436287849c7f186c3108cd29c7b08943ca4e3b8f1e1934413864e9c731e142548c71094d38de6b2823a9c6b19243c74e338dd61e42718c19919a138be03680ac9c5b133c26887a29c571c2c38387050e12334c26484cb0f4538a65af870d16c1389e40a86a29c4b326c65987a29c4714c43d14e2182da1efc0b84e1f86a61e5270ec5210f11386e3ca83430fde0cf270cc9ed035627ba70bc4d509ae1e8a70ac4310925384e2a485471c2317d46674e0f89e2333a6dbcb9f174236dc39f878e9c1b1a343438cd29c17268c4dc4e0993da06744f74e078b96193a702c671101e19aa701c0cb0f0938063ca830506ce37da6ffc6510f1d37f66368c81199d37ee17c8da29bf31e5418283691bed37be30b8dee9a4f0dbc6934df786761e526facb8b19d22e326f9c7230bba1e8c34286709be32d7c5b087130e2a334a6f7c4b90d9537b606687849bd7334c2e886509bd31b046c84de78f0a1f140634de590421cda6cfcd9f089e1e126f1cac915b537865948ce71655375e5d58dd69bbf0c141c44ddd8fe20e426edc5750f15376617c838a9b6736cc5da4dd79b662eca6eac7070e0a1e8a6e9c465092936ee17b8dba9ba30e4c3ef83889b9f1bf43c94dcd8956201c2564dcb98ee334a6e4c36704b1371e23084269b8b0dbc12c4dc3875205641c74dc185f21e426dfc53f09bd36f61d4838e9b771e5c1de8da29b631d546d84db996be0c9c5b04db7973e0ec45d04db58d121e8a6d9cbaf19d62ec26d8c4f50ad936be3c285b108c6129a6d6c469092536ae2f087929b5331f46694da38f2e05646d14da793da068c4f74da58bae1ce43754d819b021e3a6d1c3a50721368612d87e904ad367e03c84510f1536761c687969b371e0c357846f092536661078209199935e610c8d789b2f19a4652866c9b2b1e2427885209b27177c3344d918cde20a43364d8f892e1e0a6c6c3051b170ef41c44d898d761afc3d14d87877e1d6c3c54d7f8cee35fa6c2c6a90d4a1e8a6c1c285050e33326c0cca90c9a35fe33d8cd29afb126c3c14d7b8f1214946bb8793060a) (ReplayFast.packedGroup 6 0x38be3c181c31c5d3f6e0f48f2c9fb31e5c1d481611cc93f5e2d385a30f06024c6b64fd58f1e0ea40328f489b87370c3cb4fd382ca058c6664fd18f06070c0308f109dfb3bf47e7c141028633427e6c1f306be08e27e5c787038603cc7654fc988e63b3a7e3c227045233327e2c15f01e605aa7e1c6ad05ba1e3a64fc6ad0d4e1aac3c18359006e08ea64ecc9d193e3cea7e0c78f0d4e38d2694c34f0f2a0bd46944fbf869e08347774cf196722c546784fbd95e62c0a7ddcad115c93ee65688ae09f6f2ac45614e8d9d1a2a7a7daca8d153d3a3e5468aa29d233a447474db793e6281a6f7c9f314193dfe7be89dc9f0f271c4ee4d5b938e278a6a1cd431371355e4be89949d0f3a1c4c74d5d92fa263a746ce8d1aba355c6ad8a589d1b3a345474d5d9f0a35747c38a1e9f0b3e0c7c28a089f073e047c189f49f033df47c089de9efb3df47bf89c89efb350c7be89ba9a87352c6a189a49a973a1c6a5899099ef335c5f28d6719ed3a1e6a98e8712fd36665f08bdf19aa01146cc802699cf1acc6738dee9d5314bc0a48ea89b7f14443688cd909e2138c6df4d378b76100a72fc7690b2534ee3b4840e9aa3354469d4e7f9aa2242c73f8e5f1245354e6a88d531a6e24326facdf51b6d3a966fa8ea49d173a2c7524fb396ba2daa7d8cb5b16d53ebe5ae8b689f5b2d6c5b44fab967e2d3a7d4cb3f16993e9e5868cfa9f4b2bb457f4fa395d62bfa7d0caed15f93e7e5758afc9f3b2b2456e4f9b95962b6a7cccaa915753e5e5558abc9f2b351454c4d19942634627c9ca151a313e464f589fe9f1f27a44ff4f8d93d628026a4c9c113a53a4e74989b09a8f3a4c4d74d3b9216354a6a8cd511a7623826a8c8dd11ed358e5db8d629ab32edc5dd4f8b9f162662683cf8b132d3a4e7c58e93133535566aa89809f173e2c6838d591aa2351c6a489489f1735544c24f899aaa260a6b1cbb91ac536ce5d68db29b6f2e746db4ea5973636da75ecb991d79346e5cb8ebc9beb2dd46fa4e8b96e637d274acb711d2934ce5b78d3299f72c6c67d4d35963234d26f0cb171bc23a2c5914de19bc22cba6a2ca5f1a89353652e8d4c9a9f296c6a74e8f94ae355a746cd5b1d1a3a3c52a8d1b14c93a3e7478a729d1b3a345404d19944a34626b0ca231ac1357e5108d5e9d2328746ae4d5b9f0e356c7488a1b1d4a28aa748ce9114713e1e5028f8593e23e0e4ed8f81938a3dfe4db8f7d9342350e4c68d4b9d0e25ea6a9c9211cfd3a1e72f8e871aa6352c4a1891f1a853a1e743896c9cbf242469bc8dd11e534e64388d389d1321bc69c4d639ac63a2469b8bc29d133a245e54d639ac6397c69b8bc09cbf3a245e44df59bea2e2472f8b7e9beb37d45c94e959d2a2e1c72f8b7c9d2b37d45c84d339a662e1472f8b7a9a6737d45c74cfb99f63a2c5934cfb9bc22cca69acd351d162c9269acde1166133c66788e8b164133c66f08b2c9a8b35146788d1b14d933c67478a7a9a8b3a345444d4d9a9a351468d8a6a9a8b3a3c53c4d4d9d1a2a1a6a7cd4f1a9a346c5344d4d9d1e29da6a7ce8d1509355e6ab8d4f1a36299a6a7ce8f14e9355e7468a829a3334646ab8ea51465355e7488a409ac335846ab8ea51461355e7488a3e9abf357c6ab8ea5145d355e7488a3c9abb35746ab8ea51459355e7488a3a9aab35546ab8d47128e353a6aace8712e139fe73f8d551a9a35144a24e7f9d0e25ba69ccd391cfe33c469a8cfb1a663a527bdc3090f260bfc36987909ef32e041b88b829eef2c4c5888f7716220b745894f778d5a1e3a7bac6c505da1e126f9c7211be53dce66e85371a4a101c2104f71825a04bc60e8e369c4719e433a8e231afd392666b80771c913dbe66b842d084d3db666b806100b53dae66b808b00ee016a7b4c7630f19394e0cb80f71ca6393a736c787006a39b2715ccd71c9138b638287071c5a38aa7b3cce70d1e1b2a70ac78308ce38526e3ccd71b8d34866718d209b1b36343cb4f658a5e052448e891b098212ec75480e30f053a6e74d87949a3f11fc2a08d1e9ec71e0c24a880b1af93d863c381370fa604e27afc79707221fcc1c64de79bce380a7aeccdf01113d6e29287889eb314a43c44f5787221e5a7aac3890f2d3d4e1c987969ea315cc3c54f4f8ae21e2a7a6c56f0f153d2e29387889e930a7c3c74f4799b6171a674cce90e5d3d1637687909e871be43c94f418e021e4a79fc6fb0f2533ae675875c9e7b338c2f94f3b8dee1e4a79cc6ff0f2533b667683ce9e6f02c43c14f3589261e0a799c4950f053cc6327878e9e5f192c3c74f2d99b6078a795c64d0f1d3ca666e84209e4f339c3654f25862e1e42791ccd901d93c86150878e9e3f0a8c3c74f1d99ce0bca78dc2a50f1d3c66670850e9e2f335c02d4f1581561e0a789c0b50f053c4605687829e1f02bc3c14f0d81661e0a785ccd5004d3c2618d87909e0f0c543c84f0586321e42781c3250f253c0619187929dff33a41ba4efd827a1e1a77dc1370f0d3be666e80529def04cc3c34ef582761e1a779c3430f293bc619e87949ddf0d043ca4eed867e1e52775ccd909bd3ba60c7878a9dcf33940ee4ee583221e2a771c3450f293b8637787909dbf1bc43c84edd8de61e4276dc6e90f213b6606287849daf030c3c24ed587161e5a769c4ab0f093b3e66b84269da312bc3c24e97894e1e12684c59d0f19))) (q (q (ReplayFast.packedGroup 6 0x44663c3811f21fd445e3f38f1ea22b10dc669511386521c343c95111890211fc667510f80da3f7c7e0510d9dae1f2476c510b9b3e19a2884c5af1d41441e3c98f4110323cfa882c0411bcd440e2d1843b1e693f7e0378fdea1ff1e1c1ac90fea14b429466e8cd0a2031e4c12b825b06e2178479d50ff806e3b2a71bc20d1c6d381e3c786a71c0d43f666e8cd29dd3177c7a34ee58f163b943e28ee8a1f703cc87cc1c302d543de16d900aa1eb072c0b550f380663342878c5f51e8d43be3a987510f2643643c550ed8b4e3bea875c09108fa1e1280dc475203543a64ce899f029205446684e5b8966396a60bcecb182e3bea60cc16b183205ba873c1ef048133c606980d50f4137663cb83a31bb13e0e3cb8f83061a33c47224f838f2e0ea47ab8f5302ba359a678cd671fb1350e6a88d5321422412819c3a91e9141e635986b90f45422e3c7908b1e5d3de63b1878ca17f42fc7bc9078a17f1e447bc8b591f6642fc819507588c6342269ccd3913121e0c83a88f112f2350a6aacd3913161e243c3897920da35544c989a69f4f3de48194f779eee3e9a856d0ad1eee33c2699cf791a6537867bb8de09f1334e47c44e91a07e3a426a7d03f1a9d3a2669c8e891f0628326a6d03f1a993e5681f8f94a1cb34e46aa4f8b9a723e2a746ce891a7240fc7464f7f9a723a247bf4f819a723a247c04e879d1234e47434f859a723a247c250e39d1234e47c18a06a1c334e47448d429a9734e47448d4a9aa734e47448d529aa334e47448d509efb34e47448f7d13c535266a38d489d173de47454df59ef237d2752cf791d493a567bc8e949f5742b47d54fa9a15a3ea269acf771a6933ee7bb8b0f19f5437e8568b3aa1bb42b459e50db88ce11ac66750d982063c8a86bce0913f543563c28c4b080e3972869c58f0b1a334a868c5470a921e242d6879309ea32746678ffb18b2343279bcf0d0f6a3cda867cf2f10463caa866c785011e3b02865c79506de04946fb508d8d564232864c9ed037227ba863c211042e3332862c4450cd5430e48e84bb123543063c485b11eb142fe5b28b671c522d4c5aa50bd96be42945b050bb9f860b443514cf384c2098c3d04d2b9a560a6c6798e34a17301b40378e34a16f1e0c78787bf1e1942d63ca835902363bba859c067033205ca717c783006e0b6c7175077875e41da858ceb3156d3a4e7598ab2a1573d3440e8ea09a0f1c3419587929a8f34e46a38d07131242bc8558e929a0f341c74950afa0da25da856c795166a3dec59b4d39927e33f44a04f799ef21e52744c7871d1200ec69c50ab9aaa3e2a812d0250f1d42a63c3802b06a203ec76550a7807e00a478550a58e321c5c66950a38f0a11d42238ed09a0311e42048d00a143247406b891a994f329c79c509f859a0b0284ec47508f2333a84dc045212d42663a9875b1ea5425e0158f0aa12b3b4c62f8e969e3733cc21d8f1aa1271e0c25a83f9204e20247995091896e12e43d15027a04e1e0a847c78f1a56423621d8e34a117202c6ff5089888e371a70fc71f1c3e1e42843c2dd0d6e1e3a842c02f1e15329e6538f3aa10712fc25e87a2a1030d44778507f889a15da83ec26d19a141ee1de8394a0f32d647d9903316ca2d9c6dc8b5116a941de03690589cff27b42c289ee9a2b2b8c57a4d519aa2345473f50759d1200e469c5073956641c65488aa0a0df2d7c38c8b60a0db26740a2899e9c47388c79387a2a0d71e242758f3919263d2a834cb4516a9419e2c38cd2a0cb1774669504f8f12343427a904ea0c7267429b899ea0c3270c4e5505f8f121e2c2748f4b1922376a82ec7890f1613a47a88c911e95416e6398cd2a0b303ec0b5505793da161c4f74f0581f63c1263ccdff18f238d282ac22104363332829c0751eb941464ce852f133d413e6308f4aa08f15e4823504d8bae13943858edaa00f1e2c2bd9006992f325c65e87a2a097247448d80e301ca3342824ceeb199d411e2bf87a2a08b2b5c631cae715f131ae6358c631eb1410e02e8f16a0832be4584503f94a24034529503d86ce3b8a81dc1fd1e5940e65a4903796ae2d9281acd1719a140ce7458e951b66346c6ac8dd71ac540c62be8cd2a05f272c4f04fdd9fba1e526d4c785089a19b46cb8da91da540b621c8652991f38cc6478edca0570fd46804c898f1613a42bd8f50992b32546448f50a0533b444078eba9bd71e3c6c08d7f087237aa813c3f9096a3952812cd7f19a6174479850238f2a0d4470d50218f0a12cc2218ed2a03f0ea476a501d8f1e175c3a58e34a03711247675019880e3d6c6348ebaa02f0d941a48ee2a02b1e2c27a844d0eaa3a82733c3b31ccd404e3c784391fd140463c184b3086a363a807c093012a3332806cd2b03ea1e3a805c359006e08e2804cccf1ff63402803c4ed1ea140161b88eeca0073dec7fc500181d2039c3d04e698e721e5c73481591cc93f1e0b0815d1f8d3ffe3c3835901f63ffc0908eca9fff1e1c1ac80fb03d63fd47654ffd87ee34027fdc5130a22333a7fccfdd0f123fde28a8ef09feb047c6664ff38b063d327f8c02b1c5d3f463c180931fa13fbe3c784330e963fa27f6cc7318f63b4a7f5c7910e96175c7a24fe98f1e175c7e04fe78f0610dc2598d8e9fcb1b3c3688cce9fc71c243858cd29fc310fc7b74fdf99e61e0a7eecef10fb23b8a761c2fb1d85) (ReplayFast.packedGroup 6 0x32be6528caf220d482e0e190b2a4131e4c2ee9107195e38126a1c35b1dd93d1e667912d1e8d354e9038d531a85481e46c90eb11b548164e689e1222532ae6508cab220d480e5598f8b20e1480686f8aa49ce71e3c35a843b1ce537661d182f91bb21f847a950f18c6643c2782c79106a23c128ffc7f71cc947f629f8541199d47ee6b281af19e5354e6a98d512186241a8fcc78f0d4e37fa8fbc3591dd947d667890011d7547ce6bf865b0cc242528f8cdcf10523ce28f7ccfd01f638ca63bcc771c7547b6090811f1b0540563c585b9202935161628d449ffb11b47fe51eb9f1627dc5054d5f8d56357a6b0c0f51e49357e21d86529f173e2c6af4d199f163e444f38d1913f63e545078f991ac2378c86f8f9f154a458455b8fad158e46547d34e919f163a428f4cf8b1ac13e4e7c58f929f673e2c68c4e8d9f163a3285fcb510f2640fc5ab90bf1f662d147d38b431c522d9281cc39f19d9384e2fb8e129f372a4455391e71f2e2b1c7cd8ad71f3e2b9c8b08af91f5a45cc81c8fa6a3cf2a9c85851e58ec61e5a830c9fb1d463ac483051e3875e05aa7bdcf7b0f2946d620491b4a3c3361c1de8f42a3bf1e24275852b1e9547668ed882d23b1417e3c5905f10224172889ce0913ed471e3ca91c71ff1341e6839112a3bb0e8467651db8c7e18ec76d51d98c7e18ec7194f3b8f263cec4168f42a3af2d4418f8b52a3ab1b0484e507d8b7213d42bb50fd96be2d8438a90fc9a232ab45578d1120f9474e3ca903d0fae38027accf591e9630141b88252a13b427466785f70d4547466258c4f2049473e7e186a72015445688a878ea14b338c6695113a22642928e6c067016d472e05080a3047147266bf9189088a364269fc7911a7e0d3c60d4f4182e205b48808fdf1e69306e60d8f08a22b44546c0514980ce45228c5c78f0cee462a832d0651e81471e1ac8786a38b066c0ca87a0a38701d46f64ee58f16065c0808ee4a38309743de82589c7f2ab471f8aaea37f0b8488f51bd89e63baa8ddc4cb1ecd46e626484cf1be13e2e50c9101142d3eae7d58f8b236e264a7c5cf8b135546de4ce899f13161f6c4c450fd96be43f45b051b588d63ff28d9cedb105a38ca7fbcff70f1946c66348cd2a35f13042638cd2a1b3055418390d8a35b01b40e1816b23571f740b451a986e20d9c79c51a7889a42528d2c2c105a60b1c3d04d6b8f0633348078d6a9bbf14ec2a185450f161e5c1de827d079a377a8d1c5f7205546863cb8d67203d40f6182903ca33f048484d519d8f060b6c01b8e9ea337448467b51998f223d144128ede9bf737ec3cb519788e611dc6674f5d88623b3a601ccd11c6201ac606cc0d1816300c7ae519595ae2d945738b5715f245cc88d519392f2355c3c389a7135241b44c48d5ca3231e3c3568f2aa31f3abc57a4db58d0236d260ec171227230746b24c05980a012c3c2518d80da05aa8c5c5d5211546266bf8cd30bba19c26a2c2cf0f41353e4f681b513dd3e363a18cea9f233e447c689ed13de27944ec87e313ad43767998c751e6934163c289051a0a35427bbcf7721b933ee67d90dc9f5333ec7d44d5f9abe353a7d5cf8b1359437686e8faaa07f43745a54de19bc22bcc5834d4d9a9a40fc6a28a9aa30f353454b50df9a9a2a526f0cde121bd34d65858d34a30b1d6c1e0878aa203071c3c34da19b4244028c1c7930dfe1bec39285e104a545b6624916ca0a72fcc8294f0d8f0603448908f0ca0d741ac3c9517f8d6a45fa83ac78d0b6241d286acc4921a9426e046909a9ff33fe43ca4fc98a8210cc7e44fbf9f7e1e526b8cd710f2133de5ef8cf6a2bb010c8ae501b8c6e406a87ec33121f9433e867878e9a5334a43ca4d579f12355a8b1c53d22c542ae855878aa3031e5c7228ed4a2ff10ec8bec5d70e96194a8bdc0fb0f0d45e61828792a2ef0d3c778517599aa333a8b9cb091a6945b68b68790a2e318a42248d90a2df0d84676516d9fc613947a24f3f8f261c242ee8f3ea2d7329c669516999e609026e3c4311b8d459e6348c5f1eb1459618083031999458e219912a9a070ba416050eba1d6340c3c151619eee3ea28afce311dc945760468119212d456e7148792a2b3352c8708e0b20da26228abc35919e6449a8a3d1471d5e1e3a602c04d08161e226f6c7851d821ef46f64c03980630140b751558f06019c6a0515395ea454686f8b051bc1453e7f28e74a29b036425d87849817302c607816e981b301c606816ea29715242a38ccea2932fcc5f88beb1c62414a8a3caef05622bc28a2cbf317e2247448d904b01b21e0c8618784a2872b9c820d0411a6945066dc8df10f2544fe5568275155d42b6557827115593ef67de90ac9c2317dc708513d8eca1e3289dc0d7099a1e0a79bcf370f0544e60b58c0902e144de3c589d71d6244d64f089f69a871e0c4788d42a073437481c508da11a1e3a899ce191b4e1e82829cd7320a538c60cb8e30a26309f41d48394a25f1e2402385b11d693fc63c182cd0f0602547f84db19b621e2a896c6330c6e333a895c63708963b3a751c9fd1d46275c4f04dcd9b9a1e12894ce7f20ae334a869c9ed21a627ba6d5c1ff1b55449e11e87e7047544961a78e36a247052c0a787a0a243022c0468ccca1fb0c9c197879319a21c4c87e511f85ae1e8275bceab1d6e334288ecb0916ae34d488dd0dd1691)) (q (ReplayFast.packedGroup 6 0x497a8c9d19324bd498e55a9262a62b4c544fb5319923a036c48d4f659c163d944cf52f3923a246c979904aa62f399c1d18e3499db0d741ce82d3039a33b2961c91b01ba4b0a7aecf5d199d317e6348c5f1d694c5675889d89ecb25e47b28786a427484c748531399c646ba988c8ef0f0625e43c38785120a430c8ac530f84924aea889d1130f154c364f689ef035206946b2530ba07e2d5a984c23924363cd2909d2df1b6d4bf6477897925fa382c6719212a5532a2c54e8eb325514a5694a8f34a5db25e43c38789131641b49765307a48238244fb4d059a0a354c84d88eea54b33846684f659c1645647b2899c9fa31e0c01b82d11fa24a92982ca0f23d1431e7ef8e4e9fa33f44863530387920b3c8ee520d81f64832952c03725494c064d3925ea5e34bc411c52ffa0c644a297ec8ef0f0625e43c38e0b22b2414473e52fb84be439a97ccea9133d4bde5599262a5eb019c6b252f399c246ba978c245046d34966928fe2a5df09e48e252ed9aba382a975c15d02c23332974d0df1f1648d288fccf3223e4aea973c2d7257542262a49088a5cb2b3491a52e382da1f4c0b752e19c16273296fce0b1f0d375e92089f71c1643248744f0781f60e947834ebd9d7a375a96eca931541480e505920324c54b6e7c3921ca5b32acc9318ad29d273a4c93152898e724a2296bc4071d694b5693f8ce322514b4e4ce899f21d2337c9405241939a490282ec78920ba1e4a968cf8b139a282c920c9d7226e278492052cf95c6454a966ca0b1f154b2e70589cd13c14b2602f8f16a58f38c40ba52c5806a099411e52c381be1e828b4c20b22d14b066d5825aa3bb07148ee52bf841649ac01792bd856a08e2839d07324c54aee12087bb047d45963c883a501f60d7c8b28f249f0b3e14748516ba0d645aa95cc79106be491a81bcfad223640dc7d352b78dbe37fa6ccc02d1b31472e875847b1bce472c3c252b5982e35ca8e5cd732396305a959c1c905c247728d1c40523454ac63a487450f454abe6678fc988923f22923d2470f214ab64068deaa5570edc1cd8f56a5533ed47db4ca18b963ba2652cca5194237fa953cc471afe110c6f452a585a208e2832cfe320c944368868784a54735cc6f34dd98f2e09f46ec52a193da48c44f7529f8f2617743898f429c0b177470250c58cf64312948c54925214a763c984eb0e2a47c294dc28b0526494a94cce671ead4a5e7168edca52b31946c75073953a2a2c7599072a5271aac79a529188963d72947d1011a114a366bf84371c75496e21d925aa0b70574791505da0ba3a0c653905b1d414a2e4bc91589d272a745498aa11d2542262189088a47703fc91d52898bae38d2943d251250b462c88a5283880e334a940c52f0a6e334a86cc0f321b149fe4f6922f13dd49f63c2918b24a2445486ace5b21aa101c768c80f1da13c8e0798f2298bb49ec72a8c5d18ce3d6a93dcc5f18d23d6a80fc79704fa407a93ccd7f0ca549560149254a4ef1c3c38887a2a4eb11b41fb8f349b9f32946e75273a0763332938c5371df549be3898cd2a4db413c669526b805e3c2c127823ca4d302748054d1b9a36375a933c6ab0c46481a932c36d19e53e6e3cb8397076e3d5a91bc397073a1e82746ce670e963c92903c4650d821a8a915d22b240e23bc3c18785120a430c7465213a456484a91ad235246e3e6a85fd237217d4566915920722b1346691a92371a3134e6903922b1a713e9e91b8fa69f6f48d47db4e89a40e48ac7444f9da46a3e726f1d2351bc53dfe903922b1efd3e06903922b1f013a1e9038e869f0b481c9158f84a1c7481c91590e2a1c3481c91590e09a97481c6a54d51a40e3542705d22b1c153df691592071ef935269158d489a8f48ac6a389c113a936ce91b8db29baf48dc6eb5263a46a2b12930d22b137d497e91589bca10f48d4563525da4ba421c120525d8d6a0fec79a525b8d6a407292cc0fb074a0c7292bc43b0b4649346328f34a49b168c762924d1ec5495601e8f0aa4a71e5c7a987e11da9485e1278de69c1f383c8f85087a10e485a928c79309d61c2c8f8524fa492360a8b4cd4522d140c62bd9030a49b486c8438238a49703d47915249805e02646cc524781f60e94792524581fe3c8a719c2d12015320e70489d698db1e3c3c885d71902333c67a8c6d1fd132066408c831c65339667287a0a487403474e524193f2270c7c3523f83621e826f7cdef1f1548f62eb91f8a47703bc791523986be08da8f1c0fb23c548de91b8793174e1d5c5d45237974e46145d45235957e18e4560523393ce3a8a6becd8f100a35f2918c58103521e2a917c1b9036a3342916c78f0c461aac795522b9366489c4da52298f2a0d647ee50d78f1627644f290d6a44f1e342a6815b0f1548967bd8ff6a3ff1e5c8ff8f54a44700d413291269e1300d471b521fa2362d5a655cc4f0f26312c6558caf243e1e3c62886231bfe1a4c8c4521f8f2a487c3cb87931e1217748834f09989e312c7f187130f220d3c78452219b0a37fa7fac1211fe9487e3b1878ca43b36dc748512599a200cc892521b80761e1a90cc6a318ae3cd290bc03b1e6948561068cf30f420d9412e4cad83e60902651cca3195a441a784c3a303e60be47845213a40e1e1c874914522b148464f681a513dd483e4e18e09139644d2906c3a502e13c1617c83a51e09) (ReplayFast.packedGroup 6 0x1d542228cd31a77177479d53818f1a1d8c9c052f19a6a4cb262fcc5f1ec541164eb8b4124be272c83089e11f2a4c1c7cc91e91bc6437c7cf8aa522c22adc822932ca70344f43ca8e3d06e21e349c092f1066e0d941b7836d1a76280c95dceaf1d662a74545897921ca3eac6a389c3139e3e443c58e0913b227944fd8f951f321e1c89e879526762b346f1836f1312439c86f8aa5156e49847d08993172a0be45a08b6d25762b7c57352bb95f23ea499691731a6a2c0457a8e3311de354c6ae925f241e4b345488aa125ee2b4c56f8ae2a1cf1e2c704897921ca3eac4e189cf13b227944fd8a0326094cee0ac8359258a0db41b2933b21ce4aec11c91dd037a499401783b71f05439e0ac8e5d04be4cec8734d3b8f263dec3c484f523e21c143838755193a3cfc86885ad24a238f43c383591a76144c2888ffb2482444466b929108964a8c2fe85fb1ede39143c185771cbe343c669802b1b323a740e1937125ce16446968f610f0a099c6608cc51ee534ee3c9878909ea1d5464e8f3f0b5a4944686904f18b2334c92085fd1a764a9c69852f18f1a1d8c89e87950f0e38f4914898914060d6477881211cb21e347fc938116da0dc475793830f1627640ac91a115be2b345458e0912f243947d589c3139e27944fd930521be05649558b951326351c7c88d590f0e0d6454e836506da3acc5528f99156e378c9308f9f15ce2be49788b011c664c0c8f688ef22d23b546a9935f074a35749808e0b1682483c7c38fa9259a48749968a911d1e4aa469a92f715aa3452978ceb3151638244bc90e51f56270c4e789e513f64c1486f8a9d154a2adc9308ae715f2351c7c88d591f32378c7cf815913261e1c8b98cfb217e4cb48a880fb074a2bd45718ad325ee2a8454892cd241e4c0492f899d1aba04b40958d5325e205ac47880a711dd4e0e3c487930b5a343427a8755209e316464e8f4b21a249042fe8d3b1a62113483e8c910d8247229c0c3670f294dfe3c2879324a21b048f890d520423f8a8bad1751b0532266ed8811191146be48e91af12354df6295852d0f454dee3c186b507ee440a9aad21d1cfe43249aa891d123639f406d8ce324fd4de66a88d53120e23c49bbc5a320e94dd66a88d5ca6e72a94972cab724c1375e56f8fb89b17360c6c54dbd84fa36f2983d3071bae27dc7058ce325fd48d65ef8b95246a4b947ec8acca6e30e84170916ea6df00dc1688f10a6db0e6c678536b923a400448d53699b060b0290bc24d242d4d9e7f286f4a6cb1e4c3aa9163193a333a77cc0411df14d8e4e189cb1ab64c1a9b0cae915f14d7e4ce814d133d4d764e18f81243a320c87151f98d4e47e49adc80d1e61443603a910ca5cf4bbc97391c4a6b3073c9abc1471dcd4bbe8e2827b25dd47ee8fd81ad19e544566268c4722294a462339290a47f27b44f78e81247d4d564bc8787243a438c82b92f9a5f22672683cb5f1a0e2d827cec99d2502267a6a6c4e51e314b966b392e4a3372f945f3919a9f273e4c6a64fb39f6635327cacf931f2935667d98f949b6736cc6ac5087a10e3e72748d08715b149868438ad69f573eac93051e9942247a292fc9a924bd4ba6974878a9af70d6c6bd5335a66a1e5a944d2890f1d49d693a8782a5574aac3cb51d198a247428ecd1d90f2146d628991b4a07b40f43ca516d989a45b2829cbf120a5490671e85f899db0f24676530386c24c0a6ccc08d1b31496e92d878e9ffb17dc7fe51f1a3e21e4a782cf050f2146ee35891ba9a6330146985315a62a4902902d20524813dfe7bf8e90a5471e2c2a4844b0b5a36c2974c9d921ae48145078a0b23d24ba2882c78501a244128efc7890b56477a82ac78505d2023c3cb816502c61f846c19055199a3d4c3538f2d1cce37ac12881f919c24a8a9a9c4071d754d460b0806102d540ae202902aa09701847b55313923a246c989904a9daf3b1c76b5277a4ee2d82884c78b089a4422691c61d1e4d31fe3c991f118fe39d29a7c791269e1e4c6698fe31a4631fc8f8534f8f261c2c27391f0a69b0e9476a534b95f22b7c5734d7d8f0638b47f184371af94d260fc8f2ca68f019472453319f422ba499852c9812e01cc96450e3a1c63a429a2caa5156d497692e8782a68716a42d08dd4a6831c3c5b052e595be4b9299fd14b1b6142ae3c587550b5a42aa99ec6ad05924ce299dc2d907520a5416a9195a38a4b8a92ed25d047941065749040a62b4c549024fa79afe3f8c21b8652a5df4bbc7184e0f95be2b8a99cc78322063b146329338a56f1e4c71d92b70862383a98ecd7f1fc64c74669530d9d662a2c11e930d153a27dc7cc8a111bc647a47cf90df22c22a947d68ab71f4e421c8ca53398e964a1a99bccfd02d543563c28c4b21a93e2e3a5918a9d133a247c54f078d7e1aec2d485a11baa36243c887111e0d440e8818782a66b0e8c6b39252a57b0afc95e4e5d9ca60ea460152798bae494493c4ed18f0a396c7688e5ca55b4ab48e85059874a4162999cf9f15ce4cc68b08af9265f45cc996cb510f261e445a08e29206d4cae92893299afe45fa993c67b1e614c967058d5aa6471ab416d8e3aa54f31349534d5f8e96357a6dbc4450cce46227bfcf7f1c1236da990c4091c394ade36e92b6a63f11246e6531d8bba175479e531b8f161d5422685b9215713d48555045a10e41148b94d559aaa)))) (q (q (ReplayFast.packedGroup 6 0x70c87b8acd201602949348e3315160dbc759824f04be2a7468e4e038f0e44f43ca8c570f1a11bc95f876306ce402c85d8b6d24522e543c390f7159a402c05292691c660d6474e81c315163acc962824f04be2a7468ec97921ca26244c987890f263dd45808fab1a8e270c4e78f910f0e3abc93389071bce34747018d510f16275c6898d9f1aba1d5427a89e51b623d34913922f15be48348224c338a7640c42b54c9d89c23baa95fc7870f064afc21d8795193a0cd43c6846f06b2168c92e86ab2206486c11c8c3324ae49343fc8c5706e244f41b7836d0492093412782670f1231ec3c98dbf1ef61e0c355846f26724cf4928828b05260b647139267263a35fc3b18785227631c46af8d1f0b9e333c66a8e451d5a059476c8e65039e0edc90a4c7b8f2a0dbc3c487870f064afc64e83350f1a11bc1ac85a30d56495c92687f90f263dec1b8878b0a7613d43c98c7b23e14bc67d48af525e14afe3c68763257d4176827905ca57f3abc5ca89c312f223bc6a98d570f2a0dbc4c48d5d24be272c3c38c9d066a0d649628eb3153a43947d589cf0ff21e4c71482f916822d4419b8f7b0f061e345b68a8b227a351c56f92bf15be3abc5ca8a9d1d662a2c4bc90e51f56351c4e189cf1f2223bc6a98d570f2a0dbc4c48d5d24be272c4f38ea31f2a3e643c48c9d05f22d0419a87f91ef61e345b6878706b244f466b8c5326762b346f18f9f25761b0448392fd26c647a486f8aa5156e49845738af91f524cb469a8af515c6280c9018ad2a5771e5419a83711ef60dbc3c487f924a21e347bc8a0325754afe722802f257e08f4580825f24fe280c95d8d1925222b3499d8c529ef31e243c987550b5a13d48e491cb9e76413c2ef8ffa98a70dc41b7878924a21e4c3c186ab08de1e2c3aa85ad09ea46a479d87050bbe3fec8278d0d20ba47248b5914b1e0e10dc6298f34993b1e5410687830d561e34237897911de354c6ab879516da1e1c1ac8a8b06e244f48728fab1a8e48a47fc8a030f1226246ae925f13a23e446ac8c9d23961d2c21d85a3249a440c92b8f7924ba4c2490d878b13b2435c11c929b260a4644566908d1952437c63e85cf1f3a334c7058ce1240a4b345488aa723ce3e5c843926122d235948a3914d1f42485c9c192bd1601472e64e8793227a1e543c392290f120d643c68ff906e2472c91381590f1616b43aa84f5209e417c6db8db0a3971e543c3913d06b23bc40908e59153a280c545897921ca3eac6a388ef1aa6355c91489891aba497c4e88f911ab23acc7cc89c31396279c751930521be2a9455b908706da0d9464e87890f1a315c5b691cb23da1d8c61c51698b461e242d890751cde10248fe4db79b6e3cea61cd3031d662a745458b952342374476a8acd18720e94930916916824d7c7059363259a2a4455092f715a62ba47d2932315be2b8a991cafb1f524cb469a8eaf15e9472e3b191a1159a2a2c4bc90e51f5623bc6a98d571aba497c4e889c31396279c751930521be2a745528eb3156e49845808d471f2235647cc90870f063abc9338fa1120e4bf49b192cd15224e0a64ec3670f294e0673387391da9315e62b87630f193dbe6d98d6298af25e48728fab1a8e315c4788d531aae1e541b789891aba497c4e88f911ede1fe43c993810f1a1e246df8e3d193a1e1c1ac87831d3a093c1268337006e097c8e590f7159a38cc580900b172a38a417c8b4116a22db45458371227a3abc99187890f2613d472f851326c94c8e4ec932306de1e243fc8eaf12f243947d58d4713a23e443c3835921ee2b347198b01006e1e4c71482f916822d4419b8a8b087235d44f38ea31f2a278456f930ca647435c9918f950cf635d44f08adf2619315e64e878d0f2a3dbc19b93810e9638f43c3835908761aac62b8037201643dc74e9269014a02a48468ca91df6305c2e787f90f260cdc71e835906e20dbc93592171aca1e2472285b119be36fc66b9281199e3fec73b4c578d561e34237938108761e547b787f90f260be47bd8e3d0f0e0d6488192572436315c6978d370bfe490273bcc591eb531ee3a5870b1fc63e9c3728c7b1ced49063a592410b9e194c8b68d7e993b1e5464e836f0f1132769c0878d0f2a3dbc3fc87931b7e1e2c3c984f506e24a8c3aa8c9d1ff60dbc72f4d75939a382c6858d751f393e2e60290969edf1e343b18f6e9fa313ac7a15383972a2a747598aa125ee2b4c5748af922e633ec85f915115ea2b7c5714e5f8f261e242d684f50eaa343464e8c5922224d92984c78d0a7616b4684529b86b243dc94d93089edf44f43c387951c7a280c5458f6f1c1225e48728fab1a8e0dc472c83591de204840ac878d1ff248a472f938313b23e3c6ac87931c522d447578adf23422b349558b951312264c3c4938116da2a741b2836d1d663f447578acd14062a2c704897921ca3eac6a389d91f1e35647cc8de31f3e1e343a58e3d0f0e11bc355908d1f1644547ce930113a2435c98290df154a2adc9308ae715f2447c0ac80fb074a1b6c99c900b03864dc497380a702e9447e5a08fa9265a45cc3508b009fa31e0c4788fd1006e3a740e1937125ce447c6a98b0126be35749808e0b13a24ba45a080fb074a3bdc0ba814725e9397e1b387949edf1e543c3913d270238f43c692290f121e2c2d6853b06b23fe41b8905f06ce1e4c855904f09ea) (q (ReplayFast.packedGroup 6 0x1b3c6504f859f0a4d3a82ec78706b2386a95bc7930f061e243c592a30b5a1d5427a8f3b0bba177c3338ffb1b623d348278f4b2296165c64883f721ba334a68cc3670f29436608f90d8a4d31e0c3c6846f0f124afc353879506e217dc2fa83670f2649a48bf8dbf2206333c1fc90bb1a3d49a63ca92bf06ce1e344c4897911de354c6ae878316da0dc489e92691ef60be468c82f91ef625e44c488ef1aa635741b38b010f060dc439c8b95256e41743208acd2661417617c8f7b15e21ce45ca87470e822d044e18793153a2c044bc90e51f56351c4c4899311de354c6ae925f13a23e443c1878924a241747048adf239e280c4ec90e71f66483c9669187154a3e5c85890871f3e4584996917315f22b9c748934f243a3e1c70592fd133a267c4838533254e4a0429c86c119ce410268ccd1920ba49e44bc90e51f56351c4c4899324be27447c889c31396279c7518a03260a3ecc7048f7b0f12190c566843714062d044e18a9d16023abc3b1867724a22e547ce8e3f15be473c7058f9913b24d8c7c38de3259a48747cf918715264d3c8b091e71d224b9a93cd0e51f56351c4c4899311de354c6ae925f13a23e444e189cb13ce3a8c50193051f6638245a08793153a2c043c1846f0f121a9c75787630cf619dc93c9251226e2e547ce8e7d204e38fc27a8adf1c16241c7cc89d926c63a247c28c1e9a3325e48728fab1312264c92f89d11386272c4f38ea30f2617d42fb8d471f221e2435385d715e2194c21b8431199e13c482e8a03260a3ecc89b526992f243947d58989132623bc6a98d5d24be27444e189cb13ce3a8c3c985f71a8e3e443c187890bae1e1c9348d1924b2270c4e589e71d461e4c2fb8b6d086e10c43218fe5159a280c9828fb31386272c4f38ea314064c1454e8b010f123abc3b1867724a241747ce8e3f239e382456f8e0b1f3227649b18de31f0e4b347cf921d230e2a4c61b52599f820ea43b192590242047c7c191a11ace1f8494e8e02a4d31e4c2fa85f71c7a1e0c35385d724d21e4c2fb8b6d0f121a9c2eb873914064c147d993390242047c91f8f311f0646843f092b4a67338f41ac8ef0a4d348f432983a908623f946678cd924d204846b38e02a1771e4c6bf865f0cc242ea93ec121023e359a63dcc7b0f121e142d887930bee11bc35384310c863f9493e4c7b8f121e142d887930bea17dc23786a70bae194c2188fe5199e13c49bf52e7a2864cb289bca031c122d044e18793153a2c043c4876324a247c45ca8e3f0e122b7c8e78f991f3a2764705920f1f0e4b3490e8c1fa30e2a4c9a791e726673a448439332a65f45849974f3589c2373e6e78cd2a6632d044bc90e51f5626244c988ef1aa6357492f89d11386272c4f38ea3153a1e0c2378d471f221e243538eaf0cf619dc9288f9d19a639f471f8e0b204e4d8c4838a0323d23ecc966935d1f32461c549934f1bc6479c7488ad326614d5697e8f8726a941063b087a2a69f2a745498aa11d664bda95bcf7b12f243947d589891326497c4e889c31396279c7518d471f221e243c985f50bee10c466784f10c8a2b3431f8af11ff610dc39c8b951682270c54e86a7256e494482e934f23e238fc70490630dc2382c7758a0326c6384c98292cd1f6627648c38f991f0e2a946f1921d21622a4c9308aa11f424bdc8b08ad320824cb294ed2a31fc9496671e878706b23bc268cca9d1c7a2c043c1846f16da1e2435387390c8218fc5ca8acd1a321f5c7fb8a03260a2b7c7d98eaf0cf619dc7ce8e0b26c64b348c38aa51f2e42c46f192611f3e2b9c57c917319f64cb492c86d9253a35fc1fc8c5d0b2a3cd268cc3591de1380e3b1925320b949a61ac8ef0a56b4a8c7f2905ca47f1e243c985f50bee1e0c2188ccf09e219145668fe5086e280c39c8af113862a74580925120ba47c471f8e090e123e6456f91cf1f3a378c4ec8e0b1f3e483c7c392cd243a461c5498c37a3ce49849c151cfa5221a647bc505d8f2617d43c4878b2546384c2d684f50eaa3fec82e4c57a2024c2295fc795041a4afa85dc4eb1e754afe3c38795257e38cc85d83670f261e341b787891c520d6474e825f049e0db462b91cf1c4e3dd461b900b006e0dc489e8eaf0d821e143b19045247e0c2c18683372242379c05192b4a47f1e1c54e897921ca3eac4c48993120e35446ae925f13a21e145018b9521421e245b683591ff248fc805846f0b4649a405293091c0548fe69c89cd0f0e43dc566900b05c20b5c7198b0106b248fc56f878703863acc4bc90e51f56351c7c88a8b1ab23e646f189e71d464c1486f8aa5156e49847d08b511d3a00dc68c8ae716822be407d9259074a45cc77b8cfb217e307c8a88d6515ea019c5718ad325ee2a8454892cd226e4b9c0ac8174a49b305c66852579f424e0a822c7930f1642ac3aa84f50cce3cea68ec48108fe44447f28bfb8b9e3ba2701cde70f1538ce10a8e32a1771e54106879506de262495f87871d660d9c8e7878d18ae38cc71390bb227a1b043c28907214234e4757878721ee2b3454e8a8b12f243947d58d471386273c7c888f11aa6355c6ae925f1396279c7518f951f32378c9b191e921be2a9455b92611f4238cc5808b6d14064b345488763270542ee3ca820d0f1a11bc3c392bf18ae1e545b6913d201642ec3b18b9506ce380c3c383591d3a00dc19b8f6117f6) (ReplayFast.packedGroup 6 0x4cfe3c38795227a4cfa6b8cd711e6a00ac66b8e44996332c474b4c7798ee3d326e5cf4d256b324466951f5980a47d299fc3591c353b163ca917f24d24afc89e878d1d8a0cdc19a86a706e21e1c99f92b51c4e1d843af8dcb1ef61e2c3c4879309ea3fcc38391f09b971b043c2533fa67e372a7f9c30d06163dec3c9878b0ec61e242d684f521363e0c66683830eb2335c8cd91f126621aec6538ffb1b3e37547f992b69e6b452c79a4d718f0e070c3c48d0b1df646646b8928125ae3f8a995cdd50f461c6c7704fc58f1216b428984091a193cd63c485ad0f2613d47fd8ccf2092413c79a50458f0e070c30391ef21fd41267fd90489ee7180430386091cea1c147b98fe29dd7335c9a88ffb199e33f4775533f89024cfa762d17f0f1a1e543c3926903864afc1b8913d1d8a01b41d487930f161d8c3c485ad09ea1a9c95a8755267e389c79d8cd5208a199c6d892271f8a4682762c79522fe1e3495f83711b96120499f4dcb8f161e242d6879309ea1a9c95a8755267e389c79d85132056199c2ee86591e963d3471d8c911b954cfe3c587890b5a1e4c27a86a7256a1d5471393311e76199c99f517f86ce1e529b6c3a126d934664088ddaa4d34afc3ca913d0f1a49a468c917f0f061a9c237910307f2496c13e878906e20d9c7628f7b26553b161d4876324a545fe3c687890f1634643c192bf0d4e11bc88183f922fe3b1463e926924b61d2c3ca85d706e244f46e783670f29373e3c98fe309ea1d8c6e7901f1f8e1d8c9bd4dcf8f263dec17c916d1b9d346689e8795257e1e349348d1906ce0dc41b2836d0fde3c1c186830b1ef61e4c0ac878308de1e243c392511c7e09f41d4919522ea1e142d886c121aa439c81090649c7f3dec3c492511d5e0be45a0830d06162a743c98e2916a238240ac897921ca3eac4c4899311de354c6ae925f13a2270c4e589e71d46351c7c88b6d0f061a9c2eb8787159a4c9c71f928720c6382c9b191e91f263e646f18adf18be4bc47cf89d9172a42ec76b837d070e4a24549934f230e3f7c8f38ad31d224b8c5748ae3032a066c57c8af51f5234d47d6911b16ae2d9474a8df51b66358c75e8d3316c62d545a28de11f723edc9818d45238a0b8c1608ec7140648aa978ca9d0f12494471f897921ca3eac4c4899311de354c6ae925f13a2272c4f38ea31a8e3e448f48f931f32378c7578b4115be317c7cf89d921763b5c549934f230e4bc2783c1591e0e1d8c80f4f078ec61a9c3c1897921ca26244c988ef1aa6357492f89c316da1e1c62989d9241e3c1c8f683591de13c1e4bc90e51f5626244c98d531aba497c4e889cb13ce3a8c6a38f9123d23e4c5ca8acd1d5e2b7c54e8e0902b21e242eb8ed527020e9463c918b16823e747058f871bde461c5528f972162378c9308f9f15ce2be47d4932d1a6a2bd45718ad3269e280c90e4f358f263f8c2788f34a1cf1d446c38dbca2eb3b1c681519585960a541619194a04b3fec8d18ccea5e3479c5698e9115d22b8c57c92f0a50f175c353932724a21e4c9438fe319a64c7481291f10bba328c2188d8709e243c48ba8e68a17738244c489791aa635743c490631c163e1c501921c98bf1e2492887930f0611bc2d684f525223de48f886bb0d7e3f8c9a183f918bd3b5e50192cc98a71e4c3c486a70b5a13d494887551e76177c7fd8e1d209e314c6028c59236a0d643c28e1b05d2047c8f68dd12076061c0c58ed698a73f948a58ccf23e24a1c3708eea9a331e34934879506e244f43c383670fde1d8c68c937b1ef60ccc3c483670f264a8c6294d199a321e343ca836724d21e0c95f8371227a1e1c85d8f7b06661e241b387932546314a9bdc27d0f161e243c984f50b5a407c9bd8dd1244e05840ae87591e763a84741903b18e633347f18cd51e724a8c7f250bb8f261e243c585ad0d4e175c99892a31ff64c9c3c9878b0f1213d43aa8f3b0bba3d2c8278cd320be32441ac92271e9a386c85d91ed270237fa68fcfe31fca3ce29bdc7890b5a471c8275327886e4c9a68cc7950f1a4afc1b88367256b17dc3c992b50f1149a63c1878d08de4afc353879524d2389c68c917f26f61e241b387931b7e4cc432e8d1f199d4ade3c484f5209e3d2c9be8cd2a6ab275c3c589c3131225e44778d531aba1e0c9aa87889c2f247470b891a9a3334643c9897921ca3eac4c4899311de354c6ae925f13a2270c4e589e71d461e343c192bf24d21d8c5ca875f0ec21a9c7138b0108de351c7c8879516da1e241b8913d0f0e2b7c7579267153a241c3f792fd26c647a47c992b71c124cc48738f7b05f20ccc5a08a03259a461c5528f972162421c7cf9161265a45cc57c8ae71d224d3c90e8f8713b216b4948875509ea3fec8d4904f0e0a3c1c6be50e78f264cc470481590f0611bc3c486a70f0e439c7338f571b0e4e044bc90e51f5626244c988ef1aa6357492f89d11386272c4f38ea31a8e3e443c492fd26c647a47c98a9d1d5e1e4c5ca8b6d0f061e1c85f87830d4e1e1c21b867b1c7649f482e50bfa0ba048408f8a0323424b345669187154a3e5c8588de324c23e7c5738af922e633ec85f932d22a21b643718af524a247c48838ae309ea177456989d91f3a39f47c250e7a1ce04843eb811f1fee468491e8fe90cb619642188f3b09d613c4942902b199d439e1ac8e1aa39f10dc33d8652a663))) (q (q (ReplayFast.packedGroup 6 0xc349b8878d0f0a36fc6d2505b8752494c14082831fea0ea40ac8f570e96175c88781c30f1a36fc6d2878526e203cc61a905a9dd71fbc3a587930d4e0dc47f7901d0ace3bac7bd92510f1a40946f54c3582fa05d26d2c6a71f921b047088e26a04b36fc70893311a3a4092775c6a7203a3fbc2eb91f90e961e4c77587d71fee1e346df8e112662389c68e8ccf0cb240ac6f584eb0cb63cea775ce1b20460d6c8ec51e3a30e2a9295bc0311ec1328699f917f24d21e2495f8795227a1e1c65092b7059a09f403683a9054e070c1d4815900da05ac67e92e323c60b343c986a70bae0dc41b2836d1dd61ce43668da52332494470f91dd238a30d41548e3119ba00c47d38f149dd71fbc0ac83a900da43ec3c68371203e4dc47bd830b066e1e1492886c108f616c477552b78f1a1d8c3c487870f2a49a4650878d227a4afc8bf933f256e1e142d8847b0d821fbc2eb8371225e3dec185830d066e49449b587891ef649443c285b108f61b0435385d71fbe01847988e450cf635fc66a90950892197c87892eea6d73bac733923d1afe101c84a8ebb0892197c93d90f11ff544be3c3879524d2328489e92bf22fe05642eb912f221e4e048f683591c3544be89e917f02b24aac3c38795257e49a499f8ca1256e1e243c687850b6211ec36087ef06da0d9435385d706e244bc73383a5074248f463c936b0cee3e7456f897921ca3eac4e189cf1312264c4828d511aba497c4e589e71d46351c7c88e0b26c647a47c98b41172a2b347578b6d14064b348c391e7131225e46a88d5d1c1638244e18787243a4d747c388f118a627628f3ca93154e479c7cb908724c23e7c5738af91f524cb469a8af515c64d3c569512f82b24aac0e19253225e47b415982bd0056386c78580b706ae47d2775d00f0f0a05640e18e4f25c60664775802b214e3c2c6688c0519c638e475d8ed119a6131c7894eeba01e05646668d831eda05fc73252b78fde0db41b281590386175c047919f05d231ec95b8739221e3bac1cd936d06fe46940ca81cf02e63b9c09491d0a56f0ba43f7919f011e0db41b281590386175c95592b723da412c7bc9181234a443c9b68195039e426a95bc3591c3547460988e1a9dd7056487d92e31b0606540cd91a498f705641868e451b06412a84dc17302523b9a897c15921f6360c9294ca1a2fe05643ca933f24d24afc3538371227a1e1c3f78ca100da0ea487d878d0ec64dc43c286c11c4e17dc2fa87890f0a16c423d86c10f264a9c8978f7b24a24bbc8b88449213544be3c3806d21f6468409083591c3532866508785267e1e4c953897921ca3eac4e189cf1312264c4828d511aba497c4e589e71d461b045668b011d5e351c7c8917f1c1205643ca8b6d24d21e2495f86a70bae0dc489e878706ca0db43f7912f0fae0cdc7fb878d14061d8c2d88e27260a4aac7c987610ebe31ec4bc90e51f56270c4e789891326497c4e589e71d46351c7c893051f261e4c3b18a9d0f123fdc5668b011d5e382435385d71cce1d047758fdf1e62474433a8f9d256e382c4ec93631f0e4b3490e918715264d3c55291e71d223e5c8438fa1270531ee887923d1fd23bac33b86790cea31ec1d08f9d256e23c49b58e0b13b23e0487193631bde2a4c9a79187154e479c7488f97210e495a897c7850f264a9c36086a70bae1e3471387610ebe44bc7bd82f9066641143a08f72a25f1e1c1ac8e1aa5df1e242d88793199e3fec2788d9523e2101c7f15371875205648cf8d672096460284dd0951afd3dce3c380371ec2342c7b94ca1a57e1e1c89e87950f1a1d8c3f7836d06ca45fc93481590386175c6508787227a1e543c687630fde0db41b2917f24d20564733909b0fae0cdc9558eeb00ce05640e1803726e24bbc6788e2101ee04a46b2912f04853286887923d1c9e19f48a48ca10fae0cdc77592ab07424db401b92ef1aca05cc1218129225d328665087870f2a44f484d837b06b2386a650c7950fde45fc934878702b2070c99f87930f124afc2eb8371227a412c7bc910f247a393c33e91491942048408f8337199a3d54796903b1b0e07e479d8cd109d631da897c2d70f42073c7734eeb82b21e1c97792e2a1371e543f7836d06ca45fc934878702b244f484d8eeb0666391403092ef25c53bae3c383591c354bbe0e1803726e24bbc12182d7238931de66e8d7e99431e1c84d8e4506b2386a7bcc7ef1cce1ce49c09181066e426a6b8c1651ed54cfe1b38794a073073481c4c898f1613a42bd8c889d8b0d6470d502d8cf640b28bfc78b24d21e2495f879506e244f48bf87931d8a1e3499f8f7b06160c3419a900f1ae209f484f8f75254649447bc4d7186660cdc19a8f7b0f260dc46b885f5194135c6186830b201e0be47bd878b0f121e1c3c685ad0f2613d435385d71ae20c34185900f1ef61e2c3c4878d0b5a1e4c27a909b1c8a360c951875524a205847b68ffb1e763de46cf904f22d6196463b4d718f0a1d847e28d7122961e1423d8f7b0f1216b43c381c31cce1d043a3874b1dd639140158f0b1a163bec602912f209214cc29c90a3088e32c43d14d71a47a31e46b8533fa2fe1e4c3c587870f2a49a4762878d0ec61e242d684f5257e1a9c2eb8371227a4cfc09087d7023e0ce48f68ff71ba2413c7a587591e7636ac796900f199a05847b691a12702367c63c8ca51b95) (ReplayFast.packedGroup 6 0x4ddc3c651f7a3ee1e5281cc2df207136f66de8796a64f4c9c3c7523da47a1e3a6eec7971bba3d526f2cde50f2d4aee14192baa087022c82150b5a16a1e5268cc78b1a323d4271fce3f0f1d42962c390a4a097055c825519f8446467a948c62925213f263148fc8a06b40d45774e7797de2fac874526b97ea2fc48744fcb806e3f2a99fc4b7267d4c3601c8f10a3f347e43c74d759fc6334c2ee9106a61f07a49878fda9bc310a46f04e5f8f2a37dc3eb8ee2a647489c73387311da930e669a8af515ee3abc5678fb89b6f1c84674529ba5361e3a6c3d2271b0e1ccc7aa52bd8e423a6290bcce11d9945363a087470f453d267a4878ea5174a2c3c35169823638f41b78df6a40b1e5c975901e9e031e1c1ac803705b638dc1068c1721ee07a47fa4f49875205643c7806d1e923c7c60c8c2f1819391e3c883af0f2207b47234f038f263c0c3ea8f00a06b2bc48a390349cc31e1420484771cc14a6e0f48f48a24f0d6489350eba1d611bc71752038f2a0d3c17c8fdca577018c6b84cad869e32b299dc7650f1948567718ed98eca1e32756cd6524ae357e03592e2a67b383c57d523f8f2a0d6c77851d58a2a1e3261ec6830d161e8a620cc41187a30fc8ea53399b0e1d4c7aa4e038b9a3ba2849c7830d5e424a616cc2d04be3a7294eceaf159d3df67be92cc986f43248745259837e06c40b74c1f83de090a813c6c11b25497674e925ca26f1aac6954c0f80d6303c9714f0986b22fac5f68f08a5cf09a48e252b7a56e33428c6c1c3231949e66b28c9ea3f73b248fd50b586de083485a504380e6410a6b0cd610f2141060318f3699cf414c0d081a70f413e162d585b31d31488674c9220a6c706f40b84c0989e24122790c1c31c62303407b8e209c8f1e4407d8e4698ab44f43b19252a33b44042d1919d0f0d48c69189052a08f411c30b8c54a22f1e3c88b8f20981f1e3c6079117181141864e590d713ce4182742ccf909ea3a1298ac78308761aac6c74c09981e30247904f7d9aa63e244c99301139a3df498a9362a6672d04999505d859a416a93ec5411d9d42fe1d487650ec63d5a6bec5151bed48ae1a68eeca1c727648715277a4ee2d7a6a2c06121f13ede3c2890721423a1a70ac7830d6a38526f0c4411d9d34ce12a87ef04b53fbe3c7862f1fdd3db63c78f6d1e2e1e0c7ef86ab1c753af65ef8d6700ca3c5a8f0c6c123c143a68748786a1531e1c0e190a89bdf1e0c03681c32339320e47887830f0a241c850935c9d13270c3c589d91c124b6a9b1cd531f12264c9808d5d1c164d8c4e18f811d12320c6f74da98f0a361c1de878b089a36a26b1cff506b20d1a823d0470c32315287cc0fb21f1306e60d8f249b671b046d4536f8f06070c9b74df59bc63e7a85dc34b04c63a72959c3c725654bc61688d8320b5495e12f826524ad317e97591a09b5342546d452879c6209bc8e251fba33e333292bd25723f5419631186c11da138fe31187410cf248f2783c3bb05d633ba85ed06f251a42f25fdc6cf17f54dee3559284a35744048d54dcfa5d64d32862c755218938166bf8e0519a54b5e3c5914b22113fce226878a9e6b1d8c3cb4e399d7638e46924c0d9c6230346684dcb82fa060c0b851aba35643d2652c19902d932c63d091c5037e05ba851c623205931de0cf8cf29ee7403c16882c0a2c711fc8b1535b9bd635fc9ad52af9ade4aba822c53b0b5e342292bc1b703663342886c785048e44346b24f1d81aa3c7274acb6d1d293d3e7a68f4f103e1e2a9c1c1611ed9426e0b08ed4a11f1d2c8474f79889a35fc2ee87550ce530360338c0c9a4b1c143838d24a3ef046c8fb51d182ba05847644ee79b5609628d2c299051a3b52768c6a71c221a8a89ac9cb226a4b32959c355256547d62d78cfea3871e1406791c29e17065c7854c2d985630b48e05341a6822d7a785c0f91c414d3e17c8ee298a727dc8f450a58b0a42949175373a1be4dca619cc4909ca30ca8f3c78307f212d47994ea3897602da787c03705a23c3a605cc0b19a14bbe1b887949ce720ac73950f1956e421a9b5d21d1d624d72897c5d7248d3e9e17c9022992b188c64a50ff8f0e070c87f502582c23fd2653c7890f161e4c27a904f1d423d446398ca69b4b415c9b8d0c925f1315e40a8c56a60f270c4eb878b24be40bc98351e1889a19b2939cd7f0a6a3a6264ac7951a3a1e5c3b1878c994f3ce46538c9519a537562988dd49ed71e144839354a0ab0d4407d83af06393b1610a91c69ecb1e144828f649a3b1e1c650879105f20d4492350138f1a168c2379308a6f34de43c653319cce1cf49294c898f1616b429d8c88a2ff2e5492983a5265944c60ac9130a5874b0c48e52bf9fea3bc2775cffb0b32385286acc4921a949a657a8d3499431e541b78ca0a67f16846c74ca199424cfc89e879524d23bac3c692bf06e21fbc8bf82cd04fa416c3c487850b6211ec3c98dbf0e961a9c2eb902d1f9238449988ffb199e468c68084091cde183498e517f8f2a328499f8787227a49a48bf8eeb257e1a9c80e8fdf0f121e4c3c68dbf1fde38443a590130fde0dc49988d1d1ff6333c66a91a31bd63f8c92884eb1ef61b34762811f23da4c843c290551eaa3dac93991e0a0b7023c68153218f1216c49904eeb8f0e44f43ca92bf0f1249a48bf933f19421e4c775905b0ec61e3282dc7ef20b6)) (q (ReplayFast.packedGroup 6 0x4576258915d0252474c3c990151bd205646da920b25f145763cb899d133e3ae429984a51c021e4c80a8de91b6a30f48a492f8a2d34c044c98989023645a43c6915d1ef616843b185970ec21e5c6fc82f91c8a1e4c3c88161202a074495d807720961e3c71d83810cea3a6474293430e4247c2865ce671e554f1680d85970f193bf683093049a9f1e0c23792929cff188c31c878f075236729eecf7b24a1367673287fb1b3942d63ca91f70ff642d2897c2f9225d300e5f58bf318054a2e9458f86a60f16842d487a29a87350c3ca53118bbe3d1a90bd21720694e7e9cf8aee9fab1e3c1418fd4a5a30e9417b8f569f2f3e5c54e8aa4a7c725e43c393e30f0a24146a891931aae4b443c692ed262216c498393dd0f294c1e4e181591396280c3c589d713c24b3498389f71aba39fc6a789892626456447884630f2a046c77e8bef21aa4f129e4c4ef25ad4f769f189051aa2464c96892ed0f0a1e344bc93dd227a1e1c08d93c921954f764c493dd1aba3d9470588f1133e118c9ea86c123e94f563c292270a324dda9f1c78727c61e549e4913d0236432a9f1d3e3120e35448c992d125da4f549e489790f0e26249ee8d5d1c164bf473b905120c6428469c878d0b5a1e5423793c5227a168c3c984f5244e467c975821d271e4f443c88d3b8f261d5469d9030a7a31e541a88ff726114f8e9f188f11aa6464c96892ed27aa1e4c913815920293a0e8c28e82a7c74f8c3c480491aaa4b449768d5311de4f449e4878727c2270c0ac81611396280c4eb89e1259a27dc4f689ef1d0206c43ca811b1d9247ec1b790cb1dfa07e47778dc5079609a47214efd8f0e070c93f80311df94f869f193e10f1a16bc231878927921e1c89e93df023a432a9efc5a3244e3422865d3d121964f7c5f392eaa7c74f540ac9227202a1e4a9f0c1590f154f7e3ca836f1bed4f760ac878aa7b7354c6ae4e8d9d1a3cc29ecc1e921ed4f5e311878ea7ab1e343c387950eca47448e953d3a01a3cc2619c5a308761d2c6194e8da01a3a329e8cbe117d24baa9e3c97921ca464c9e39378a7971e541ac8eeea7934f249e58d5525a24bb46a889051aa623bc3c3919f0f294f2e9e58793060a1e529e7c78f19ea496a9e6c7910ba61c2477053cba796489c0ac9014a7971e543c293cb2792467c3c35113a2264b329e5c9071aa2464c96883851aa225e497e8d5d131247dc3c353c9a5d60c2c3ca53c78a3e146c4c4899f27854f164e181591396280c3c589d713c24b3496a89f69dfb1e1c4f690c902ce3bf2952d14526324a9473e53c393264c02770cee10f214b460ac8a0325a13b3e2ab85691d9d3cb61098f2c9ba73dec1829106a1171e3c6ff86ad21154a4e94987829cb71e0c72d8dd2a36746cc3c853c18f1e188c6ff53bf8bb617247a353bd93ca27ea9ddd31925a94b6e94592da99ff1e142dc8cfea77326744cf85330a721e8a7edc6ab0f1e35e47ed53b788761272844c62f211147de3ca836f041a47da71cce390f094d4e3c28fe31a4a4d4a9dacd9f1cc14ece2fb8d00994710c47084caf8f2617746578ca31a414bee72983591e124bec66853b19e4603cc6e54ce595de2bc41558ce518794ebe3ca820d1c0149b63c992ef06de3d0c3c485dd1ff649b26d9c7850b5e11346d9503199a640c42228576a75b1e242759320a0ff16bc83f53ab8f2e0ef46ee53a9875a45ba6c5cd8b0f2d4e9e70d83590f0d32762738c9ca74b49443c44cef86da33ba9a2cccf1c223662677c3bb19dd4e2612f9388a5371e3c03683a92535344654e8d1126894e8e33191069dc33b7440b8ee0a74316c486a5029a0521e129cfcc3d15e14e7612f826518054e6e8c290ef1ead4e6607180691e294e5e16d80371f994e56217901aa727079c9a45391989e312c62887551c0945de8bb8794a48b03c4922538fa5de397a9c6c20d238d3aa64cf899d13da27bc950858f1d514e2e1ac820d244539363c191011c9a3c429c4c1ef047d3f2e7e58786a70f2fcc5fa820d1aca07ec1b391c09d43333c67e80fb20921b443c84c73a5d60c2c6e85085824208648424f519ea231cc7504ddb9bb6361c7a651ffa30a1d448ff5385a01a38ca9a7c795069e4d3a68ac5dd0cfe19c27e8c7151fa136de30f85351b6d34c6222867b0ce537de3ca8ec91bed33160ac8e20a04f11343aa902699831e1422686c10b5e11ec7694d2d9d9a337481a4d99a25a380a687c78b0f1236c4222875509ea417c8278cd31fc617743814ca78f161d5465352558452495297ac30d1b05492e6668ec324954ba61ac80371d554cbe3ca821f23a5422e797908b1fbe3c4299ecb4115d23e9499e932ea23f45446ebcdd715ed44561e6821f20b949067f290489a6f46e493b51b1a30a1d546fd878a9ec73d8c86e91b0a1971e5411190caa25f40348974d2fa3ee1e1a82ec27d20b941de0e19076a2b345643c3534da69a1e5a8c2d1850eae1e4a8c8d191201a08e28d7cc4f189a42848d78784a0af382482b878aa013333c20490089efb3eac4bc90e4a44348843c7532ba6561e42987c209261d45fe8bf8796a32b0a4c8ca4c09987e3022978c20b25e14436125910ca6b74d6c3c74c5798ae1e32870d0e11ef942f685e878e9b9f373c3cb4c3398a230ca99fd33f0f053af60b08ebc9c071b3c70150bb841a42ea787cf0f0f0547d68fa8784a6ef) (ReplayFast.packedGroup 6 0x3c5a791c30d1e45393e0e18e4e9d873b0c811531fa63e1e12691c78308de440a9d1c665274541e68c287511bb931667ef80611b1d316e62d8c591aed331e6648cc7197e332c83c8d22a2ff16140ce878aa65b2db43ca879702b22e546c6932d05f245fa92acadf24aa3d244778d531f123eac6a3933b13a23e4486b89d90f161e342d1920f23d23e4c3cb81590b5216844098b9522022a746888eb30eca280c9669187154a2adc84390b10f2a2db410693af0f2a083456f878b0f2e056476b933d04fa0b2480f811f061645d29d7d3af1806048408f820d0f2e05641d48e53273a46846b3905d1c89300e3c78acd1d5e188c9308f9f15ce2be48b98cfb265a0be41d280fb269e300c62a50b18eca1e5c9a3c795041a474a9d5c7970eca05649d583050f29417619b905d268d3b5e8f48f931a222b346f18adf0f261e2c3cb87951dae461c501933d23da42c28cac3052755300e0b58d1d17fa30a47fa512f86a244ba688ca9d1d663e6292ad2551a22300c5668b011e9223bc6a98f891f56351c99d89d11f22435c4ec878b0f1a168c90791e91f2616a42d088131dae461c7cb8de3232a4cbc3cb5195a16249545668f4911de354c7c48fab1a8e4cec4e88f9121ae27643c5878d0b46483c8f48f9316021e5476b91871f2e378c3c78eaf18061e5c8f68a9d232a39ea858cadf0f1e3abc7cf878b0f2a280c5b68623254e1aac566879702b225e44778d53172a2a7455290b124c241cc573811b023e048457c8789131216c43b091d51aba38ac9a68ed50f222d047338fa923164cb47ce8d351c162bd47448ae31d262b4a715c7890f1e188c0ac8f7b06160be47228ec70f2201dc7158f6d1fbe3a643908c5d24a235fa8cacaa5216134466018b010f264cbc3cb4c0396021e5c1e68794a4ab49545808797079a1e5292ac78b0f1a168c8808f4911de354c7c48fab1a8e4cec4e88f9121ae276490791e91f261e5476b91871f2e2c043cb827d0f160564729901f061a0c2c76393471fea391492a90350752300c68890871cf71e5c10f878b02b239ec10f922b0f161e5c0ac907304fa407c6de830b061a0eec8ca91749cf71e3c13e901f06160c341649174a0e71e5c9978fa716822db45ca8acd24c23e84839821f1cf61e5c18693332492360a999c797061a0c2c10f91750c460d641198d1d1dd939ee1ac8ef0a0e741cc5698ae915f23ea49968d3515ea2b7c571522b86ca48aa99ed1e91f264b348c38f97153a2a9485890870f2e3e9c5a0932f043e2db40ac8b95267a1e5c0ac83592492386c722809700ee39ec757878ea67b3e7c8b0932d22e62be45739261159a09f480f830b061a0b248ba53af9e9223bc6a98f891f56351c99d89d11f22435c4ec878b0f1a168c90791e91f26440450192cd230e3e5c3cb8159172a2c049d78a9d154a42c48438b6d1f4e1e445a0933d23d23e4c96691871f2e2a745528b0126661e4c3cb8359216a083470d87891dda3dec17c92ef0f22499c31192510c02182468e92a7263a08d425a840724e23ca299ec78f159e394c9308adf267a2b9c5698fa51d264584744932d25da45cc57c8359041a34b477692ef27ba4e9a999cb6d21621e5c5ca907306b2386c17c8eaf15be4cca82ec0c1017e095a9d7d3af0f2d3d2650189d926761e2c3c685a3241e4b344bc90e51f56274486b9305230e38244e18d491f1e3e4c7a4905c9ee33dc477b505d96023e5c54e8aa52162421c2d485a10b461244246879722021e545b6919f20ba1d949d88f7b060a391417c830d0f262d4482592bb26a21e445a0863907021e3c56f8cfd1c7638a43b08eaf0cf219d491a8a8b0bae4caa91ad2350f2d4ec6580879702b23b547ab8adf0c720ef49038e3d1cbe4ec403690fb23414ec65b68795172a1e5c3c78acd1d5e34749308fa118522b9c57c917319f64cb407d902326a23fd282ec795233e1e5c248848d1cce0ea482e837b276141763b2905ca763412c722505d8f1e1e543cb86231ad2083472f4d699ad21e3a7a4c78b0f1a168c3cb8491091a44040478f490f2a467c10f83cd18f6417472f93b11cce188c6b4cd691a394ec63cb83cd02b23b547ab91ed2762360a662c0f719893d263c782cd04fa3d2294dc2db25354cee4bc933aa35709ac973533ba3264cec8d587971cae0a1414393c50f29395e99d91ab0f2e395c1e687949e931e3c7a4806d01a24e1601880b69caf4cec8c98d51120a354c4778489090a123c8d5848d0f2e023c3ca821f20ba340c72b878ea5131e3c9448739270935a68068e34a36b17dc8da51ab8ec61e329e2c78706b2354c4778d51120a4f148fd51cd819e47329c2d3851c693aae01b835905a208547555099a24202da680cff51dd94f167fa8fcaa677355499d91931aa623bc24693c50c461e3c31a86330c721e548c98d5311de1a743c3878d0f2e44f424784850b4616642cb90091a0242641d487630f2d426684c806d0f2e05646c68dc323561e4c6b48ea0a1331e2c80a84ef0f264b5c1829098a6771e5436091931aa623bc2428491091a354448290e50d4638f499d8cbd0f0e35548b48d5311de124424286c1197a4cec3518e3d091212346a88905220226744cf85331d721e342d185b10ec6165c3b0879722ba26744cf8eb90a66418c828926b1cee110c2268cd325f21e2c671914902b2303472e8c3d2195))))) (q (q (q (ReplayFast.packedGroup 6 0x359c858527d888210ac93e5037a2e62e5481b5399a7321e0a697c795041a34ba91cd26b26254e5e01b82db03e64e5c3f59238a73b188c9ce53298c464ca2992d3251fed3a869318ad2a15f264c85750078f161d5480353c5a57647ea8d7c9d9235e1e2a697cd2f0f29395e6a88d53120a4aec4774d8b8f2e0c141e68d8aa2071854881532b959e4b9291ad2f71d214ae695c8dc2a2eb0b2410591749b33478c6cc53b195de0abc57853a7952249827a4c7911e924d328d7d2e1235d4f769709324a5db0ab487451f7939647da697c36f1a5d49869389260a76f1ad49db53739d664dca840c79505f242026a7c0372436353a854c787199a3fd48544c0382421e1a9ebc78b13b238249094dd9879a37627e0c54f0aa23f028dcd1b92282134493b4d999d664b9289ace09226946be4f08ff79c1247aa8a8c9c31f65463e8c791509d87188c6f5503380da40ca5f0c79517ca2f8408f8ec29baf0af45804c099d62270c830533395224cca9dbc5a3276d4f1e60293c69887310c61f8fe518113af66cf8ebc9d1f2a4c747524786a2491a8c7d18f1bad46de7e182c90d45497e3c286c108f616bc8d34e839f0e4b7c8a292f8a3ab049c8ea87889ea7494c76a8f53244e3a0a980c9791aa5357e0cc8d5e9e5326247945261a4c22a7455051058f0a0ba48824e0b84be382a937c2d722453f46679823ca40f1abc9034f438f263d0c7e8926e9a3f347c3c94d539aa64c0492f91b727b54ae61db83bb19e53ece99291eb259a44be7048c5ca0eb1e1448290c31d0d42be98090af1aa13c0e3c983671e054f1e0248e1ca4e719e49be9272a6431e242899320a79f4f3c7bd8787278e44f472f53c7841a1e52943c67926f94b9e97382731c614b9e9739286a013402486b4fb5877a05647da53cf86ce1e5262ec9d725bd4afe3ca8359257d301e6038cd0a3ef27846295193a32645ac3b2879715161e5410691f70f1226243c391d30f2625e4872899318ba3ca4980925f120e2414828906327b6467c47886af236a4f3c99d85b10f2a08348e987930a7613d49e390751f4e34ec3c853cf8f163e943c793cf0f2244bc311935a98bb25e4872876523261e5c3ca820d23ee1e244c4878723a61e4c1ac8d47102a45ac5458a031f2e31746aa853b0b5a13d47c88fb3260a48cc95c8dbf1fee3dec18582f9061a46bc28a90051b3247ec482937525c241448318d3aa35f4c2480985610aca1574478919927b61c249708f9d235e355c83e89069fef1e5c0ac879506b23fdc7788e59261204842b2856323424f5c7f452b9a3ee1e243c38a03038625e48728c5d23261e5c0ac8f970f2a45ac54587650f2245947d382f90a2a3fd49a692b9202601846008c02a79f36fc9e74fa58f2e05643ca92bb1c8a39648d04d998a26335c7088d991ff547de3b291f70f0d35466a8930124be46dc9ba4f299f1e264c92f897926e939ce739878ea4b725e46ab4e738bae1d2c739925a9dfb352477e4c5d9ab640247c88eb118b93e5e6ad90091f22435c62e526d86ce49b2835d06b0f11498655c92609d232ae474850879572421a8c3d1871f2d49c68c38aa6a1bf437c7cb5333a1be2a9a8f4c9f923d14b364fc92cc9efb3df44e74d559efa27426a3cf7d1a8d3eae7d589cea0133eac4e84d5b9f56351a8acd1591ab53e1e8ac8f869aaf45644e64d539aa6355a7c4cd531f1135466a88d569b2b36543c953bfa77e333a7edcbe71fb5329e65387929a0334043ca4c1b845e306a820cbe720813b0e76187949cff39fc3cb4c7398e61e5a8cbd197201130266228c08a45748ac3ca53af84164eba791c11f1e453e9e7d38794a5a34b443cb4e4d8b4639327e8cfd10f25331e2688cc69b3b36743cb516597c645929e3d3c71aa932763688c9c97f718945fd5379a72a4d12701c5f50c66380a8c9c7630f193bf67c88efc98bb4c147d94efd9dfa3eca7c7cd511f1145ae5018d591efa351c8b58f8f1f22273c4e18c5d0ec61e3262ecc5d0f2e1e3429d85af0f2a08343c389791aaa464c9e390b521ca4de44c489930a2a1d949808e011f4e267c83190510f22145c69d4c5d920e35448c94e93920e35448c94e898f16276470493bc9d631e2c4eb8eb1277941f6226875520f9382e0f88e9c9f1f27643c58d471c123e3a8b5cd4713a23e429b5cd73016d3e067c0936a9a030d646804ebd97ca3af260dcd650462306a6cac7891b2a13c47a58c6122d534d628a90230f0d38ae301860f1c4d438e03683a921f7057487d536ba6d6438a6aecc4d188e47226a2cbe717be4bac6a25385a31a070c07b8cd11ae64e126c2cd851b12389a753d14526323a9c73e518f9f76463a6e0d13d1cce1ce46e08394a4973fd49255073a01a347287accfd1fbe157c87a4e7b8f1a3fec9bb5075a3aa41d27eecfdd1dc63fe4977904ea0bb40342eb8e32a73b1b04713524d8f0e07bc1ac924ca32b46543cb4e53902a34226ebcacf1f76375a601c783006e08cc78850418f06403c820533d8f0a10242d890289daf322c6498e749f6b0ea489e83050729498e9318a9d1f694ebe168905aa2df0b840e6916e98d71e2427a91c91d32459c6358f26a5374a6c3c750b18f1e4a6c9755019a65e1e4a835c78520d64064669520f8f0a1b0467f51658f222f9c8b24f498f220584975916583d64592682c7871a0a464a885c0972216) (q (ReplayFast.packedGroup 6 0x2d947524fa396ca3a52938ca9324e13a2e5b68e8aa1e343c47d15087a10e3e8a6f1cde31f453e7e8788f9e9d23421c7cf4fa1a1e23e82919d0871f41354e6a99232a5c34b849195263a4c63a42992d26315a94bde97b8ad4a61b4c343c1525ba4b64c929f0d25b27c140c629d9030a7634ec46725151a4b64542867d0cf23213d067108f40a5174a2c892507f8eaa41fa868d0d10f29426e84d8796a74b0d9c9d251b18ea246c28d3d1a70f09496e980925aa06f0a6468e4c038f2a1e448bb8c03266943f69be8f189dff04a477f52618f1e1e0c355862308de4a549424f5da3163e72946d28d0f1d436e9358ea6a17b341c62390bc9d3732847fa8e9a9adf35bc86d8f5ca2071e0c35a91029e5f1e343b187969ce326744cf935f1ce148663c1846d243133fe2048cfea3234644797506d82361e248ea9012a2a345448368786a0bf1e2c3aa8f5125de0dbc827905f1fc649b27d9ccc70f45326664c9272a1a30d9c17a8e5e9bcb1e5c3a886cd0e72189c6f252df920e1e1473b92de9e93276447789051aa63d2288fcd5313c14a768a9929d223d41fe29d857b09da41fa94fd29f0f294556984878a9d5331a46bb53099a6a4c22958c78f1d324ac2992d3251d5225e48aa50318eaa13d42d690309e570f3499752b1a5623caa7a4c9e122253a061cc83b71b3936b63c1842f1b593e468ad8b40a23f3eec88f4e0f9c1e3e42901c18113ad419e8bf90669b6f1c6c6db50218f0a1b0481053a5a5de0dbc9d2509b879a0be49294f878f16333c8a584ef1a314d8e0ca9362997b270c4838d51139627843c288ef197a47ac9668ce324fe4c647c34d298f2234a484d8797227a480a65ecd51139623bc3c189e123d64b3465e8e80a1371d8c3c652038f2a08349014d29a27a34a2945c34f041a07c412f82409deb440477a4e478bbe441a9e8d3d10f1537162218dcc9a531e546948dc50f0e1e44723879705f23e9c5f0812118bd37163b1878c9a531e446948dc4a213489c0ac91089b8b1e5410688ef1f12270c7d5930120c2280c9828efd0f1237143c685b10f06118c3c8928b0f2e0be469a8b510f260e94566878f1686272c4c4878712f203ec9239165271e4f6c8068b6d22ee426c95f8121160205847a486ab1eae2b7c3188bfd264e4614757926725c605ac095928f133a43447d993d70f16461c54981991bc6498487e90369b8b1e543c8928b0f2e2b343c78b43138623bc98089cb1f123eac83089890f121e1c4bc8f0527b6280c6e28efd260a44ec6dc8dbb230e3dac6f18a9324c247449978796a3a32c045b691d323a24b4456f83211d5e4eea94fcff51ec9371694587970f2a1e4417c8787248e40343c1878f0d56188c993878d0f261e2469a8f05074a08348b2938f1b8a16b427a8755209e3d2c94f8f4319a632447a992490f2e0be41d281591bf606049718bfd257d492682f8f4f21a2199c71391ed1ec937163c3928b0f2e45943ca820d0f220be4923900d0f061e3c3558623264e3abc56688ef1f12270c7d5930120c2280c9828efd0f12272c4c4897927b644ec8c38de316a21e4c7828c3101f6241c1d28b430f1637140ac8dfb24a62a4c56f926124922c045b692bf206e2ff465290fca49305643c282f9074a0ba48f68287057a49246c1924b248a05f40c4818525c637b45fc8c06a7a34f443c3528b8ec61e329ddcb53206d36ee6dd8796a7bf23bc9ef87829d0726243c488ef0f0e25e49ed8e82a0eb23bc83a8782a51b4a346694e8392f23a0a9e8c9c311de4c044e589d713c226243c493d10f0547a64e188ef2602272c4f08f891f5641843c18c5323d24eec94553df8f0a2414861928aa1371e5c3c882f9069e085477883a522ca4afc8f6909a9d8b1e541e68ec4a25f314c89791e8a277241c3c28fb327c2247448d914522764be2721c4311ad14f469e88e8723d64eee8b493baa5bf4c647c04e8391de1e0c74192de9b8b1e2c70489d9138623bc3c193d7243a3a0e8288f871d06313c73e4df9968e37e29f0d3e112f24562777d11b1f6238a45a94e819cfa3e1a8adcdb922b53f567ea8d78a7c33fdc9e8c9d713c21e2c8f58da51f65455e01b91569a73355486b50f38f0a241c8509158a34f1b048d34f798d82188c7bc5155a2b247aa85bd0b722aa43ca9adc62326b5409e3199026a5fb098416b8242a7ab188c3d18e990e9e4782882c785011e44127b2c76520454476580911c9d0b346c7b750379f3e318c8b090369e2f403c78b4faf9f62446c6dc8b509aaf2d146ab503fa07e3eba6fcd03f16b1446e88d8fae9aaf446c5ac4f9195d22bea7d1cae71f45356e6ad8f909a8f351c7c84d499a923e42745cb951d153a965ca8ea49a372e5468d52e78ec61e5a988d311199d3d267a4879698bf317c3cb52738cea49ca7edcbe91fb5491e9238790a06740cc3c751aba3564b9a820cbe5208139fe31a8e7ea0730f1c81c4dd99bb21e5a729ce530f1945666a991589e4705747915005a3aa40126a9cd531aad36d687491aea197019c963c159074a4b1a61ecde31f413b0604f8ec09c5738ac3098ee0983f097c60f515d8d4e4e727b3cf67216a1e1a7b3c7630f2d348e3c186ab1a4546e669b84cb2371420e8418f66a0730d5c81c521393ae484a63bcc771ac945a648e84d3123548e64f08d5724724b8265ec9ef22fe27b2858c78f02ba) (ReplayFast.packedGroup 6 0x1e5c1de83051db237429d7c3cd275d455e3b1878ca49b1e547598d630f1a464c5458f6713121e24501820d249a1e1c9cb803721ee449c3c88b41201a07a414c829104c236fc7148aef22ae24147948ce70f2e40e47eb92270a7615047408d9d1a720ef41dd930515be2d4473890df153a48047cf897926ea46bc838923519ca3ea47d68e8b1db231547b78f7b061a346c774911c9faf1e1c01b91570f0a1e347b387891fae4ddc16d8d63041a43dc14d85b11ca6440478a8e4d05324934673879718aa1d843af8ed908f640e436090ed02ca2ffc7408e650776309288ed11d1f453f5e3c3820d21ee07a46b1924d272e0b6c01b912722ae339c3cb8ed90f1a3d9c3c487850b620a6462a830d1fae2c0480687910e963dec8b691d316a22624482847b12f24dd481c90af1e520a445778e291b7e099c5a092e906b23acc8c98a8b140614542898eed19ea0db454e8f99227e1a54816931d1896418c92f90d525e646bc97089d911e241c4982911f1efe2b7c900926325523a4461c91611d09339e3b1878ca2af08343c38037224e098c1308d6321ee0a6c148829903d20b6c8cf8fb50f2e4aec81c8fd323023a041e5915719e2339c0e781c125053ed63b1878ca49b49343cb8fb50f2549363b1878c9eb735e487b4d639ac61e5291cc9d92471358e76c878d1ece26244bc8d63120a4dd479487890f0e08343c78037224e3d6c9cb87911b7e38a487b81e9201a2d043b1879720723acc56791931516280c8e98b51249a3dec1868d6d244e14ec2a08e811a724c1454e90df24023ba458092d120e246bc9af92b89adb1e343c782db041a3d6c3b187970f0e358c3c28f670f122414794898912f24dd4926830d1ef6474c5a885b1006e449c9cb87911b7e38a487b81e916824ba41ac8eb3159e464c5458a031fae2c046b68513200a44b49288a9d1f324bb26b6c78f0f0e083401b912721ee07a43c68f670f12358c3c285b105b63d6c3b18797120a3ca44c490af12f24dd4926830d1fae2c043af91d316a21d84360847b272e1e447148b4120723acc56791931516280c7299377220223c4989930521be43b403181651ada3c547408bff153a48049728c25077636741478aef187a45847d68e8b1ede346c7d1921f22e62b7c63152d1a5ca4b648438e0f25a13ba63c6878508f63d9c3c4826305b61a8434f8f731dd24c44173824d232e4cf46809001090e4102976cadf184634e4982920125da4b948b08fad1d163dbc68d8fa3243e45cc6318ce5228e36d48384c238eaa36ca612c787041a00dc893826306b20b6c8009157198203846128c23184238dc77b8c131cd543b6880878d1ece1e243c285b10f0e083401b912704ce43dc0f4900d272e1e441ac82db1fea340478090ed25de337c9cc928126a637342ee8f3d0cc2374a7ebc359006e08343c68f73049a34047768fd723aa394a926c20d0f1e43dc0f492bf1cb22f7c62f52658a7641fc69d4d638f1e08343c390f7006e449c3c682db0ec63c2476c81e90f2e1e1c8cf8fd31d024aec7228ff504c6098481c8037041a358c8c0836d24ca0a3c14b924ca5070d6471b8c7726ad3d6e3c78f5b0f2e3ed43c94f5b8ec61e32687ce45257d493667381c12499369e96e8eb325b13b063c2840721aa3b048144db38f0a11ec6d94ec1898e3c3a6b8cd7100ee3b028bbc795042a45da740ce810f2d32966528794a61b3f7c245930c9ac31e440f9835900c60a746b08d789c330db41b28e191b4d4f3e9e78d0ea5031e249408f5b1a4e4a0a922c0451c8934ee3c4879309ea34ea889c55b219d4a2e31192a6a54311147a6537b91e24144831937a9d873b0c3c7521191e2267482890630d5610ec0948e8c9df3034401982651df1369e6d39211254246fc9454eb79af23ada9add35b0f1d37ae3c7906327721d146f55239a472444a989d2e11aa649ac8289312a76b241c965c979223d48e691c9051259536de3828db699ef1e143608cd719ee4ed49a250659f9241929bccdbf236a4de269dd04f1a75492e896927d26893b0e3538ec2a1471d2c35385d72145481e98092071e514ab683192ad1f39481e4789207120d4d867579360a47324146a892390f09329617c9176a4933e8c74a8f9120d13b2e67e8eca9ea7318c9684e438f061aac3ca8ccf19ea390a7a1d09118b14eee90f8fa29d974a3c76552d1a2c245cc7424f919f222d0a6a3d13b1a8d47467be8d469b7335546a3513ba6023552857d0af1aa94b3667d8e85a43e446c7424c5da7ba3fde7fb8c5d259933966318e0f1d5e339261cd2f71c1e2b8c61c5133865a33ca7c6c58b1f1944fe5fd92aea01323bc7c4930120124c147cb918712f2436a6c0c78f0e9649446c050ad93ae40ba67fccff0f093a467488f9f20e242b489f913323d5436e4c488ef27b64c043c491af20a2262447793db260227643c19113235e436c88f52ed9bc637d49d38aef15e2451c97691ae9b8b1e142598dc49d433a3c75052339d5e48ca746c78f1b0235fc7465125a7721a447ce53cb841a4f2a797d13d0f263cbc9a387869d0b3e8c7528e84a32335fc298927299cb2b3c96c4c6ba0d23a52843cadf210d4dc66a59159225e4dc46294da598a636948974ccb93864f843c34cc99992330c65f8ccb18d53de66258c511ef14ea616c81c5275142be7948f8f215d3a565b38e949d4b))) (q (q (ReplayFast.packedGroup 6 0x487c8b98c6325ca48049828e9320fa409c83f91e10af23fec69d86750ebe1c849ea4e938f1e1d2c3c68f670f1225e44c489071d2642bc9ba8d5326f64b826d9c7550f0a41fc6d94ebf9db23cd43c3897921ca1e3475f8d05272e1e3c757862b159a1e541ac820d1c160be456f878b1d66464c5458f6713121e249a38fa722ee4d3c3c98b5102422c041b2836d1a3a4a9c8ab8c291fa64a7c7cd8c0117fa4b1c806878d1ece4e5c3c7915716a225e48728eaf1e6a18ac566879506b200dc1068eb323262a2c4c48a0322b61d2c1898f5d211a2a748b78d3919ce23c49828df527b6358c91c91af19e226740958d40a58f2d0c54e8f991bea4584963930124224f0a963c78b140634e4982920125ca318c8b9921f1f5e3a2c7b78d1b1f462d7c8a0831119ba070c9634d059db22d043c88adf1d7e1e543c38359006e08347598f350f1a464c5458f6714064d1c7e6879316a238a431c876312f2439468292a71d5e1d2c87b8a9d159a3e646fa8f5d1a724c1490092e518c63ea47d68e8b1ede346c7d1921f22e62c046eb82d1050e0a146c190850476093c6804d059e6a1e1c4bc93470f261e443c687630c7238a45a88795041a3f345a080370f163acc8c98a8b1ece2624501878f159e09f414182db0502359c5809389278a4afc6808ff51a0a24147bd8ce7153a4dd49d292ec9ebb26243c4930127863d7447850f7851a43da865c78d1ece26245018f7f133a39dc874812b0252432a75fced915161e348c98a031ece26244838f291a724c1486f8f350f0a1e543c3919f06b208347598789268e3f343c98b5125e2359c580878f159a2b7c7578df51d7e1e445a18e0b269e45844bc937523ae1d8c3c651d7953a48049728c6322e6487c8eb8faf22a63a2c5718f6f25b2346c8388fa3235e2d7c5b0871325a53afe3ca87870f0a467c79a820d1f9a359c3c78eaf15161e348c98a031ece241c7948d39260a437c5668adf1bea4bc4580934716a21e4c31c90a106b227643c58eb31c521d8c75f8b411c164d3c70c8a9d1ac647ac9da88f10d56070c07d908f258a1e3c79a86390f0a42849da88f10d564b1c84780a720153afe3c68f670f0a1e543c3919f1e6a08347e68d670f1e4d1c3c98a03120e3ca469c930515163acc5668adf1d5e4bc45808b511c521d8c8c990df1bea45847d68e8b1ede346c7d1921f22e6318c9728a9d2401358e9d3907118c64b648b98ae31ac53a6e3c38795051a0a0c1408e9aa2ef1e5417c91ed22ed358e8a98d62a4d33eb49348ebe9e6b1e3479a91130f1a3d9c3c48fb51d624c6c3c24fcd8f2a0c3472c4eb19f6a1e2c3c68f670f12444c27a8795041a1e1c1ac80370b5a14ec7588ed9102a3f343c68f670f123ed43c587871db24d1c40a8795041a444c758919f09ea0d646df919d0a2a144c8e39003200a3bb47228c9519ae40349b29310a33b444c3c68f670f123ed43c587870b5a1e541068eb106b200dc29d8e53233a167c95e4fcd8f223f3417c93091fba401a95ec5a50f161e2427a85ad0a76188c3b08d19200e156c2ac904f257a433a758d1130f1a3d9c3c48fb50f0e1e3c9cb87911c521e5410690f703d22d0456793af1602467c759919315162624501931b0ec642ac4838d9f215e3ac498290df1db24d1c5a88a9d24024b4483893e32336343a8cec78d1ece1e247da878b0b5a14ec7298c57233a01a40318f00a2271e3488987630f2d444e3c987871db24d1a803d0070c4634646bf855922253f363c8879505f21e347b387890f161e1c01b834f0b5a14ec16d8fcd03e6358464a919d1ca6145489e8ef29ac733ec985903f1ac549368b091731f5a3afe90f8d639d16358a654d07125a13ed67da8794a4731e347b38989120a25e49ba87610ebe3ca43c48a03235e48e44ce899f11e214cc29c843b0d56433c6548ebf1f39358e7d18d1b1edf3b647b751578ec61e327dacfb5227a455c3cb82f9074a494a8abced922ae358c92693130f0e455c6b1878d0f2237948cf92cd20963912966d1571ac61e343c88de5275e2c043c390a1041a474c3a58b410c463acc9268acd23262a2c7b38a031cbe4e3c9c68ca1201a423447887892602339c5a887631c523abc56f92cd120e16c46fa91611f5a3a2c7b78d1b1f46487c8b98c6325ca499481c5313841a1e443c38785153a280c3c68f6713122a2c8c98eb31bca474c4828f2919ce25e49ba90af0d8211ec5a887631c522d043118eaf159a2b7c95393131bea44fc7bd830b061a4c147a9878d1ece1e243c285b106b200dc3c8874b041a0b4482e8f73047645b4133824d263a3bb420391d51d523aea7a9d20116024b947a9531394061e347b3878913122a2c8c98eb30f0e379410691d3120a3ca46738eaf159a2b7c6fa87850c464a9c4bc9375215e2d441ac80370ec638a43a58e5f271e4e34650900d211a23c4989930517f62c048b08fad1d163dbc68d8fa3243e45cc63192e5153a480291cc78d1ece26244bc890526ea3ca43c48a03247144fe3c492e11a723de47ce4bfb8f0a1e347b387891f9211ec6df82d10d4208ec5fd913f232e099c99e93ad18ca4c7281ccd39260a2a749004ce7953a3e62966d13b12f23abc6a992cd12f244ec6a9930525ca2a7490052cda60a318c86f91731bea4b328ebcd571f5e3a2c7b78d1b1f463a545af91d720d1455e3ca879322ae) (ReplayFast.packedGroup 6 0x1e14360878f0f1a464c3c8875f1ad614fc2a08e110a86489c23d8f670f1246543c987870ec24d1466a8513267a39849d98c711a4a4cd48c9878d1ad614fc3c885410a861e3c91391950f264d1466a8edb1ece1e247f7830b061a39148078cf6a66b4cd47bd93a31c561a8a99ac78d1ad6150c3c792271bb935ae3c68f671db6464c6b593350f121e147b4878d0b6211ec3c3835105f21a9c311820d227a474c72f8ff920461e4c9778d1d1ca649ec3af8761201a167c9ad84eb20394cd699a91931ad61e442eb878d0ebe3d9c3c48edb0f0a16c423d87871f92188c89e820d23a61e4c3b093791b7e380c68990651ff610247298d770b3e49cc8fc9197206e397a99ac7630f1935ae3c3878f1ad60be47b48ed92047408c09093349f77383c7dd4d6b8f1a464c3c8875f1ece3b6c3c487850b6211ec3608d6b1ef60c143c987611c0638e431b927d2036112476793530ace46626b5c78d0f0e1d8c3c78ed902b237745ef8be304464afa71cc78d0f2236fc3af878508f616c47fd8ccf1ca610242b085651c7246628cbc30d06161e14360878d1ece1e243c386a1043e403c8cb8cd7089239147fa8f8b1cc5465e166878d1ece1e242d88ffb199e465c7298cd5007244046b54fef8f1a1e3c13e83a918a93b6e3c68f670f123b6c28a8fef0f220be47b287869db71e347b391931db61e1c79a8fef0f2237ec3c4876106a20be43c786230d4e3b643af8be119da38f42fb85f5242a47f47298d1d0b3e40742788e1119ae10cc8fd8d6918524cc2676c78d1ece464c3c38f351fde1e446fd8ed917c20be43af88150ec61e3c6768a9d16021e243b083511686188c75786a7159a280c9038e2722ba3dd435d89071bd63e3c56f8db90a763e5c6888df522c23edc478843b1c0e1e1c7f787911db208348684e0796a2381c501878d1ece262469c9305120e3abc8c9867b22823eb47458f6f1a363e8c90f917318c636648d7897926e9381e8fc8e07201a47f47fe83f7180a4edc68e80d7242a379c0458ec8a28345048dc83f9276d3ede7f78b4319da2c0479a878f1d5e464c3c387910f1a3d9c3b18ed90d4e188c7138adf159a481c8ae89071f1e280c6dc853b1f2e262469c93051a2237d48b089d90f121d843af86bb1bd62a748508fb7235e366463191731d2936e68c98f351fde1e443c68f671db637ec3b18ed90f1e1a9c67686231c4e2b7c3c487610ebe1aec6f5915d120e26249038db91aaa2a745808b431d5e2b348508a031ca6168c2cf897911e249dc6a990e1260a3e4c8f18d991a2236cc631916122e6446c7458f6f1a363e8c90f8dbb16a140763c786230f124e3c72f8f4b203a34726f5d0511bd533b63c691930f0e3cd47f7879105f21e3c31186a7079a023c10f82e919da30d472f8d0319de4cc41b282c718aa0e5c91b8cf1038235a47ef843b006e3c4a6fdc78d1fde1e443c983bd1db21d8c6fd501da01a49cc8fc4fef8f1a3d9c3c48f3523263fbc3c3901d0a2a144c28893450f260c141b393caa03b3cd48c98edb0f1e188c353901d0aaa158c7294c3585763afa81bd0371a3a0a349294ddd9bba070c03683a9186933be0e98cee9e6b1e343c38ed90ec6467c95d8e451e6a1e1c76c919f2576391408f83591c353cd66b383a924a546968d28d1ca3873a4c62b4d139b7e4d12749d2dd1d253b6e56f8edaa2c74d847ddcfbb1f513b6e76d87910f0e0d4417c91630f1e188c8c986a70f1a3d9c3c485b1120e3ca42d68d131312280c76c87630ebe3d948e1897926ea3cd48d7899d20a2418c09492ad08723a3279acb011db62d0c8b1878f1d5e2b34501878d1ece1e242d685b1120e3ca469c93051f1e3e5c8c98d111bea45843c88f35228635c45a851438f1e2a745808eaf159a36648a1878f0c4616cc2d5921f1f5e3a2c7b78d1b1f462d7c5b093410e223e146c2860523f135c610690d0a3873b6417c8f07043e0ba4047910519da3afc72f91c320b631541b282c71ae20e5c91b929f19e207049c9926919a13a564bc8fa71d2a36ec5a84e95a43e3ebc7458f6f1a363e8c74a8b5f16c241a41979153219648c66d38ae2a4d3067c9ab4fa99f5249a276dd1630f1e188c8c986a71e6a1e347b387890b6616ac40d8dbf1c061d7c71f8e731fde175c3a5901d22224d1470893c124423f7c3c3902b0cfa49cc6bf87050e3600dc67084eb09ca3c6476d92311db208349a78be11a3a08cc0f881eb1e1a3342749ceb32469458e3c68ed90ec64aec3c3919f1c8a070c0ac806d075230d47c14f8d8e9a3e3274dced906b2083474d8ee3206e31526d9ceb31f3d315e6319173243e3e8c68d8f6f1d4a3eb48b08eb321e130d68d080f3186a3c8a99acbe126693c1e1e5836d1e0d3cd63c98367060a1e1c1ac820d24293afe1e691ed210149ee3c28789080e49ec814500b8f2a4afc614900aa327464c3c687630f2d464e76c878723264e5c3c7879505f21e347b387891d7e3cd431c80370b5a14ec10693471f9a34d49a787931ca6315c80992ef1a3a13d43b08db30b3e16947a5900d1852448493992bf21162ff44068e9f1f863cc28c9ced916821e4456f8f350f0e18e43c68f670f123afc2d6853b0f2a083475991931516280c9a38fcd0f262d443aa87630ec238a454e8f991b6642848cf8d671b061e3c5668b0122c63abc6fa91611f5a3a2c7b78d1b1f46)) (q (ReplayFast.packedGroup 6 0x26246a3913b268e2d44980820d1f9a0d6475987831fc641142cd938d244a40144bc9379061647c49ed8a8b22ea13d428b8d591602435c4cf8ce7260a46bc65450458f2a493476c87870ec642d43c48f2f26364c645a08a031c522b3c40a87830b464354477898922764d1c5a89301041a3f341ac8eb31f120564822937721ae3e5c2a09305236a2a2c86f907902b21e54797820d1f9a3dec7f28cd5234141e683c92e1061641448ba8a9d160248049689071235e25e49ed52e19e5e334c3c3924d216a1e2498d87951fc63b643b19319268e35d48c292e10f2a17248fe8cd51f054b862ab85531e8939ee4838e7b20c645a44bc92e123aa4e342898fa706162d048ba8b01272a1abc6a952e191de1e1c92690b5131244ec3c4906326021e0c8b48e8725c2351c50193051f2643848c38f2f1c5220543b185a31db21e54809878b13b24c647bf8b411d421abc8d18d529cf73cbc3c185a321aa1e1c92690b50f123b649a3879506b208347f18e7b23aa144c91290051f4e49448f88cd31aea33e427a8ce3230a488c35793cd1a2618546d652238f0e49343c5879506b20834911815922bd39ee7978fe3120e280c3b0875f0ec643544778787249a42d489d8ed926021e243ca820d1f9a0d647c4878320261e2c4ec90d71f2e4c1473d897921b6461c96e8f7b1de204846b383a918a94b763c3924d216a1e2482884e50f2a3b6498c8b411e5e38a49a38b51131208347e68eb311de1e0c9d292511cbe1c841858a9d22ea478c58092d120e24b745458f7f23321d0c70b4e7b8f2a493476c8787216a1e243c190130f1608347e683591cf63dec77881211ace0ea462a4e7b9e5e334c2ee8795249a3b643c38763216a1e243c190130f164c645018dbf102a168c86a9347041a3f346ba8e7b0d5e4f3430a86070c16366c6d693bf1a42335432a8e0d0cb6359c8db8e271e3607a48ba4e7b91de1e1c92690b526023e247cb913b21ae4c14483897921b6461c3ca8ed90ec61e2c98c8b411e5e38a49a38b511d662a2c987933316024b4454e9070a72b23bc85a898922764c0474392e11a8e4c147c990e1230e3cbc714934716a23acc545933325a22a748384d5387f236b46894ea1a68e2d447598a8b261e2c04750530f8f2a08347e6827d059245d4185930f1cbd43563c68787249a42d43c48f2f0f0a4c6c360878308ca3b649a38795041a168c3b1875f0ec216c479290d526a64c646a987830f0a11947978787249a42d43c486c10ebe1d842d8935321aa3b649a3879506b208348ea859b244a401477693951cf64e949bf85df19a635d428e85c90e9a398c8148ee10cc232dc8484d539aa610ec6a78623262a3a6c7e4874b1ef646d48938267263a49448b687210c7a3e348484d538f0e493485a87891e5e1e1498d8783159e430c48288ef131244ec4bc8d530f2a3b643b19319168208347928e2908ca16c486a85a3268e2d4498083591f12280c82293771f2e4c147a489d90a82461c8da8a8b24464e9c90b8c3d246e414454e8f7f1b4e4aa47dd52378f0e1e0c2d1878508ca411492690b50f1225e48618a031e922414477913b1aa64c143ca820d1db23cbc98d87631e4a4ddc2a091b515164ccc9808f891f2e461c56792371dbe4c645a08dbf1c5216c486a87610ebe4d1c5a88eb319a635d43a6933d277e2a743508c109dbf1e1c92690b50f123cbc3c2931b0f061e5476c8763041a3c9423286c10ebe1d842d8935326ee48dc2a98787249a42d43ca8ed90f123cbc98d93190aae3b7a65bccb71e7930468388c10a36b3cbc3c191b51a254cf63c287890b623cbc3c1933d0812424465c8d76a46f1e1c92690b50f061e143c493770a823cbc98d81590f2a3b643b1820d1e4a3f347bd8fe519aa468298cc2f9204532a654e9333195145163ca879105f21e3c47787830f0a241c7bf891b228a4c6495280dd01be334433b923727a634fa8bac27d22e9304658092d0a0f31e541068f2f1dc641e49d28d749e4b1e543c882f9069e32940f983a31e4a30446014d759aea3cba926c78d0ec61e5a99ac787038600dc7ff4f678f2a1e347b38789266a1e1c8c9924d21561e4417c8e530a2a3d92729d3350f161e347b38789249a16b429d84f51a32157472950ab8f161e242d6853b09ea34642bc92a321561d543b08c890ebe36fc7018d13208e38447fd9111205640c42ee8d210cae19749e78d151be54f3e9e78d3aa49b1e4c3c38ed9268d3a8693892e51d1e3a84843d0871c1e493299ac7951db24cd46b58fc10f1a464c29f8edb0f0a11ec832820d1bb23afc3c34dd98f1a3d9c8c987891db61e146b585430a7e15047088fc108f6419499a8dd921460be4311820d1a6a16c484d93231d86489c8ff91930f1a11ec29f90650d821a9c66d85cb1b264c5c6cf87871fbe2f8478b929e9d8747f481584091d861e1c9c78e6ea1471e4c79587869f834cd417c878d1ad6150c3c78ed920461e1a99ac78d1ece464c76d8d6b266a1e443a585d70d4e1d7c29f85410f0a11ec3c485b10c46419489e820d0ec2166c7e0853f0a821e1423d86a70b361d84360913d0f22428c83286230e96175c3af8543244e1e242d88ddf0f264d149a9933d081235dc64d927322fa153c8d98feb1c3e3dec8d28ee29f8338fc9e08fc10f0e3cac3c9934523664cf4204871b1c4a35ea99aced91db6) (ReplayFast.packedGroup 6 0x2b8c6d389791f0134ae81d8159240a1e5410a8fcd06b21e3c31187830d563cbc3b08e7b02b211bc69491850e9a3744734830b250a3b1c6709251274a1c8468092c900ee39246b28f6d1fbe34ac33a8fe9260e49728f3d0630f061e3473d8d290f0e1aac7578a0311de3e244e18fab20c24c1477e8d11153a3acc7978e290b6212d4360840712f212c49ed844d18ba49549eb91e31b32479c6d38fa12552458a81dc78f0c461e0c3558e7b1a52494e6268c4f251948167978e7b1a523f8c3ca82151aea441c6709251274a36ac9c791c1061635949648d009a0739ec7cb8795042a4e843c48d291e5e0b241d48d030132025c7228f83240a494c8c281e920761e2c27a8f3b271e1e1a9d0ca0311de3e2473d89c31f563e5c9809061260a3bf46888a9d13121e243c687830f0a24149d090752186332c3c3902104fa1e3c5668adf1d5e366461e8c63264d40867cb87890f1a40847cb8d4f1b86348c9ef532784fa1e3c7578adf159a0a1c14282891d662d443ca82151e5e39ec6948e290f063f3475f92bf1a02360c5a08f7b25de4e9466a8fa91afe2b8c96c90711516175c35a93271e623f8c21891f109e24d12810cf2f0f161d549518785202a1e0c23193a11cf634a4360902119fe3f8c7f28e4722954f7e73d8e09140623bc7c489c31f564c0483093050f061e148618789120a262483a8ccb153a2b346cc8efd1a223abc61e878d08c62d4479790211a7a48749ef89d91ef23e744bc8f809a7b2d045668eaf153a3cbc73d8d291c52369c9b08fa915be2b8a6a7c7870f1a3e5c6a787889b871e1c3c68f970f121e3c6a7c7830f0a118c9d08e7b1a523cbc36090211fc6353c9d08f2f1cf634a43c1878508c640847f186c107524c0c3ca821502b2370c92990e707763dec1858dd31aea36ac67093a51d5a340412e8d3d05723af46d74d4f8f164a8c3aa84f519fe4b5c7f28e46a69b1e5417c934ca49f1e548f6924e9a471e5484dc3a521353e5e85a8786a49b2a2c6b15087a5ca4b648434e7b8f1a1e0c2d18e7b086a337c3ca878706b2493410688151f2e19ec35586231a46353c7398e7b188e313c8698f2f189a1e1c92690b50f1240c43c58ed9102a408450187831cfa276447785a31f2e1aac8088907259647ac8048761262a132c3af8d37086a353c98089891a724c143b1934716a21e541068ecd26323c946c78b4122062c0454591272666097c96989791efe2a7456f91c29ce739cc9168f310f22399c806861105f208e460d925c9f2f23bc3c3924d216a4c0473d8c47189e3cbc6268789206234e43c58ed9102a280c9828f891f2e1d8c9a38b510f2a1e0c2d18ecd086a3acc3c78acf26323c945a08e291b7e363c58092751516339c56f8df522c23eb47458f6f1a363e8c90f917318c64b9454e9200a4eb1e0c2d184351e5e1abc93a924aa0431e0c3c285b12041363e79786970d361a7c6c78c7d18e2364273dc7831cf61e3c21d878d0b4649843c188150d564a52930cf2f1be239ec3c3924d216a280c477930113121e343c18ed90f2a08349308791210241b469c930513b21e2c9a7836d06ca1e2417c938f1a6a2d0c2d1934716a21e3c21d8eaf159a3acc3b188150d56188c98a937720e641448bb8b0115be436c3c485b1094239ba86dc907201237d48b08fad1d163dbc68d8fa3243e45cc63192e512f2347486d81f1228a49c29bbce7b0f0e493485a878d0f061e3c31186ab08763b643ca820d24c21e443c482f91a6a4d3c3c293770aae35a28bbc7951db245dc1d2909aa0e71e3c31187830d5610ec3ca8d7f20e63cc2930ce7b1ce54e863c1878508c64e82739c78f0e961e0c7398787249a42d43c685a30f123b649a3843b0f2a0d641068f2f102a1aac3119315245a1d7c3b09261211e4a548468e2d196619e4275925d26fa099c6a6858925621c846c086d519d139ee3c688150f063c9473d843b0b461aac94a8787249a42d43c48ed9268e1e541ac820d1e5e322440a87831e4a39ec21d85a30d564a543c38d4f0ec63b649268795041a3cbc98c9103224e44ec1338c33263944ee50188ef0f0e493485a898922764c0486b930521aa20547928e7b2636241c80489d90f2a3b643b1931916821e0c21d85a30d564a546a78eaf1e5e38a49a38b510f1208347598a8b261e449c580825f04ce4c746289051254a3a1c8d7933312f23dfc747923515be315a644c78b19121d5480992251ae9440e3c1843b0b461aac94a874b1e5e440c8269328a63720543c18f251cf610ec2d186ab252a1d2c31187871a9e3cbc92690b50f1236fc3b190d51db21e5410686c126363f2498c91b5261e449c90c8267255e3f9498e85cf22d93c9640a87630f06168c3c3924d216a1e2476c8795041a1e4479282f922a939ee56787630f06168c86a8787249a42d43c48795041a3b647e68f2f140639ec5018f2f0f0e493485a87891c522b3c40a87630f06168c86a88ef1312351c89d8ed9268e2d449808795041a3f3475986c1263616c498c8b41208a418c2039093096a2a2c2588d59089a339c86b930518924e344bc830b27b645d48d78b0126664b4454e9070989323bc4c4913b2602435c9828789080e418c6258c491db23cbc6bb897918ce4f6c72d91af0d2e2a749998c10a08b1e549268ed90f0e1d8c85a87891e5e4c6c98c8b41140638a456790d511de)))) (q (q (q (ReplayFast.packedGroup 6 0x4ce27e3cfc727924baa819c763216a1e5a7cbcbeb17e22fcc6064d9d8f2e01841438093270605bc0bf8d9ca3cb1e348f283cd1f2d4a6e3c78d67253530be61790329c3b1b04203844d09614f265f48be319b62f9c76c93c90f2e39143c6875f0ec2397c9778e1d1db24f243c68a0317c62f9c3cb8e451cbe3d9c4e19165225205646ee878f1d5e188c56f8acd1efa474454e8d0d13b23a249828f931a2237d47fc87971ece05645f18be71c8a37743c78eaf0c462fa456f8acd1c12459472f83670f2638a45a88eb32452270c33d92a70f0a241c9788ca11e522c04614902f270247ac91e924c9ff33fe48c28f55185232827fcced927921e3450187971ece270c3af8761102a44a45f18be71c8a397c977922922ca0d647fc836702b237743c786231d5e2a7468689d91efa3a249828be915be2b348e88f931a2237d46308e090f263acc3c491df09d613c49968ed927921e345018be317ce1e5c7228e5f1ece45941b3836d225205646ee878f0c464aac3c983652566312c33b85d523121a4c71d93c11fbe399c9c08cb118524bf2996ccd324f64bc45808ca1185207ac9c08b4122c24cb48b98c631b324b948f59201205e2a2c98092071fd2328c4784e1d9e5e34a41ac92291ff21e241b38e1d245234a472f879717d22f8c0ac91a10f1e188c650878317c62fa473d879702b246843c786ab1d5e188c56f8acd1406270c4778f891f564c0483093051dfa26243c48f97160234a48068c2903d64e045a093c1231619d48928a9d1a2237d48b0932d22e6318c6cc8c5d12f24f6a70ec78b254616b427a875520be3cec91385dd234240ec70e51df8f264bbc79d85dd1c3931865f48be317ce1e5c722815915be3774566878f1c12397c914878922ca16c43c2890725e23ca4580902f23d63664631917319f64cb46148ca09c3b1e3c311878925de2f8c5f38e451c3a3d2c63091de9a1b3b649e4878d14061d7c3b08be317ce1e5c7228e5f25de3d9c914916506b23fe41b3912902b237743c786230f261e240e185ad09ea1d54686904f1e963cec6028dab0bba477c3aa878f0c46337c33d8d5d1eea1a4c12d8e3b218e35928efcfe319a634748ef8c910a5a40346149273270233ac9104d238f261e2427a92a71f8a347a894cbe317ce1e5c7228e5f25de3d9c4e1922922ca0d647fc83670f2638a45a88f7d0f122fa466d878b13ae4a8c2d684f50eaa417c8278a9d1e76489c8a585dd23423f14894878f159a1e1448393bd0c463abc9788f29260a2c0477e902f1a2247ac6cc8c3d1a4645cc67d8fad1d163dbc68d8fa3243e2d040f58ca09a473abc56f8c62a7931d8c3c652fd86b200dc97e4c458f1631149e44d918cea1af46c85231a7ae48c296bc7850f16113473092d69cdf39bc9c78786a0cf0674833878a9dcb1e2c1de8ee4a077311c81d51f78f1638244ec89c31f1e3eac74491f6a49f2a2c759916b1f3130de7d59061277a30dc9e151f79aa247da9d0c51521fd3bde3c38359006e3bda75bd00d0ba638ca7e5c787038600dc1ac8fcb182e3adc7b050ada15a47aa6a2c3a51a893dc63c3823b1aca03dc60b8f7102e534a673d8d289e0b3c1461892469f2f3e5c99787869f2f3e5c3b1878c9f2f3e5c9d087870f2a08547e6924e9f2f3e5c3c4878d1a461e2c2d68f2f1a062b343c787830f2a085423793a111de4c044c48b51240a1e1c1ac8fdd05f22d048f389071cf63acc50188ef1f12270c7d5930120c24c1477e8d11153a4f448f18eaf1b323e846948f2f1c524d546d393611f522b7c57152058f1e1e0c35587890f1616b479784f50eaa4a8c73d8795042a34a481d8fe30f0e0d649028f7b0d9e400c9c78e5f20be3cec7a5926d2646324464a8ddb201a197c9e052059e5e39ec6948fe305d21e5410a92051e72460c0b09245271d348e681878f1d5e2b343c18e7b1f2e1e3423793a1140623bc7c489c31f564c0483093051dfa344454e8eb313121e245a88d2316824c0c8b4878720c6479c4838e8727c2478c6cc8fa124aa1e5410a87890f0639ec69487871f9a0d640ac878f08de3cbc3aa929109ea16b47ee830b1d8e472c3ca87890f0639ec694878706b21e3c31186ab1e5e1d849778721200a34048b380771c923db462c86790cea4c1a92ac8ef1d0e2d0473d8eaf153a280c7978d291c52270c9eb8da726c23ea456f8ae2a607348c5a08e7b1f2e4e84174879519de0564681878f1d5e2b3450188ef1f12270c7d5930120c24c1477e8d11153a26243c48b51042a1e347978d291c521e0c31193031a061e3c31187830d5639ec0ac8f970f2a08543c68d291e5e1e1c1ac92551ef61b3c368900327024e3c72f9285275a390a92ac7951f2e1e2473d8d030f0e0d643c786230f061aac0ac93a1042a34a479792550eaa3de49468ce10e1649449d29107271e3bb46d5830b1fea47049648d64a4ab1e5410a8b511f2e1e2447793011cf6340c69187871f9a1e343c786230f061aac79787611c123abc566846f2742280c7c489c31f5641849828efd1a222a747598d2913b249548178fe723d6478c6cc8fa11a7a34ac8c2874d1ba239a418592851d8e49449d287211a0239243af8f429a5739ec69489890f12270c4778d7520a24f5c4bc93daa607241c3c39303207634ac7bd93812556397c8c58adf06ca3e746fa92c31d0e332c6cc8c631f52) (ReplayFast.packedGroup 6 0x4bc44828f29131242bc8f28f67138641849828efd0f0a4ebc226878b1c12276481791eb230e2b7c5a083cd159a1d8c6fa932f16a22a746cc8c631f522b8c6d393d712f24dd2986c1c30f0a16c423d8e67075248f47f4878f0c764c3499787930ec2380c7fd93b318da3f946fe871d26a63d12719d2f10f0a4ebc226878b101e47947b381c3079a40cc3c485b108f61a7c10f8e331d560d64168803725663b048068f090476397413082630f1e3314733839b211644dc6bf8ce119a2038c0708ebb0f423014173909726d1331671881c3198a30327b4d1e51ece070c1e690330f124bc43c285b108f64ebc99787931d8a3dec185830d201e3da48ea84491ff6110c80a8e0302b238cc755835905a200dc760900d182e342c7848fe31e8a399c6064f69a5e21e149d784491d8a0f3499790330f124bc43c285b108f61a843b0875f0d361a5c6848f6906164794186900f1ef61e4c7b3869f275e087c221901526a63adc40c8dbd23ca05641e6869f275e439c330936f1c7536f688385df0cbe36f40ac830d1ef6070c1e687850b620ddc1c08d9d1d46460471d8cd521ea41226ded1e502b20f3434f8dbd26de38ea75bd1e502b24bc43c293af08861e4c1e690330f1216c423d869f24f649448f88cd309e23adc90493bf230a439c3308cd50f1e37fc6c18e68a6df3f7c246936e9d8b0f34819878925e21e14997879323ca16c423d869f275e087c72f938f1d8a3da434b869b0892110c80a927b02b2407c3c7905d23124eb47f293a4a31346246bf9185253237fa787c2f927924a7a978d1e5043e1d8c3cb83cd1f9a0f348cf92f0a26f47947198037226e3c3a751c1c30f2e0f343c283a9203e3a8c6ce830b1d7646047fa900f1f154bee6af92faa75f4ebc3b18796a26f44dc05b53af843e40cc8f283cd275e497c8ea8121023e47b43b1869f0d361d7c3b093c91f8e3fd4807806123ea31cc825910b0cda36ac79587890b5a1e4c17484f5213e3d647a78c990f1d47d692f821f27923fd466b869b0d3e47d43c891d5275e0f3481987890f0a39849978793204e308c667914b193931ce8c28c7322f147d692f91e51ece087c6a293c91fe9497e1e6821f24be47941e6821f23ea023c16882e90582467c142828725ea4afa92fd0810f2147d69d790330f121e143608e6123ea452c8138f2b0f2547d68f2821f275e1e14360847b23ea301484b90330f12398492f8cc10ec616b47b383cd21024cbc3c990271b621d5483e8ea31fda1e3c7f18623239237a46468c43199e335c80d8e45247e476a9d7d03323ca1e2c0ac83cd043e1e249d791851cfe441423d85b10d82445474b8e61180a425c64791ed20323dec18282f91c8a1e4c3c88cd70ea2439c6f488291cca1e3c8f98e6720ba1c2c7a286a109c23d1a647d0330f12445488285b108f647943c58159275e461473f83cd043e323c8f2821f220a1b0481987890b6211ec88a8e97180a425c7b3878b1c12280c4e189d9120a3ca481791eb13123df474491d1260a3e4c6888a9d212a05649d791851cfe2b7c0e183cd04fa360c97a878f159a03cc86c8eaf1bea366485990ef0f262d446318da3254e37c45a092f912f24dd49188fa8991f40647bd830505f21e4c3c8875121ce37a4732878f23e6399c82e8c8f274a350a80cd1851ba21d4480c50978242025484b5115a3ca023c882878b02b24ebc8c28e7f079a087c819911505d2467c6779131256e1e3c63d82b323da360c61a932f245648fc72f8cd901e63c8c3c8879325de4e6c67c905d1c06399c9b69321221e3cdc6678c6d1b8d44169d7878b043e47943c2919f22624adc8f68d8323ca1e147b3919f18f60ba41e68cef220a44540ac91851cfe070c10f80f31e4648ec859939b19a2399c7828fe91fbe48ac0b9936d02ee433295bd1e5079a087c95b905aa19b05ec8665131a3ca1e2c8cf8c7b011e05640e183cd1c663aac1ac82d1006e4bc4898823b239a48ec6b25131a3ca070c04782d1006e473480691850f160f34898878f02b239fc8f68dd11b82412c3a88ff50f26309c7728d731c9642dc7ed90b8a75f4ebc8f28dcd0f0a0a1c14283cd043e47ec18692be9b9b4ebc13e878f23ca0a1c14291ed056e18e43c5815920661e2423d85b10d8219a43368dab0cfa37343b193af0c7209f48198287050a47b415b82b323ca0f3410f86c10f1216c423d8d97212a101c63491fb1e460c3467c938f1d69365e3c786c10cda19d433e86790cd236ac6cb87890b622b347b391dd0f16070c6bf8e6313863df474491d114064c147c9878b02b230142508d33120a2a74688825306da0d9c8d5920d18f9398e73191fb22924364791830d0f2633e49c787611cde3ad46428fcb1a6a35f49be86a7247e1e443a391d91ad137366e684b123f64524602830d2476359469953afa06647947b389c31efa3a248e88a03260a3e4c3c58159079a1e249d78785120a11ec2d886c1153a344484a8ed30ec636347518acd0f1e426c311866d1b2e31f63c9878918fa37c47ce8adf0f16382450189d91e5240bc8f589891efa3a249828d991d5e318c6f18b5116823ea45718da727ae25e49ba4ea382b2070c1e682cd203e0ea47518d9d1c894ade16891e4a75f4ebc8f251dd86ae4772788c0b709763c42728c1c30236394495b4ea3812a00ac0e1806d1d463fc28bcc75522f2)) (q (ReplayFast.packedGroup 6 0x45cc6318a9d26e54ee68f287611ece270c4838f8f1f564cd45018efd20c24c146888acd1682188c7578d291602389c35d8a9d15be37d48b093bb22e6318c9b98e3f0e3a4ee44bc8e76a0a72b7c73b53499ece056431187852172393c106835924863be43fd81c3006e4acc7838d2925c64a1c1bc80f3209647ec9a4900d03ca4f04668867d20a54d269a48fd1197e33427e8c785041a3a747e88f2d039e443285cc20d06b2490c0e1803725663c1c6948fdf00ce42e47f4900d21763a747e88cf11aca31dc9ac52439ece0564694839b033633149718fdf21723fa49214ef99e0e0d6410686231ece05646948ef90736066c9718fdf21723fa49624ef99df2053c0a5826517de2fb45f592b30c4634a48918e37237e0b9491e867d1e393c868cf8f67038600dc7838359041a0564722806120960dec6628f2126a205bc11d8e9d033606548df8c3106ca3bfc915539f8f2a3d9c17c8d45253d4f167b390e327893c6618293baa6a731343c984eb0f0a1b044828d2926a64be478c89790a5a14ac9cf8e76a45f48bc7c34cbfa0a619f491e4d4b8f0a428448389791a953bbe5a98d571c523bbc65f4ce59d663392992d32525394c2e9858fb124923a2a8e9c795041a44f48e9529f8f2a394494f53438b421e4c9a191f11dba1c848a650a5953a3662962d00d258939de54e91e51ece270c8728fab1aa241845a08b01260a332c6fa9161277645cc6318d9918ba4dd485a8988a4df270c817926f18ba27b44f78e7720c642925f0c7871ece2f846a290a89ca308749e4537395164dca841c20d1db2467c8414fcf8f0e3f3c728533592f23542694cf670f2234a43c38d450f2a0be499a5081a1024f247fa51519d26315a901d20313b13dc6813914aa3cb47943ca4da7a59e4d746d34d1ba69645ca9d0c97921c9408e87293c314061e3489a902318b947968f28786a5ff2a746b14c0993ae1e2c4c4878918124ef497f93c2a2f745ec9d0529b83861e1a943c1690fbe05ca9a5ceaf269536469d38c3c9f3f2b7c7cf51e1a46a48ca9c8c62325164e443aa844d19a647846c8928697d30ea48c6532b9d5e30f27c3cf870f1547de06880e51981302e5668c0a9b4b270c6d291f698d701b416d80b69f233f0c3558e9ea7772d443c98791168238a49dd5153a0e24b6457191531eee4c2c6b18fb11f2231ac745529d95c64a72878d23519c93e7e7cf90f11d5e4caa6f1cacf15be378a89ac78b13b244d2666d02f24dd484e4e1927f1c62484a7c3c5ad1f0d30be3c790e31ace30bc6665023a7b64a44478526f940647aa71bc03706b238dc9378cd0a2331e1c0e180f322314e2616d806d038600dc87180f727124daa841ce45248d426601b81c30f1e2f8c03682db21c64262923d3c9257d4cd63c39335248d30be0b09043011601941d48c2f2709421e5679086a7773eb49dd8e8a997f3e8c7454cc3998632fc8414ec58f2a0be4762902297c72f8c5f4929a9d4b3a9468d4e8b9d16346a8c9d1931ee1496e92d91509c3b16e470e4e519ca21e1a6bacd751a51303e607878ea02f405c3ca4c47988e494a622cc3f188945468a88e869cf739ec8f44f6b9cf63daa82ccf7b20b147761e391dc9e0f074c7834cbd9cf632f27ecc2831d8a3f62665cefd1a213a1e4c487891d0e332a68dcd1b1edd41669778ee2a327464c73d4f899cf6270c4778f891f553c7e7978e291a51346e7628d1aa69b3b149a64c579d8a315a6b1cec51ac5421e76290869d173b147454ea59d8a3a9262fcec518bd465676291949f4b3b147d253ab9d8a4eaa6e7cec51b9d468676291a09f073b147c14f579d8a3d5a76acec51da9302e96c92cf95be3abc9674c199832302a9b5d12126d530be6178f1e9d8b1d8c3c652fb85b6070c97d4cc582b2099412f8cc49ecf3d9c73d52f1a4ce1e0a73cc78f0cee39e28f2c78d23ca1d8c3cb51e5a3ca3d9c10f92f10f22351478752f1a3ca3d9c0e183cd043e4bc41d282f91d8a489c82c8ebf01f647940e19227227241dc2a592891e161e2a75fcebf1da94bc61e692f10f0a4ebc10f90331ed231bc7198cd91e460c3467c90fb0a961ccc3c590d90f264e3c9908f3b0bbe333a87dd0fb1cce47947b38e3321c61e3c82e830d01e6047c7b4922703864bc43c2869f275e087c226923b23ca43ec719830d1e462f949d78f6918de0f3497887850d3e087c8198789089a110c407878b02fa374415982bd261a402a91dc78b02e648ec9059279217143ee719830d23ca3d9c8718f2301e63da491381c325e21e149d790fb2272388460a92891ebe372c7f952899fbe1e3c34f821f23ca49e49444e33a75e3da46379227079a40cc3c492f10f0a16c423d821f23ca38cc0498095057a403c7228cdb2646361c7fd844d0886203c3c5918125e21e149d78f6923ca38cc0498095057a403c226878b088631bc819878919b63fec1e68e451b0e489c2d8847b0d3e087c1d4878f0ec6362c3c9938f24f6381427593ad1a3d46068c0907b0e6a32ac9c7906a9c674ebc7b48c6f244e40cc97891e5079a1e1434f87890886203c7198d9f05a24c326cfcf69244e4ebc8f283cd1b3e087c5fa90a71b064e0c3b1918097eb3da491392f10f0a4ebc226878b101e110c8f28f6720661e242d8847b043e33145fa8bf3206a341c97c90af04fa1d8c75150a78242429a857ca032066) (ReplayFast.packedGroup 6 0x3b147498adf1682315a9b3c64508624d9a71fd1e50d4e188c6948e3f2352205487f87831e5e40ec3af87611c064df475c91d30f0d3ae65a890ff1e5e3ae44ce8f6713861e1c31190b513123df4477930120c247445668a9d0d821e14483904b12f24dd49ee8da51f263444852932b253e3bf29bece270c0e18042fb86091dd63ecc9be86751c7610c48d88fe51dad3ece8c8931d0a6a14c47d950ff8f0e474c3c3897921fe03ec9398a030f263ae44ce91e523521e1c5668d291d5e14c4295915d235214c45018f6713861e1c85a89891efa43943c98eb9133a4f0c830930519962b346278fa4a2bb4c74300915d120e414a939c75f0f0e1e4c75c8a031ece270c85a89891efa25e4872899d278641849828ccb21fe03ec8d48acd1a5249cc65d852d0a6a4c746278fa4a4e747943c98761235249cc3ca878706b200dc0e18eb91df643fc07d8cfd12f2267469486231c7e2b3435387a31b12361472886070c0217dc73b8ff51e4e330c66b8d25229d3e967d291e51ece270c50191351a52380c353862318ba408c9ba93db1ff6241c478939d0d82310484e928d1c263f9427091bc9d7347943b091a90f0e34a471f86a70c4614bc29b85331d7235fc91e8e3b0e8e36246c28601263a31d471150ff8f0e3d9c0e191a91a52188c3ca8ef721fe14bc29b8d7f247a399c9a88e511fe946a67b389c312f243947d591a90d82241c99a9061133e1e1c56690b513124dd49ee912f202e42945018ff6a02f3d9c4e1897921ca3eac6ad879523521b04483933520c21e1c85a898926ea267c9ee912f1f2634441ac8acd041a405c76c939f207a3bf280bcf67138625e48728fab1ab61e548d486c1120e4cd48308787216a26249ba899f27ba44bc7c98d1106b22b3410690170f2a1e1c1ac820d05f22f7c5a8836724292f7e31187871ece267c85a91a90d82412c47789c312f243947d58d5b120e4cd4830898926ea4f748978f931a222b349958785153a4a7a80bcefd060a0d9c90a529f940647943ca82f91ece0e9485a898912f20d641068b011db2394494f9215202e2f7c0b0836d1a3a373c7ab823317fa4d2c8ee92e322e633ec61d930b2586369a8d4d1e51ece270c4bc90e51f56356c4cf8787159a1a9c31187951c4e42d430485f513124f0c83091a923ca188c3538e270bea181c4bc899f0f2a1e1c1ac8acd041a34a401b928b23aa45ec2888ffb1a16444466b91d3227a420c3c9875f0ec2166c73b9225263e3f846928e74a51720543c38979133e2b348e98e7723ca188c353939f0f2a39448e98793227a389c3008607216a0d641068d290b6235dc203928b263a3f8c2758d271e96416468051a98f0623bc797903b08de1d7c9ed91d327ba44bc7c98d111dd6412c8528efd05f24a7c66b91b18f0e479431187950d4e44f410682f9271e46c49a791d30ec2389c2fb90b51a5238fc2eb8ed11fca13c48d48d950e0a1b8c2d59220a09725e4872898927863d9c4e188ef27b64f745018ff698f3479431187950d4e44f471386010c0e42d41ac820d1a5216c46bb8407263a3f8c2758d271e9634049a790589cef4e7c757890715be280c73b5059a0b2335c73a84e11da13e968528efda656327e8f28b01168245849dd934b22e54e1e9c3939f0f194e1e3ca8785270e327c10691e51ece270c4838f8f1f564cd48308a03260a3bf46888eaf233e070c0ac8b0116823b648418fa5268e2b7c63c808b00ee412c5668df51c9e05bc8b093bb22e64d2c852913502f237b46b98ce323ca3d9c4e189071f1e3eac99a8a0319962b345a08eaf16022b7c6fa9161277645cc7b389c3120e3e3c7d5933520c21e145019305216a34a456690a10c463abc56f934b214a3a1c4788c471f3a25e473b504b8f0a412c95d87950f1a4e1c64f8e6706f24ee49a38e78a70f42d43c44c798f2a1e1403090829cf3241c5018d290bae2b343118eaf1cf231e47ce8adf12f239da9dcc7950f0a327c9dc8359041a188c6948f67270e352c0e18ef9217238c49a492871e424d1c67e8ee30f2646cc8068ca09a97352c3c286231a521e5464f8e79270e4a944838a03159a23bc9215387a3ca1e543c28f671386241c7c78fab266a280c77e9061260a34445668b4116022a749c39373265645849dd934b22e5352e54591e50f2a1e1464f93b90c463d9c4e189071f1e3eac99a8a031dfa41849828d111e0e2b345a08359041a3abc0ac8b010f0623c495980370386428485c8d4b1d3e496c16b90a51b22458468d825f1d3a40346158c31278238d48f78173238a0d946164d1ba3ca1e543c28c9f1df22c047189349268e346a8f7ccfd23de47647bd8f02993f3c1c1068f670d5a1a9c3558c9f23ba3c243c1825f04c6331492b803703860e6c9b68f9119e6019c0e7935719a14ee65018907159a188c7578d291cf24ee481d8f9d12f23b649a39052a4872d048f28b01153a3acc7b389c31f1e3eac6ad933520c22a2c7ca8f99260a4dcc9959161216a3a1c83892d91c1e45cc9dd913d268d346e68d93baa773188c3ca87851e0e0d6410692b3006e280c9dc8ef924864d2492b81951c6246fc3118d291cf2241c3c28acd1d5e1e542eb8c79270e25e47ce9052a37f08ec8df836518594ee68f28f671386241c7c78fab266a280c77e9061260a34445668b411d5e2c049a393b90c0e2b7c6fa91612776))) (q (q (ReplayFast.packedGroup 6 0x1e3c875876116a20ea456793a919ae0a0c7ec80651ff6303c8c292e3222e2b7c85a8a9d24a24bbc40c8a0323c6480c670870b22fe35946e98dab1dce47046028785218216c46459352a4a338fc3c791e51ece3b647ec8d29218a3dec6658a9d13861e4c70190b51efa474475983a900ca2b7c3ca830b061a417c97182f916822b3c5809251240630fc69685ad229606046534d2d8f163a240cb8d2d14064c147c98f991bea45849dd917318c636649e29134a75334a471f878f19961e4c8f287610ebe3d9c76c93a9218a3dec3ca830b1a024bbc9288ff524560db46db830d06de47ec7228cd5005e3b2c56f89c31efa3a248e882f916822b3c5808a03260a3e4c89a91871bea45849dd917318c62a746cc51e3a16a3acc7b383a925c643ac3b08795187e478c2d6914b237a4a3c99b51e3a3ca3d9c4e18f7d23a234a47148b010f163a240cb819d260a3e4c7cc93c5226a478c6cc8c5715e234b434586830e16138487e53c59e524c0448293c511dd480e7b389c31a52332c3c98e0319ae38fc3c78ed91fb246147be8795218a0c2c186905f0752019497192031ef632bc7fd90eb268a38448158ecd19a6419c82b93bd1cae16b427a81812541395e71f878f23ca3d9c8628ccb153a270c8e88eb315be1e5417c8b41159e2c043c58a03260a3e4c7cc8df522c24eec8b98c631b3244d44bc8e569b6f3b346db93b0a3f73ca4980890523f623ba765cccb1a521e4c7018ed90f2a4314185830d20be3dec71f878f21d60d641d485ad09ea1d548a58ca722563fec7659048a2573d9c895844b1fbe15dc0ce92e2994f1e4c9518ffb194d417e3ca83590f2634a4913815902c21e2c9518ff51af216b427a8ffb20be3bb2862ced90f2a43140b0815d1af2491a862c7951c7e1e3c1d48ed505020a0c10692be99971e1c76c93469c7f1e1c7b38e3f07521e541068d291db239449a387931c06332c3c592a30b5a13d47fd90c50536019464a8d00a18b43146948e3f1c4e1b043c28ed9268e1e4c7018ccb25463fec3c5875509ea16b44eb93a90f2a1d7c48393351eea08346d2820d1a524bbc1b693c71e76495c9604da592f22a7475991e51ece270c36089071f1e3eac6ad9061216a26249ba902f1b4a3e4c7cc93470f261d5427a8d291c522d4435d86bf0c463abc5808e5f269e280c7bd8b4124de3cfc8f18e4104be0994969921322a14316971922702c2417c680515195be4542720c7930eaa3dd472082571b56301486291071aee37547f14ccb8c463d9c71f8e270d821e1476c93470f264ea43ca8e511eea0ea41068159199613d474987550f2a3c1c0ac8ed9041a060492b90bf1f063dec0228da09d274b8c14d80651a3a3402665d1e51ece270c71386c1120e3e3c7d5933520c2280c9828ccb1c7e3b647628b4115be4e1c7048d29268e1e4c7148b51216a2a747578b0113b244d48f18c571d263a0c90e4e278ebe479431186a71c4e17d430485f70c0e38fc3ca820d1a52175c7368f2f0ec231343c1846f227a3bac697878723a6384c7a591e51c7e188c3538e270c0e18247368c4d0f0644f42fa8eeb0f0e384c54e8eb31ece270c7c48d4911de4c048308d2f131225e49ed899f27ba44bc7c98f9923a62d4479787611a5238a42fb85d71d5e2c047628adf168238542ca8a0318ba478c62b8e9327ae13d43aa92911c223f9464e8cc926853d2e3c592a30b5a13d43aa8e111fca417c7a58f51193a34249a787211aea16849a18e99198d38563c1846f1a52175c3538e1525263ccc7f28645252d384e3c1846f1a52175c70985970f1638549498ec51c2219146404c4da3ca1a9c71f86231c4e3cbc7b383a90f2a31343c390eb231a43e467e859b1ca249049c392a718f143e66268e3f23ca3d9c03686230d4e389c2fb8607075234a42eb90f9231a33f49208c4323664e1c9a2864122e131363ca922702b2058480a878521061e1a736ce6d189a46448d691e50c461a9c71386011c7e1e5492087871ece056416d820d0c4634a41ac81c3006e307c9c38e5d254e337498e4e6d8f26474c3c352418bea17dc694878b254613d47099240a35b38fc16d91e51ece01b431186a71c4e17d42fb83a90f2a083467e91ad23a61e1a8d6c7930f0e0d640e18037235a39b460f8169254648ba8c8cc4d23ca188c3538e270c1218043038f671c7e0ea469485d70f2a1e0c797846f0ec246446cd8cfd1896175c38386e1239e3eca625cc4b23ca1e0c23786231a52175c35390dd086e473c8dd85971caa1d0436b86e7192e1e1c6f08cb523a631fc7684c4b9f664c743a08c4b0f0e14dc3298f6306b239447ef91011dea40940b54d9ba3ca3cbc3b08783189a188c3538e270bee18043038e3f1a52175c6cd9367086e1c1c7d94d9b8f0611bc79785f50c1217dc30086a71a52366c72a859718d2310c6b7931d08824d12626d1e50c461a9c71386090bee181c71f8795041a34a42eb8c4d20de41446498c87192214b4297852b19161e1c87591d3227a1e4c3b08fcd1d324f0c3c387951ca20d6401b939f1ec23b5c0908f7b18bd4f0e3c193671caa194c3a091e51ece270c4bc90e51f56188c3c390b513124f0c83086a71c7e1d848e98b510f26356c89e8e270c1217dc3038a9d1a52175c7578b010f0623bc70b9091120e412c9b88f931a22478c9b38d9b0b2e16545018d1926ba) (ReplayFast.packedGroup 6 0x2b7c78f938b1c7e2a2c8f28b0114063dac7478d671682446c7458fa31aae4aa49924d678f2a0d9c182820d069e48528cac1590f2a44f48ca530b8f1a4eac673d38b1c7e2a2c54e90711c523acc8f28f67138647447be88ef260241847ca8a0319ce4c14999923524661e543c3811f02422d445808ce522e633ec98593bb1816359c76c878d0f2a08349a681611e1d302e605878e99cb2b7c6724e1d9c52280c70e8ed90f0e421e71f8a8b271647947b389c31efa23bc9809061260a4ccc8e88f9521be3acc78f8b01268e2d448438ec50f1e2b3456f8f9f25fd421e71f934715164e2c8f28f6713863df4477930120c24c1499991d11f2a437c7598b011682421c54e9071246a47848b093bb269645ca843cb411c7e4d1c5a88a8b271647947b389c31efa23bc9809061260a4ccc8e88f9521be3acc78f8b01210e2a7483852ff9d5e4bfa899d1331d59387676c938b1c7e2a2c7148f67138647447be88ef260241847ca8a03260a437c999878d0f0e4e2c71f8a8b153a41c4797878b0eaa11342d884f51e9a47943c184651c3a40543608eb31e3e34a4580934722122d445a090870c46499c3558f792546165c7f392b518b538a63c68e290f0e1e548cf8be29c531e5471483050f0e08341b38ed91cbd4a8e3c9878b202a4a8c3aa914b1fca177c8838d311fc5489e9138159202938a669487931c522d449e4847b1ece270c7be87951c7e1e1c1ac81c3006e083454e90c5202a489c9278acd00da0b6c5f99192a49f38fc7598a9d249e4e2c5459071140647947b389c31efa4f2423d8b511a521e4c7148787218a25e4872878b1ef23024982933323c23abc5808adf1ac5431671f924f1d66280c8f28eaf27162a2c5808159218a2b3456f8df51ac64c1461e8e88a793280c4bc8e3f13124f24545938b23ca3d9c4e18f7d120e3ca4830930526663acc54e9071246a45ac86f92330f0e37bc5808acd25b2383c8b98cfb25ee4aa43c788f12142320c96f9063270e1e2c4eb92d525b54bde566878f1d5e4bda7ffc0371ece070c3ca8d451ffd4bde9c58e3f15162a748388eb325ee47946948b01231e4c2c5a98e29207e3a2c7d18df91f7a2b7c7dc53c99ece270c7be89071e52418498293c90f0d3bbe7779152a46748cc6f153c99c7e2a2c9c5933322d6437c3ca8d2923ca3d9c58093c9228e2a74759919f20e248d45f186230d5647848418be702c235145a0934b22c245cc85e8f67271142f656690bd25b2446c9678d571f463a92841d0830f292f8e7b3878f17c630ba8a3c20d0f2930be16d8c2ea7931e541068795279244f49c591471c7e2a2c8b590df17e62b346c893a71ece033c84c879517c24d1c64f4bf39ece019c5f98bf11c7e00dc0e1879505b6438c9b5821327b14e2e6948f6713864e2c3c289070f0e25e49f18d511c5e1e3c311902f1c12280c8f59375216a1e1a9bac98926ea3174935906320a23a9c0e190f311e21aac623928525f2399c7cb4ea78f0623bc7538e86a05f4e2c48389791aa23d9c3ca87850f0e38fc1ac89c30f16275c8178a0324de47ac65e9375219200dc4c48fcf02363d8409f820d185938be9c5890712f235447b38e2f13124dd466693a12716241c4bc8e2f13124dd43c387851ece38fc6f783a91aa24f8c3ca89c31abe280c62e926b20a243a475381ef1d0e23bc87192bb1eb54e864eb8a0324dd33364e1878b13b238246664e2fa16a1e1a9c5d38b1c5e4e8471f8a8b266a437c9c78b510f0e3b649a353359c7e2a2c8b5538b959a2b3c3c3938b1ece0ea43ca8e3f041a4c0499a88ef120a01b416d90f7233e420c0458e5125d24bac8219384a717280c3c38f67159a0ea43ca8e3f138608349c58be905b600dc974912724fe33148564be98d822fa456786231ece270c50191350f0e42d4566844d0f1a34a43c18f2f0d56387484487610eaa1d7c8e9866d1a46190c390933f1d3138be3c38e2f11de1e0c757878f0f2a2fa471f8f6713864e2c90b8e1d14064c0489a4e2f8f1a1e1c2d88eaf1c7e3d9c5f1878f0f2a2fa48718e2f1d5e1e3c7b38e3f07522bc45778d170f2a056460c4e2f8f1638bc89091a72716485a717c03703863abc3c78e2f18d638748fb9216a7433d9c4e193a114064c147be8e88a7434e847c48a03260a1e1c5f48c3da3ca3d9c3c681590b72270c86290b50f1e3df4830930111e2387461e933b24ce42243c9875f0ec2409c9c88ffb18b6452c68453a19ece270c4eb8a03260a1e1c9d090b51f5626246048ce3186d3e267b389c311de3e24980906114064c129c7d38f1f5a2d048409372a71f3c7c9b98b410f0e280c7b3878d11de2fa44e19301226a3b64884cf2f0eaa13d488487831c3a42d43ca820d069e0be41d28d29271e4d1c7788e59269a3f1409091a10c72409c3c7912b1a4542066948e290f26474c3c34fada27a3d9c7d690811a8a1e1a840c79521021e1a7d6c20d0f292fa623d878ca7134e245f44c3da27a4d1a9b9ce3f23ca2c0454e9373187a45847d6921e9c3b12d470e521fa3ca2c047458fa3243e45cc56f8c62983301b40e1938b183143163ca8e3f041a3d9c1d492fa9c7f1e3471f87869b8b1e143608dc4a2574a8c2d684f50eaa452c8954e3f9c7e1e54862830d199608ac1168fd49997332c69487931c063b643ca90c506160c3482f82f916823dec3af8f671c7e)) (q (ReplayFast.packedGroup 5 0x38fc5458f2920c23e54501930521be4e2c9998db316023e648b98cfb159a41c46948eb318163bba78fc78311de3c7c97890c31b8a4dc471e8eb3227a4ccc7cf9235268e4d2c5a8917319f6358c78c93bb159a48540f98d1ca74f479458092b3271638fc54593a7269645cc7578adf16a63acc8a95027a3a21e1423d878ca56747443c292b308f61e32959c78d23a21e149599227204e3cbc7b3878f07521b043ca8e3f0f0e4bec3c5901519fe3dc2959c78f1e5e0b6c03691d10f0a1e543c983050f1a0d9c959815902c20574858878b005a330494d8ed91e222fdc6fb52b3a3a21e14797878f1ece1e543c9878d0b62409c03692b307521b049d5878b089a483c67f8c05217e46141da83b9188a44b46d4866909d236ac7a68dc924b233ca85fc7930f1e1e5418290bf0f194eae3c7879327561e32813c20d0f293cbe3ca820d1e5e409c76c8a03210d3cbe3ca8f2f05f22d0481391e51ece38244e191d1120a3e3c7d58d5b1c7e2a2c47787850f06430c98090611f2a2b3c9c58b0112ee456462990df274e378c8b08f1922e6339454e90709e5f3b643c791d10f0a3cbc91383a91daa0a0414192bf0f0d409e8e887851e5e1b043c5902709ea1d5496b878c9efb42d43c351d1a3a242d43c34f1985f23c628e8d38b1c7e2a2c8f28f6713862c048e88f7d1c5223bc9808eb320c23e5470e8907261638046b3878b13ae39ec54e90df266641c491a923319ca45cc67d93bb0f2a083489e8ca49acf38a48f28f6713863df4477930120c2359c7008b5123a238fc5458f951d663c7c9c58b0115be3e7c97f8e3f15164e2c7148eb323ca3d9c4e191d11efa23bc98090611f2a359c7cf8adf266638045808f6b26161e54714820d194a3c1c3c1878d08de1e1c3ca87fb078e3d9c1d481591c7e08340f98fbf06ca03ec82a93632266449c656921b1f860b548e28f409ed72d048b093bb22e643c454e9070a5ff1e3c56692fe9acf280c9824f9fa1be4ccc7cf4e01a6161e541068ed91c014c2e70e8e292616359c5018f6a9acf38fc545938b1c5247947b389c31efa23bc98090611ace4ccc5808ce722e63a3c9318ce4a61738a48f28f6713863df4477930120c2359c5808ce722e64e2c71f8a8b26163e663c78acd274e4d2a6b3ca032609339e7148ce71c3a241c8f28f671386474471f8a8b1efa23bc98090611f2a3acc9c58b011ace38a43ca8ce706ce47947b389c323a238fc5458f7d11de4c048308f95041a3acc78f938b16022a748388f99232a302c8f28795060a4e2c71f8a8b1602280c98293331f3e3ddc81f8e8b1f46355c5a0834f2429359e3c589d71cf6437c9998f9f1eee) (ReplayFast.packedGroup 3 0x1e349738f7d0f1242d43c34f7d953a3df49c58e3f151641c481391e52566188c7578adf1ece270c8e889051f1e3eac6ad87850f2a2c0479490611f2a1e1c4bc83591e3e3d9c4e191d1120a3e3c7d58d5b1c7e2a2c79490611f2a4e2c83892b31d5e2b7c501930521be4ccc6d991191c7e47943c38adf16023acc9cb90f122e633ec8e993baa2334acc7578adf1ece270c8e889051f1e3eac6ad8e3f15163ca48308f9514064c1486f938b266636cc3c381c30f2a44641ac8785159a3e645a083a51ffe4e9c07d8d45244e3bdc6bc8c1d1d393e669598eaf15be47947b389c323a224147c78fab1ab6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000400088040000000100000000000000000000040a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000400088040000000100000000000000000000040a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000400088040000000100000000000000000000040a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 172, 206, 215, 219, 234, 251] 0x8000400088040000000100000000000000000000040a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
