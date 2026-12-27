import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6985b)) (.fork (leaf 0xd618c2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc59833) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a626c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdbdb035e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43b859) (leaf 0x13b846))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x5602c)) (.fork (leaf 0x1c629c51883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf4de2258)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe6dc6250)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcd593242)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150870))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x101dfc260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da394568a5)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12781e)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11f88e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x18620c21803)) (.fork (leaf 0x1161a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfbdf03de)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb5563234)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xed5d3254)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd4da2246)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456831) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x107607262)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f636c6985b)) (.fork (leaf 0xe21b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e2644b893) (leaf 0x143856))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12689c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de39c718a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11e88c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe95cb252)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd159b244)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da394668c5)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe3dc037e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x120890)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfedf63ea)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f891) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf0dda256)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63dc79873)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd85a9248)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x20230440841)) (.fork (leaf 0x1762d4598a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10a60d418)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6985b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec59893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdcdb2362)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12d8aa)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x1378be))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c728e3)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe7dc8250)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19626c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10c145) (leaf 0xcf597242)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf616c1d81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10c15f) (leaf 0x102dfe3fa)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1722dc5a8b3)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x18622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758730c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f82e)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11b806)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xeedd63aa)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd65a5348)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10960b414)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdfdb824c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce38c53867)) (.fork (leaf 0x102a03) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc3d802fe)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b452825) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfadee25c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb355f2bc)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x13e25c4781f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeb5cf252)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x104147) (leaf 0xd2d9e33a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x105e04262)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x1458da))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1288a0)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xffdf83ee)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbc5712e0)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12c828)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e638c69873)) (.fork (leaf 0x13625449883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12581a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1338b6)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63746d85b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc59893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2644a893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xda17426845) (leaf 0xdc5b1360)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf5de4258)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe75c7250)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x103145) (leaf 0xce595242)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe25bd24e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x12622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf225c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb6565234)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee5d5254)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd5da4246)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10a163) (leaf 0x108e0a264)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1b43584d) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdf5b724c)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12e82c)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd1d9c336)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1318b2)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe45c1380)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xca58d240)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xff5f73ec)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xba56d236)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x104159) (leaf 0xf1ddc256)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10ae0e41a)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x134838))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1722d452895) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdd5b3364)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c63867)) (.fork (leaf 0xf61cc3585b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf7de825a)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x129822)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce12423843) (leaf 0x122894)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63cc5d8b3)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe35bf37c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc8589310)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xba1340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfe5f525e)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf21dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb8569236)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f899) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12b8a6)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124898)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17e2ec4f89b)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe05b9370)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43a86d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc4d82302)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x12620c09803)) (.fork (leaf 0x10f1a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfb5ef3dc)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb4561234)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa212422809) (leaf 0x123896)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b454831) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x106605262)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22844c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe65c5250)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11e23445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x121812)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x104177) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbd5732e4)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x4e01c)) (.fork (leaf 0x15629451883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf3de0258)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdb5af24a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc59893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10ce12266)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdc5b124a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43b839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x5702e)) (.fork (leaf 0x1c62ac51883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf55e3258)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe6dc638a)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x102145) (leaf 0xcdd94242)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3945a8a5)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x146685508))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12789e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc658523e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12222408809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfc5f13e0)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb5d64234)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeddd4254)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x12223c46889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd55a3246)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1328b4)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xe21b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2944a835) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x144681286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdedb624c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c71867)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf95eb25a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x202384688a1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe9dcc252)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2344580d) (leaf 0x140850))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd1d9c244)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde19c17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x131832)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc9d8c240)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xff5f725e)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf15db256)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd8daa248)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xba15426845)) (.fork (leaf 0x1762d459893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6585b)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdd5b324a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x7506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf75e725a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe7dc838e)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45288d) (leaf 0x151872))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1035ff260)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x110197) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe35bf24e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14624c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc7d8830e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12f8ae)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfa1d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb7d68236)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12b826)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63d479873)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124818)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x109e0c264)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee35c5b897)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe05b924c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x104a07) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4581300)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce39471863)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11a804)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a824)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x114a27)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x123816)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x105e04406)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 24 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c668cb)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe5dc4250)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1922a444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xcbd9031e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1005f93f0)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xbcd722e2)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x87)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12c8a8)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e634c59873)) (.fork (leaf 0x16625449883) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12589a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x10c611266)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2644a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdcdb224a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x5d03a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12d82a)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe618c29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc6d8d3)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe75c738c)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x109145) (leaf 0xced96242)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x10aa13) (leaf 0x102dfe260)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe24e)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc758723e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfcdf23e2)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ea1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6d66234)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xee5d53a8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4346)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e22c456831) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10960b264)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdf5b736c)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc357f2fc)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12e8ac)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101147) (leaf 0xd259d338)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x620bc1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x105603262)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc31853) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c678c7)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615429843) (leaf 0x128820)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x15226444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcad8e240)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xffdf825e)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbbd702de)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x85)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf25dd256)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63cc69873)) (.fork (leaf 0x12e25449883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459833) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x133836)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e440879)) (.fork (leaf 0x1722d452835) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x115195) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12681c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c53867)) (.fork (leaf 0xf61cc3583b) (leaf 0x13c848))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf85e925a)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023846c8d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1298a2)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2444688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x103e00260)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x108a0f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba354668c5)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe3dc024e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x18628c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x120810)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xda1341680d)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf625e)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8d6a236)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf05d9256)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd7da8248)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10a60d264)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f636c5d89b)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba24c)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c63867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11f80e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14620c11803)) (.fork (leaf 0x1131a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfbdf025c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb4d62234)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd45a1246)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822c456891) (leaf 0x153876))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x106e06262)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe65c5388)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13623445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x121892)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1308b0)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x10c177) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x4f01e)) (.fork (leaf 0x15629c51883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xf45e1258)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16626c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdbdb024a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10ce12422)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e667cc8c6e9fcf3e646364fe59f3231aa7f1cf9918d13f867cc8c669f233e445c24fdf9f222e0a7eecf9117013f6e7c88b7e9fb33e445be4f839f062dda7ebcf8316e93f567c18b729fa73e0c5b84fd19f062dba7bacf7516b13f3e7ba8b569f9b3dd45aa4fcb9eea2d4a7e4cf7516a13f1e7c08af49f8b3e045794fc39f022bc27e0cf8115dd3efe7c68ad29f0f3e1c5614fbd9f0e2b027c4cf8915693df67c48ab29f272a947c98f7d152d3eee7c98a929f7325dc2cd4fb792f614a27dac9770a193ece4bc82d49f6325e41694faf92ea0afa7d6c97505793eae4ba812e9f5325e40434fa792f2011a7d2c92f0dbe22827d1c3a107213e862b8857313313e7e36388b310ed3e7636388b30ded3e6e080897e9f33318c7ae8c649f2f18cc31a86370c723d543bc877d13313de60d289829ee701b40314f75969a3d6c5a74f8396d62db47bfc983028616ac4c24f7b96b6273c5ae4f77970e2e247c2c16f13053e465bc8f6316f53e2e59080e716453e567ca8b3316422c8c7c58f951f1e3e045998f9115ca2bd45838f95166a2c4458d4f8b95f2271c57d4f9196462c8456d89bd15b93e567ca8f911f022bdc7c78ae91f162b647c38ac91f0a3ddc7bd8f7f1f063dd47b98e171c2a29627b9cf7314cd3dd67ba8a749f073e0c53f4f7f9efe2a327bdcf7b15393dde7bb8aac9f0b3e1455d4f919f023e3c7c68f871f122c2c5868af915f62bd45728ae715b62b7456a8ac3156a3e447be8f79152a2a5c5488a851d522a0a7c8caa5153e2a840798f909f2b2c4458f4f939f262a047ab8a829f273de45424f918aaa25fa7c0caeb1ec22bb27c7cf8d1f162b5a7c6cf8d1f1e3e047be8f79154e2aa45508a95152e2a445428ea715053e3e7c48ab69f1b3e1c5624f8b9f163e247c28ab89f173e1c5634f89955e3d7c5584f87957a3d6455f4f859eee3e045554f779ef63ddc54d4f7b9efe3dec5454f7f9f063dfc53e4f839f063e1470a8e1314ad3e167b98a649f073dd45394f819eee3df454c4f779ef63ddc5444f7b9efe3dec53d4f7f9efe3e047098e1114a93e067b98a629eff3dd45384f7d9eee3de45434f779ef63ddc53c4f7b9ef63df47088e0f14a53df67b98a609ef73dd45374f799eee29dc7bc8f7b1c1a382c5274f7b9ee629727bccf7514d53dde7bb8f791c1e38345284f799ee6297a7bbca6d1eeb25e45344f7392ea296a7b8c0091426002a7b7c0091422002a7b6c009141e002a7b5c009141a002a7b4c009140a002a7b3c00913e2002a7b2c0051352001a7b1c005134e001a7b0c005134a001a7afc0051346001a7aec0011342000a7adc001133e000a7acc001133a000a7abc0011336000a7aac97b12ee26527a9c97912ea264a7a8c97712f626427a7c97512f2263a7a6c00b12e600227a5c00b12e200227a4c00b12de00227a3c00b12da00227a2c00b12d600227a1c96700153d064b2800a9e7f258c0054f3d92be002a79dc95d00153ce64ad800a9e6f25640054f35928a002a799c94300153cc64a0800a9e5f23840054f2d91be002a795c8dd00153ca6429800a9e4f21440054f25909e002a791c84d00153c8637a80069e3f1bcc0034f1d8de2001a78dc6ef000d3c6637680069e2f1bac0034f158dd2001a789c6e7000d3c4637280069e1f1adc0014f0d8d6a000a785c6b300053c26357800a9e0f1ab40054f058b7e001a781c5bd000d3c062dd80069dff16e40034efd8b6e001a77dc5b5000d3be62d980069def16c40034ef58b5e001a779c5ad000d3bc62c180029ddf16040014eed8afe000a775c57d00053ba62bd80029dcf14fc0034ee58a7a001a771c53b000d3b8629c80069dbf14dc0034edd8a6a001a76dc533000d3b6629880069daf14bc0034ed58a5a001a769c50100053b4627f80029d9f13f40014ecd89f6000a765c4f900053b2627b80029d8f13d40034ec589e6001a761c4f1000d3b0627780069d7f13b40034ebd89d6001a75dc4e9000d3ae627380069d6f13940034eb589c6001a759c4c900053ac626380029d5f13140014ead8986000a755c4c100053aa625f80029d4f12f40014ea5800e12ec0024ea3800e12e40024ea1800e12dc0024e9f800e12d40024e9d800e12cc0024e9b800e12c40024e99800612bc0004e97800612b40004e95800612ac0004e93800612a40004e918006129c0004e8f800612940004e8d89420022745c49d00113a2624180089d0f12040044e85879e0022741c3cd00113a061e580089cff0b8c0024e7d85c2001273dc2df000939e616e80049cef0b6c0024e75855e0002739c2ad000139c615580009cdf0aa40004e6d854a0022735c153000939a60a880049ccf053c0024e65829a0012731c14b000939860a480049cbf051c0024e5d828a001272dc1230001396604e80049caf026c0024e5581320012729c0970009394604a80049c9f024c0024e4d81220012725c08f0009392604680049c8f01840004e4580be0002721c05d0001390602c80049c7f015c0024e3d80aa001271dc053000938e602880049c6f013c0024e35809a0012719c04b000938c60028023000d38be0028021000d38b6002801f000d38ae002801d000d38a6002801b000d389e0028019000d389600080170005388e00080150005388600080130005387e000801100053876000800f0005386e000800d0005) (ReplayFast.packedGroup 6 0x2c8c5a28b3913962cda7c3d19f16222c628d0cfc315fd467e7e18fc516093f0e7e1919f23423e1c7c4919d1f2546867bb8ad0a33f460c570519da33a25fc54f84e11541467654f913f1541466e62a8f6718ad46666478f651921465e64e86ff193d46568ca897f1aaa0f0c6ab51959aaa211c6ab51939b5e23346d651919bb245746eb4fbf9bf23dbc6fd518f9c023dc47014fc79f8a2c247e391831f1e2b927e2cfc5231e3ddc7df518fa3062b8a7bbcacb12fa01e4566518d970e46345c38f77130e171c5c4518d93022e240b2898aa31732043708c82a31308bc4c25187930606dc01c9022a30b303412c8c0ea3072b6c8238adca30333346708ce319a6335466389fd197d45fe03780629cbf260c0d28e5f035145f64c689170bde24128bdc6c50e6545e64148827133145de31b863520293c5e3ae87571e2e13747aa51758ed61dbc7aa51739efe411c311822ea2e326144bf85170abe3b8c315516f90ee28cc43c516da2d2193c833516b8f7226228b4c6510caa40528b3c98d11fa29044825165847226128b1ce591ca608328b0c4551319457e2e889809f0b3e142e38986a2bb2464233898ca2b7073c0e88f4ea2b3245442a8906a2af030424a8392a2ab104420a8996a2a71b7c3ed5151937208428a7c98102ba260409581b30329453611e812b0425452e2348241041d452609f822ea28f0a1c06d514583a2018a8a1c23d039e049c1095141814e25fa89fc045130544f605580af1e9d44ee1ef83dd1e9d44e62098417132d44de423897ea26b1ddc3c08f54a2672624365881f0f1e2454896513193121efc51987c09daf25fc2b08ed70ab944be134827313de1a2a896c7bb1311430e3ed90c30fa144ae11782351cc244a611f8f52a24f1a5c4be83af224b01dc06b512384ee0a1c34051219b2622dc6ca4f278ff21fec7aa4f099e123c9c4cc511f841a26d4108511d9316102c4fc8404a23720b441c8998a233041c7aa8f651ff9445e43090cca22b26142268441045d444e6068249181d444667d87af19f9443e2f185df133144362f085e71331412e3d2904aa217261c2e186070d0144262fe85fb220f1c047a85105930e1a8c2ff8684a2071fdc3f88f54a203164c43e50ff9306409421590fd93a206aa87dc647133143e645c88bb133143de83688fca1eb009c4be50f397862f62878cc0d0486303a826c9850b4e4132877c5170c5543562d490d4a1db285c2b350eb925e1e7436e90e98fb628643ea50e7820a25fa872c98b07a6108486650e38f862622870c98b07a6437e21190cca1bb1f6c50d87d8a1b709a44c350d9930a24c42d386250c5a147478290d4a1af260c83589d320454356498901721a7229451b88a8a0a716a48295095930a260483d90950c5943462e190cf8b1a1612866c4031315432e6e08f6b1b8543264a78968a18f27a413450c58b1a3d42861cedb20bd41be4c3828f20dd423e36f892f211d4306083897ea17f3d5436287c2a17b20dc81550bb92fe26ec08050b9920228b448350b7872627fc1c75047a08e14944bf50b599ee3432859cd611ed2358a855cde3215542c61e9844ea15f280422b50ad8c5e261283ed07d1bd942ae83e8deaa15322c44578998a14f24b44948998a14b11644f3844ea147261c13589e520a142864c183ed07d206aa84fc6350c5d42763a587410e59426e4a7892d0d4e25a284cc9810ba23bec2e75093a126260284bc8a3149a229a84acf011dfa173283dd07b1301420e4979082a1273c0c77f85cca123164c7aa508fa0da1f42846c46503a61152845c46508a942267708f54a10f42144c550639dc2418a842c9830852408a841c6df0fa142063958a3b0e5141fe3f98998a0fb379c7b68de8a0f73bcc77a85cca0f318243038f50a0db1e7c83650778d0628b43445075930a1e5c81c8933207618ac77b8f54a0e73b9c7aa50718c0a180c7a84ed39da63d42837c98703ce4142836c79d1ea141ae0d78982a0d33b8c77e8f54a0cf1d8c3b289989f631b8c7d850659dca3d52822d0451309418e78c8f54a0c31f6452287d2a0bf3c847aa505d981a091c607505b8eaa28ec3a950598d962454439505784d6261a82aca2120a93fd67fa8988a0ab16347a886f90d7e1caa829d0171f4941461338986a09f26142ff904d92621892825c7a31ea141262ff898ca08f020c2938984a08b17fc81c504384e2261a820c453131940fe7aa90150da61d6a81ec9830282108c7bc500185de400281dc7d11e2a1f5a81cc9851266189281bcf5b0bf2162c2c25035930a04dc11c50338b523d42818c5d90bbe400a817c1cd04e140b636e87d0a0571f6451c87d6a05307ac4c25027925e1e1c3e8502591b2408e0d48982a0433dc44a688d7125a25a280fc64d202940763ab8a370eb5406e4c68905148e240280cc97d00ee09dc06d501790c621947a850158ece1d847aa5013867a0ce43e89011925e2632787cf0f10b23d42807c4d50ece1cba806c3d3201711d4227500988ee24fc4c250038fc2400a803c3a7072240161a183451e9d3fd67fa87bf20071f947aa500185d63d3a7ffc3e1124e3fea7fec10902163d4a7fdc6c9116621d27fcc7850f123d427fbc9850472275411a4ff593121eec78c87be9fe70cec19b8f4e9fe301b406b4fef85da3e8a7f6c341067e3d3a7f5c31d06463d4a7f4ce091c31)) (q (ReplayFast.packedGroup 6 0x2cf48c1518da32646347ec8fd116be2cec7e4518da31a2e2a8c9cb251f7f2bf45894fc195223f028c7ca8f1f813fa67f4918f1f7e37fa8c7d18f1c0d3fa67f491931f7e37f28c9d18f1c09432e8658dbf232636d2865d0cb1b9146768ce8dbd232636ca8ced0cb1b8d3eee7dd8dbb232636c27ddd0cb1b893df67be91951abd3df68598d6a9f7b3ef48ca8d5c9f7b42cc6b44f779eee46546ac4f77a16635927e5cfcb1eee462c6464f77a332326a7e5d19719513f4e7e98fcb2316322a7e5d19919313f4e8cb8ca69fab3f547e9918b19113f4e8cc8c969fab465c6524fdd9fba3f548c58c869fab466464a4fdda32e328a7cccf991fba473c6294fdda33631827f3cfe71fba473c6284fdda336317a7f2cfe51fba473c6274fdda33631727f1cfe31fba473c6264fdda336316a7edcfdb1fba3f345b18fd49fb746345c75183a3063f6c7e98fcb16c1460e8c68b8c9f833f048c18f771f7a3df47dd919ca59f3e1c4be52cd9b6e23646dc51198a4625fc823851b22314b2e23b9152a25744ac4c251459eb202048a252c99eb605a409d8124a58f3d7438286db0d71468e4c38161234547861d291e0a58b0e944c4891523c14b0e7ac85070a0544de7ac806b00c54b0696083c3226d4b063fe8394a57f3d64050808100c5454611e812b22a24532867cf5b219d4af67ac9144a2b345644c650c9906a210c4209141072d3dc67b890c8a1373dc484d5029925e263449d89392052113a817c98704ee40ba7cecf651f394aee4c6891710ba23fa806d00d131946d68da898aa57310947b883bb0916128a95bc97f1c7e38dc08352b5930e436c4ed826ca56726040c889cd03254ac64c684571406114a85dd0bb21cd41de83b8986a55f3d8404f52ad88ae2632955c44f13194aa622c898ca54f18b44c252a58c522612951c62b13094a8631389849ecf3d9c358529f8bae260294ec35913114a6e7ae86b8a5333db44a352979eca1bda94acf6f093d4a4e06d897ca5231a144c3528f8d02261a946cf610a814a2e3de8988a04320e48104fb7a08e3eda944d04712f202127d4d0471f514a1e7ae82b0a50b1efc4c452839eb60492940c357131149fe1ad8988a4fb0d744c4527b86c226227b4cf6907a149e61af8988a4ef3d8c2e052759eb2018a939c0d512f949c606f897ca4df035c4be526d81b225f2935c0dd12f949a67ab8024a4cf06ac4c152659ec60552931cf6b086149860d38982a4bf065c4c0525d8322260292dcf5f00b549660c68980a4af06544c052558816262a929c40513154946204898aa49f101c4c5524d9eb61612925c2331309492611a8984a48f08c44c252459ece0a9a921c23713094906206898aa47f174c4c0523d8b9a260291dc5d5130148e62e78980a46f3dbc4b0523592022632919c905131948c67b88968a45f23f44c6522d8d0e261a915c907131948a6481898ca44f23fc4c6522581fe25fa911c0fd12fd4886228898ca43f09b44c3521d84de261a90dc56312fd48667ac8502a42f159c4bf52158aba25fa909c56512fd48462af897ea41f1a244c3520d8ac225fa905c683130d482633f8986a3cf3dc425151a1919645744394f87806a135c4c04fcd9f9a3e1c5a08b4316722cdc588897d02222c845938b1523422be405b8afa9f0f3e1c59091e712fa2c4458a91a115f202a457d5207839a0a4413952059a4a440c6935203831e2602900c2f305f23d3a8ffc98d126217fc8b351fd817e02ec7a751fb8756207c1c951f98dbe409a8fbc98302d204ec7bc51f5930604dc0d9906aa3e725544a9838ea3e325fc14d803d01f947be41d86fb0eb547b6081897ea3d7262c20589fb081146768ce8aa29f0f3e1c5955191a32237728f4d1911bb5479e7c38b2c9eef3ddc5675183a3062b7a8f2c9890d9620ac3dd51e3818607648bf51e193120eac8efc6cb0f854776669832519a945fe7ac833b22fd476e606863b181d476669287e71a4d475e6068641181d4756040883712fd474e39987311196260401a897ca3a33fcc1d28396a39f31248d28c46a39b306c60e8c0d181e30044f68bf8a397334c3b48cd4a39318944c251c7871e270c1cc51c592fa035c4df80d4a387152c33f51c18d221a0289fd13f09c225fa8dfc98b07ae46f621191b4a2f740548bd8f54a37703042488272a37306b44c151b7922624344cc51b5881627d420151b38fc61f7c4cc51b18f0e1e2c805d00b131946be4be80df135a036a8d6c39d076e0e628d5c9850a4640e28d4c42902ba103a8d3c4d10e5546968d291a70542260a8d3c6a912fd46964c3829305322614355897ea347261c13c90da9f2707bc0f68f4e9f170ef41df897f1f03148c2ae50a5a14a26327c7c16121b53e367ba911e9f2b3af476287289f8b0dac3f389889f8f3d5c2654f75825a16644c04f83930a169c31a86289f231e443c68f509ef7334c1988cd4a33f467c7bd8f911f063f3c5b48f751f8e3f147ca8f8d1f1e3e045a48b3716962be45888f8b15f22cdc56580c712f93e2e5698ae71f162bec57c8b39166e2b6c56e80e30aa625fa7c5caf515c62bcc5848b1b1f162cba7e2cfc516062c4458c4fc796223f1c58d8b311f2a2d2a7bdd18d1725467e5d38ba5233e2e547bd8b96a33f3f3c5b28fd71fbe3e268c68b909f9f3f3c7c48f871662467c7e38b1c9f132d1c7c38b2b1642) (q (ReplayFast.packedGroup 6 0x2662a1acd1d1a6150ce0329274a86334c46a0542f8a423d429eec98b05ea4f72a16cf591e9d50ae4c3829520a305b4828542988424902a13c04126d5509616892869d7b3af475a9210a8471b4c3ed8f1d0eb950869f690030fad507e80a8f550da61d729f6ca1b0a364fb2a0ec3a50721506e363872ea83348e475f923aa82f232c80754158a424722a09cd7f2823362c6cc540f8a4625faa06c3bd238d502e7e28f52a8134c748ca907d25ce3f7c8558fcca80f3aec7629210a80b3e1c84054038c6e3d52a00c39513ee0e429ffcbeb18014ff62f2923ca6e74dcc4c553fb8e5a28bc39753f98a1248629fbc98b08464f7a9facedb0a364b2c4c2506592fe148c3eb903b20ca486a9f9c63725454fc628587c4a7df18dc28d92a2a7db400c7aa86d30fb54fae05983a507294fa64398eff10f5485e90b8a1924194f9e36590bf8e563b043994ff593123fd4801850b217d4f964c681db27c7119491053dda7ba262a9f0c51f24314f7e4c5816d21994f760b693db885243329ecc6cb0b2e46829ebd37f27254e1e9c38984a7ab262449391e4a7a702b40588f4ea7a31a449d7868aa79f236492753cd8d9a0ae44c453cb91b210a43a953c98d864b1a761cec32479492692589d124914f1e0f581e926914f162d392a6a787079c9aa50df82ba437a9a2d0150c864d129e0c915131a45740e99160a77f48245139290a77b07840ef9348a7774dcc4c153b982be3d3a9dbc9992152231443b53b58d421a9c85453b39dae4834762937ea7630a3c13953af8b8a170c7a853ad9dca3b9c7b353ab89a23f1a9d4c02922494e9e7a7915b273d4e9609493a3827a4a0a9d0c97d015a4d829cfc12902ae4a0a9cec9890a12249c9cb4ed99db23b8c90d539b924e1b2c43a53998b86433a9cbc9890d964cfa84fc9850b4e427a9cacf55202a1b543ae539390f621e436393918b2a3d5278dc8791e3621ca9c7c81d104642a29c6c85710b23d429c5c6bf25354e260b6815d13021a447c2920ea70f145c31b9385a15a2894951537590ae4dd29aac0b326a94e0e71e8e3f24d54e067a7915b25914dfe45988b51ea94b0e28892c2a6fb1afc963537b930206dc01892b2a1fb260c87e9022a6f311948ae9226a6ef0bb4058934ea6eb1b049635373a4a62774920512592fa0a04892537185160a744cb536f8d421a3c83b536d856a4a1a9b5c0290162056c9345369931a11940f09160a11b42344c653678d4626129b2d2ab26c707ac0f48f4ea6c325f4140806b24dd4d7e8d2828f24114d76350868d25214d6e09d9282a6b30f6c1ec8f4ea4b349644eb9202a6af06cc0db8f52a6ab0a3c13c815904e54d4e03592bca6a32604140812924054d3e015817124d14d362a19218a6970ecc4158988a6930bec17e8f4ea68f217442f8f50a68b419c31e9014a68721749a0c6d925354cfe4c4881f22594cf64be9271136e49b299dc07325253dde6b88d4d1eed4ce66948d3aa66f340468d53359a023452999ccd919dd4cc68cb8cc2a65f32bc6615199995e33228cdd19b23314b4e6098c26a5b7304c6164fe3a5a22ff27f0cbe717f93f765f38c029f933f245ec518da31a2ed296ccb9b17694b7e8c68baea5c32e6c5d752e3a5ba4b8c69552dda5ba4b8468b52dda5ba4b7c68152dda39e4b7467851cfa316473c66d518ba32e462c6625197a32e4b647ee8fe118f1465e8cb8cb0a5b34b647f192db187d4b6696b92d918514b5e96a92d718294b5696892d517fd4b4696892d317d14b467e492d117b53f267e88fc917893f468c68fd117613dce7ac8e211fda3dca8c6cfd9231a2e728e0c16d130e05740b991c113014cb642183c4a1ab3a5474890d4a1a33d6c42f860721a13dbe34c8f6f105223444928960a657212c287532991b6167a993c9570a554c961518130a6470a8c0455321878e0b1a98fc42f0091464624d847c9f7f126c1ba519389360b628c1c49905853f3e7e78b272306464c59f4fd99f9e3f647df8b28a197432c8c852e5a5ca4642974d0cb25d14c7697292e8a63736446cf53199b1e367a98bcd911b394c566c78d9ca62735dc6c253119aee360a987cd451ef94c366918d36a617348469b53099a4634d2983cd211a694c1667b8d0ea60733e46865301999e339297fccd119c94bf66678ce6a5f7334467352f99f9632ea7cccc331f314bde61a8f98a5eb302c60f52f39812307a978cc0b18414bbe5f08bf2a33f467c5e84fc3a33e2f3a7e7cfcf1f862c027e7cafd162d3fa66f88fe89f9b37bc7f44fd79be237d27efcdef1be94bb69768bb89f134bb45db519fa5da467c5dd4fdb9fb62e7a976d2ed1f123f7c7eb8fcd1f9e2d9a976cfdb17454bae7ed8ba09fd337cc7f4507d9bca41f28c8cdd523214ba66e99190a3d337448f452e79b9e47a2865cdab21954b966d490caa33b369c8ce51959b4a46727ddcda31f753df66a98f7c9f7b35447de50b39a9e42cc8ca8d5aa16742cc6b352e39a264b8667f92df99da4b7666b91cf9982462e8cb8cac9f9731fc7e54fd398fa3f4a7eacc7b1fa9466663b8fdca32f3f848cb919918ea462c6425199a332324a8cbd19719413e666228f989fcf310c7f34fe598823f928cdcc3d1fc53f8696d8fe1233630ec8e78c4aa337466c62c52db984a4b6660892d797f64b565f292d397ae4b465e08fc9975a3f468c68b989fb3) (ReplayFast.packedGroup 6 0x562e2fa891b121155aeab58982ab1321d4510887aab0f17fc4988908a40700cc9015585824e08f488f5583805e53d2ac0c6dd253555de48b8908a8eb1544a3a9576a497261492189bb249555fe4c19267136246e2abec1292af70a0410553cda79a1b0494e55798e024e2aabbc97d005e0ebc9355575850e082aab9ce651ff955c634b9273005e25f2a8ec987234a0a6ca8e93bea2a720d48a9556f904a207c94e556d8dae1f52ab5c0392ad30a6c7bc556790aa24bc48454758a9651d44be5565a34a408aab1c07524f93b4e7598f0d1da555868e58cdcaabf0e9419e9400aabb1ccc85f8f1d1ea9556e2a293e0aab324c491754ab930e125405994aaaaaf480c731925c9ccb082c732820eaaab04340878996aaa7049c09a9282a6d326042cb88cf247155464c6955107be4da489d5551931a119495692a903be3fb29b4cfed26d13f667e78fd929922c82aa7cff3283955362a385c509be4eaaaa5c6bf23415526232929c9eef260c09c81b324cd502636794db25354b369668d8d26365424a044fdba9a62eac4c18981172e52147ed8bb3178d4c3e9669408a5cb4b349725455a8aa4c3aa6ad4d528aa3dda7ddd2cd1f7542cea2a90b2a5d7534c975519ba8ae466a8cbd4d328ae463c8cb8cc89fab515c7ea52d7a9a6463c96b8c2c9fa7515c7e952f9a8ae4be27c4d4d31f11551ea698fdaa31b463ca69918ca5db534c976518ba9a6515c8c7918aa663463ca69945726613f8ea69918f1fc54b56a69918f25a94b768c7945729a64b728e7d18f29a6515c8e78ceea5bf463ca6992deaa8b463ca6992d7184d3f26a69918f1f913f46a69918f1fa13f66a69918f1fb13f3ea69918f1f9d4b46a69918f25a2300a977cfc325dd4c76966931ca1974b3486552e9a59a4ba28ced2cd233946569669194a62753549895311a9aa4c427ded4551f793df6a2a8d471ef9550ea6a8d72aa8353546ba553f827e4a0a817c987052240baa9ec16702d63d3a90ec987243a2724821553b82ea05dc7a75539a1e2306aa9bc6570ca63d52a9acf5526fe1b54453553391b24332a98d26b13564a4aa35c6db28d54a169458a2f250954be211813d1ef154b649894a5922a5292a95c97f014e47b2a94ce7b1ea5549e4c0929f1442457aa92d26113ba41aaa91c98b085205c48665521981a095c607551f931a17fc499922eaa3b17fc4c2551b8a361f52a8cc98704ee4ad2a8bd37f10aa434aa8acf750b2e084aa89c117022a4552a88c9870bfe261c88286a3144e19faa87c85526fe21e2a86cf550da2430aa85c98702da0a3c90e5509a2423662a83c6c91ea954164c38291014a487aa81d18f29a62eac7e4550188320584a7fd253140e493aa7ec28124dd53ee38394f9906a206aa7bc07700f244b2a7ac97d24da26d493554f389b213347e354f1931610640ae9250a9df01c411f8212a9db25f401983af224953ae0a091b8a9d3261c905922d0a8e41e2a73d1dd198e32ac65954e5977a52142f08980a9c741f497390ab29a153869508a292391537e42192c1073202b49a454dda1a61b7c85488d71141536e37c86fd1ea1467e059827709224ad2a67c39928020bc49e954d9908620d485b4fc3a9a63f0ca6c8ba929ae533c8cf54d99f12467aa6bd485172953566b6885b1add534e5ad8f7516b9463e8c7897ca8ab51544be54d19bee3fa2a67cfdb25d9425e4c380a5052a425a725ce4b1c924a4aa66c0b32839532e4be93a928c5532659c8111166d531e01e883b12fd53161d2839a9d973b2c7548f50a98725fca60c5450a923d42789cf1d1e261f4aa34c81f28d14fbe9f78984a97f00fca5e4f119e323c443ed54bd805249a2a5dcea91d4e485278fd21b1d6e48529c9cf5527261b1c78f8732a7e7261428b93f2a1eb43d401b9268a973108c20754b78dbe22b2a5ac98702da52ce14a90a2a9630b3c94354af8db63d42a56c56d0ad62662a55c98704f2058482b54a989ba260c14a897ea8374054a0d8f54a94f40547aa86c70e65529642a9234a893512439954a3925e520aa2cc76728b152862918630a93f0cac7a9549d88ea116aa19c07d286541464c3828f20a1526e3e894230fb63b6c7aa54999266525e29187d0a92b2ef40e48bbea92730343228c0ea9232eac970548f9a3234b2877c985202a45dc8774fcf96223f3aa46cf8724dd3f0608d9244a31f463c7c38fc0a91740549fd54899966331aa43cbbd0bba2efa71dd2931c7649baa42cbbd03762efaa29d4531309520e80190e920561b5c28c8f54a903147c7a8547f8fca14643eb547d9af63622a3dc9890d9a25d416054799fbe3f32a3bcbe317d551d6085897ea8e70a5482b5471981a19246074f279a4a3c9c693546f82363d4a77bd2a31dee4722a36d0e31dc244b2a35c6bd253551a636690bea8cf50943e8546583c607947a7546383ae07647a7546180fe4abaa2fc6cb119a42faa2ec757146a1d62a2dc4dd0ead516626a88d327f5425e4c3827902b2415a782cef71e0a425aa2bcc710d9e31caa2acd492696352aa29c51b0fae3b9c95154518fb63b6c3e8544f8d9621f2a26c5872499512e499852323563bdc95154378c6650daa24ca150e61511e2ca88b510e14f164c286352789511626f901ca8872ce459b94418232047c7a9543fa49a3d42a1ecf55200650ee36987dca8733e144c054378c72)))) (q (q (ReplayFast.packedGroup 6 0x4012a3cd68d1b0e3f7460b8c2b1fca32cc6638cdd19e6341468c8d2d2bbe3f2c6c5931b1fc24b4c8cd932f26664cd499c8d7d1b12366c8ca90cb20fa51e485591e91f76527e8908d969ef7334c66a8f7b293d5a9e48a9566a853262ca1489d921c95a9694f8a1524755a8e347869513315a867b28f54ad3f400cb20851b20555a764a990792acd51860389460a19f217c867569b92a6561ab4cc2410476265ab4bd627245944d6669913519a95a562d4924cad2726343d0922ead23260c147816d20795a3e4bf83bd007e49a40668f9aad1b30e4b138c36a5db4bb45d58bb2a87f4d1ca1f568b891a5a2619c941cad0f165cb42c6cb2d0721c45248872ad03457448a927cacff15bc2ba8f54acfb125405990b6acf7073c1eb953eacf301dc140820b2cef278c10456758a4656f2b39d1a504e6428c0e693669cfb148c78f4e7f9cfe39f493c5671903e2094acd966f9cf64a727f8c97d1e9e4f4c7f8566d859a4a1a858c5e90bea17dc4c2898d08ea0ce424690b0acd726347f693e2a8530f4ca1454bf82c652fab34c97d075e00cc8e25667ab663dcab32c875146221e2b31c5430a8e3d42b30c1b9036a265ab2fc7d1147a1f4ab2ec843106a0e62b2dc8150dfe0e42957cf53225201d4728ce511ca639249575659892a05b413956579c6a38fc93056559a12366468e8d8b1a62580cad65057972e4b644c08bc7179252145d492e0a18f261c0598279130e431c82b5653926e48c2b28c6bd1f224a6a9d8c1cd2761593e3ce902cac9b4764696564b930e09dc89e90daa0ff1fac83f56498b2648eab23c8372c8b210c1c9564380ee082ab20d0031eaa1b5c3ed563f930e09dc05990daaa0f24549bf950f2b22164ca83563d842226e4109563b930e0304a5a5639981a094c6075637931249e44dc927aac6b11ac94a56338d4648229eec98b092a4f72978c91f25314bd697a92f1181a303c6028bf913da2fdab18c91710e558be40f878f103558b613b962b83b609ca989d15d122a56fa7eaccd30efe3352aa0cec51d76484a9dac97f276a4eca897d12f251d5156a2a95409efb3df4aa053119efa4c427f2cfe51fa93e267c48bcaa5db4bb45e65541aa824c4a7e5d5411b013f4e7e994571f9632f2b14cfd31971550e7e98cb6a16742ccaa14fbd9a863ef2afcc0c32bf1589e143897ca98756844c380b520ae0a54a6155f39d3a57ca9acce2326b158964be810b2b6649aab11c98d03ba5562b10c49504ee02cc0b693b0a6d310649b4551d852a5472a5fc0a3297d53f64be84d109a653f44c0546b8df251aaa80d501131554be0b4952ea94b52944c6552daa5a2632a25d44b13094f2642b93c8a78712449e150dfa1be262a9ddd3bb13154d769ae8986a6871e749a1534d8be614249a653a582ae4e929b7d36f130d4df642b937ca69f0bbc9a7501992fa0e9480c4f739c363dcaa58c2f32961578e01e95e2aab71e64aad53a387ae4e8a942d28513115496a928982ac3f17b4282851324314efe9df8986ac3b17c42c585c32499586e2f985110a0a4d329bac78d26e93ed6ac78fb49f5b1b3c7d656198d9e25d415d54e5a9ca2efa96cd2eb25b14cee99d897ca3db25fc03f91ecabdf17b4af754e1a9c22612b0bc92f24555856420897eac27246c9145611926648a2b07c3d52c1b0f5c7a7560b931a44ec9105609a2764a1ab03c915131958164c68787125e5292a58c3d52961580e6a08fbcac03249c9eb55ff8f12147c81555fd808249a29acd359296157ee3c389330fad57e60628f4eabef1e1c4c655f592fa02cc94955f3a6fe165443a55f18b1e4932af7c5092b7157b61de839aabd7072c0e28996abd302e405e8f4eabcf02dc4be50e792fe47b44d890e6abcb515498855e38146056ca5e4e4d9fa23f2487994851751575eaeb91d9131139267248e4d041d3ebe3678faeabc334b4aefd5431a7a42caaeecbbd221a2efa924d2491309394e7298e59041d39467288e55041d576e2fe85fb1ea157667818f54a8c338bc7168e2722525182aebcd2506e2349aa84ce2f1c5a510c4be54d19af235ec6c6931b263a41f4a6890ab25ce54248ca55d58d4625fa905d20b14564a3aa18d4311f79574e3a88cbeaba3334c4fe8cd4a6734ce4a6a51078e06441aae7d4f1130557364bf883b2429572e4c0925f135e495aa98d53112f957264c28bf723b641766008c169fb325f45888fd8a8275504a095113a22641744cb54619ffa5182894c23d2251571e4be8033050249caae2c33908ca116a9d4c97d074a25f405893a8ab87164c43955c1930e02cca8c55bf931a11d40e992b0ab7b261478f8ef720c940e64c285210c0a40e2addc7950f323d42adcc7990a4248628ebcc0d181e475c3258998ab6f245ca8751cd983a47345fb8c00a2b324bc8ac55b5856a0c42a49d49328e23d52a9bcc0d2a6e303a839cef7254641cc3ea55b38142028c7a755b18d1e2602ad7cd311b3235046c58fbd2b5b55046bf55ab9302057c90155a98d26231c91b55a780ee44caad2c07724f9568e4f9927cab43153c2a68f50ab3f01dcac7933ea44b488c4df9224ab3b411c3e853a382d24e8aacdc825103e49f2acccf7510e1565e41a87d0ab2b24cc484558d9d263a3cac68986ab271a8c8e45591922a2154ac45123a75e448aac7c07912f9480e4c084192405563634893af251d) (q (ReplayFast.packedGroup 6 0x261c052902eaf93331c6158fe519655f1e4f19246af8b169c45a85950c6a49dabe1d30d1a625794b019410af8308344e6820eaf7f5e6c4bf57bd83b6308abddd0f317d95ee67be95df26355c8e6179722af6f43cc7f04fd599a633547ea877b13315ed68f490aaaf6732d466357b19a3251e666e975b1a095d9e48a9766a8633474a189478af5f5cbc7b29492ae832fb4ba057ad9fca2fb4615974197ee57246009740af573464af057a998563f92bd3c06724e95e967be931aa8234c54ad69411261d46ee13a81db237552ce4c380c129655e8e801941f1eaa405451a86c5252d5e86365891528d95e7e6c988b71b295e762d495f0a69f00f4051934eaf37598c7a884df1f8d51be922811528dd5e661468f9aa2db578c8025169a2d245b2b58c285076a5ac2903c0a504ee481abcbcea71ea15e567a8934d8a3e4d32998d33123164ccc8eed1dd19555e4e237845f25595e469979332af1f1af4ac0578d9d36400c28c90bcaf171f949425225a44a25fabc4d15d2551588e0ed81cd2c462612bc3d0472cbd5e164218837238d5e0e36b90e8af03261c060942aaeff1b2c8b5551b8fca546abbec92b13315dbe512976eaef75ca42ff90db04ea261abbccee7202946ee14a91baa6831b049a0577783424acabbac51f2cbd5dce72b8f52aee3077cbae56a78f0e5a9a918c84524615dbe74f8ea32ec15db611d9164aed7080492257699d3a3a84bb057678d9644b2bb2ce9d1d421654a8757638d925c6a94dc6c10db64a6ab3dc1292cf55cbe606972f181d5d869bf88ab21a61b54bafc5a71ea95d760949282a5c7169c86953e3931a0ce49f154d39ec23d52ba8d7511ea9463e9989332ad934054b6454578eb2285c3ae54d58eda3d52726c6df2e032104981c5232e6b24e4b2f549f9b0e3624a4f52e7a5ce42aab99d7332e6a4c0a98dd735263551e6b9a973328f15cb6b9697011c9942ceb99972d2e0242cab46d7332e025cb4b4694d528ae463ca6992e31a753e66b9997351f315346b9a94d0a59b5cd49665503ae5a5c04a81530fae6a4c3a999d7332665465eb9697012d1a465a96bd7012e5a4b5a982d733260942d6b9990b4a31b5c048c65331ae025cb49984fe3ae025cb47f152d5ae025cb496a52ddae665cb4b80968d25b94b7eb8092deaa8b5c04b9695449f935c04b968fc89fa35c047e84fcfae023f3a879d72d21e54b46b96970125a14bbeb9692ee9f875cb47e18be117e941f6b9a907ca1575cd4855575bae6633cabacd72d17bd5d5eb968bdcaeab5ccc67a575384f606d492b57518daa4e5450b8758a1db43b490d574f90821374a0f574d9082137c3a9574b9eb6401280fc6df115545b68b6901f20cd4aa64c692a913d64882ba4c93b2cbd5d1e1c889c50731500e31a9402a39f47f41c7518bae5a5cccb80918b266657448e754e3ae6a4ba4a715355a8ca4d52ba2d0f117ed5d0e13181d326ce4822ba0cc1917c63f82b61d6c32e7f245403b8988ae7b163cb18573bae5a5c0496f90f329ae3f22b9cc24f132d4b6e96d8fe4ae6f4574365887aadef1b2cb7b55d1aba232fab9acddf12763782b99cce92e6633a43c58ceaae67262419e8ceaae63301c8e6572f84ae094c7a9572d97a65ca45ea572b931610649b95539930a2fe46029538ae5307744c3860103aa2612b93c0b3074e0e42b92c3a72e1d5c8eb709542ae4356b46c5571f8e0a1c1c7a8571b916621ea9dcc163277145468a8971aae3b4b4c8cd571ba2523d4c03a8212ae3322ccac4571797c643c45f5905ca9df0a04a775715872e27ec1ca550b930e1254a85571396722cdc2bc857713315c461de80a707255c3e1de80a7072d5c36b80897f164653247e8570b8faa290c3e95709919a493ab83cf512b764a6ab82c347071d5c0e89491649fb33f64b80caf92bce2beab5bcbed18025adab7fd54319955bf61d280a707295bee2f885f31ea15be642183bd281e4182b7bc989103e438ab7acf591ea15bce29187dcade3106492756ef82da4ec2b76d58f00ee4a2ab75c4912c7d5ba64538a3911515b9e7ba8872adcb05a40b89004adc70edc1cf83929f1f261c13a898703b63e3ab67c97d02165b3ab2acfe5182e30aa7f3c63d24ed48760e6921ca1675a3485994d328ae463c9718d3e9fcb5a347f24f99ad1a4bd46038f9918364be461793011fce42d4aa1930719965794670931519ea5954987519bad1a466ab70d68d1fcd4bdeb4692f6adbf5a347cc518bad1a462a998d68d2661473eb4691ceadbb457491556dba21e48f2b6cc3af1311531e89f8041298e1d5ab6bc0b312f94c6e6c38fcb1b164c6c98791211b315b5605f803d24d15b4e22e84612cc15b462309294ad9f25f4016933ca2131c0c88455958f2e5652b66c229044a3de2b65c27527615b2680e94a92729504e42091f8a60732cc666918125f633d49818d09260e3474af28d31262a580ca09930ead8f26344a98797245d51de60d91cd23b651dab62cee10f661eb4aae56c3a2ba245c10556c1a01211d445156bf92721484b2f56ad931610640b09252aa17261ca8589c120a15abeb578a492d595af65de85e5177d5aee36987e121b95ae6669877119a95ade8788c16ad6b233443855d9a832576491d56b38fca3b543ec56b188c64a52b57c7b70f6621c2b56c7b70f6621cab55c8a11492228ab54ce251c3e) (ReplayFast.packedGroup 6 0x5f8c5f58c07239a5f9caa18ccb19c25d54c6c8bf92e2e5ea46598cc72fba617421181d323b24c24c3493e319f6341468f8d311a22074c6d08dcd27c635e467d948eb1bb262c4c1842908462364c6c8984b0d34df437d891512a65a747489868a91f4c44682948f2821636e6968fbcb1b31bec41a86df127261c43ae85a70ece40548019822a4af04a40ce9256b01b0294c0658d3924e1bec40f86cb106a1b7c9f898d2b1af230c457887ab1ab0bb4b95521d930e0a3c90e569f8df620d436f969f0ece1d72c69d8710eba169c80a58d182524b22c58c15d24a65cacc5855ed814e57b2c67c98702c2431ac66c8432c5d632eb148ccaa56700b495958c983a60f7c89d98c7a00a6112c62c1eb257d630e4c38161218d5b4614496d0a7e31f949f858c19eb244eac5fc98702c25baac5ed0a91332230c43b565392a220f4b29587788c661da856ca1b215962ee4c380b31f1d62e69c695791ea162de4979009211562d68fe95ecb167233420c887b10e63bfcaae58b1919a1ccac57c8572f1d59ee0af967ab0375794c0d581da16a5d64c0e58ad8b1e5992c55cf51271a163c43958a983d24032c53c1eb2019555eaab8f52b14b153c2a695a1271a628e3609580b14317a4a018614aa6b1624926569f92725da4b4f4fcda2ba2454910501f925e407a7efcfdf1f995dbebb79534b13f57e4b6557d592fe210429186a30fba400ca0397d4b13b254c38387051fc956564a989152b29626e7818870b1335724bd45897967259fc59b589592fe148c42094bb2f35624e51a951ab1234f8c504908ab11f2824910588d85ca57b2996d32d26460f22c06c27902b26032c37c46130dd622e7e792e0b113332cc43cce12eb162166889334b1070ce4c40c3a12e8d61fe802900aa1170ce4845587da6fe52da8b6c0a722da0e42c3dc033074e49bac3cc46500ee083ac3bc45f2aa961d6bee975b2d724cbca9b971cb0e73ef47be53d5891a262a936d27124da4cf4ac793d4b0e324e436f96aaafe32f8c5f58fdd2fe161be4be835106aa1174aaa9530b0db347c698586ba8ba3ad49fd5869ab426132c33d19923965f72c32cf631ff9618e5f192d52e3a5d14aa25861874a4792c2fd16928ad56fe23295bea60b1f943ec57399d5e576a8c2cc0d181e4614b9c4fd39b2622dc6ca57df9a0a5f7aba1d5e72e525d0ab47c0b105ee5a3ab33ce211c46599ab28c7011d325942b75c98703b65baa97bd2f71fa55b7eb6f8fd2a5f34bdc97c4fd7adbe4be283ed07d1fad3f7e83e8fdeaeab5d54982585daeaa342abacd7551a113e267c49758a5db4bb4bac56e198625b82babcbc92ead5a763cb969cac6758cc4c35615903e210c415839512fa029cb0a57e1839e5f82bb3d7671311470e8e18986a537215c94d57a1af4226229a0c78526815e4ebc9898caea75d4c4c05737919a5cdac2dc419119a1b2c84055f39d4257ca9acce1f26b1502674b8e99281158860e69620b0b3589c34d585790b60f8abcec8592f39553637e954caa5f54bc4c1519b8bf621642d493989f4f44fc7d34fab9eea3eaa7d9c6e11f653ee67ba8fb8b0236044ba056b7ad6e5d0292dc02d021606dc01c925aa5a74b4c8cd5855874a4f52c29cf7f1145614619c96fcb09f5d34bca584d903e53e2bccc97f2aaa5e644cb552b92fe5554a9557cb985e30acb7097cab0971194b3c58498b52564ac23c1e100d6082ac22c06b257d601659c8b37300a510ac21d15d23c9610619c83a52801564e4c285232b25528649c85a9294160fe45a85a52dd160f61659286b077589c13c928eb0734024b2f583780de4512c1ac4db28b960ce3518f1eb06326040ab9350a7f314849fc57018dbe5c02bd3c07b2f4d4c6e6e6931aad970564b655545aa8a466abefcd311a325f7ab92c2e5074e5c945019710b05f332c670582d98465ea2bc3d0092f0d6046c0896b6a637347c69896031efa4c6caef8d2d3057344468c5815a0064dfcc0a8f549fcb41e4b534fa386723e8a96bd2d71fc960a69bf88aaa43b261c13a921cb04f169c80158259d5a3d42c11c51b0fb960861d28ff3280155b649c9403200655b2c0fcf03114560769838d1d2bca34c4c0dd6032823361c6bc912128216066a12965eb02f43cc7ee578d9d425e32969cfe321e24b4abdccd051a3e4cdc6988d2d2c065ee28f4d19523d1605636b86c9252d523ea478fbc9fb73f6cbab5057a0ae5d5abadccdf2eb5604e7fe90e6b023601c60b580f874e0c42855cb231f9d5f6e59c8b372fb6510a8f4d0cb1f7641f48f48fd721563fa2c06c29504e558ceb319632b0171b143b08730b0134e1c9e28f54b00f476c5fc57f9aff2466ac02cf652cfd600e92f98019eea21cabffceb50ea94e469c8916eaffb0a6c91155359d4a3a7c7519534a3871a8c8e157fb9f96362abfcd7b725a55e762f5979ca9ab334c66a96b929a95f4e5cb898113062eaca4297d2aac35584bad57f7998e5f72aead7f3014e5752bfad46304e55fceaf380b324115fc6ba090f1182d5fbeaf3826524115fb67b18f52afd7094c93257e9805a497abf3cc2f2dc15f966c988b71b295f8e5e39756afc304a4a9f57dfac0634b4ad695df29a15f7666e975aafb73d8cb3f57d98242486abebcfa126fd5f5626e8754afa74b8487957d183be07847a757cf85164912be6cc2b2f97550c7f29732a05f))) (q (ReplayFast.packedGroup 6 0x559c3048607220e1cacc5784d11fc9501e17a848d0852501c22496e52199501e24682f50f0e1b3c8e38843077a25fca03848d05ea471c1de897f10861e1c36781d331ce23d4478894f129223aca3f98ed1cea0f7c21c93d32b125004c6b937f1162232c183882b23c2615426a8fa120b253dc39491b31eea3e34aba8ec731dd63b6c7388eb1292253c47888f5091a0bd48e396210852123417a9241077a233482c858d0f0e25fc421947f0d9e43347c298d7220263b4a2c5407930a24cc2ff85230d463bdca3f903b2b7a3d54af384d5280e5004183882b11961ca2c77c6a104863d9ac76d5ff0a864dbc8d958eb837a070c7a958e785ea12348e398e7077a1e1c4bf8843125e51fc367891510aa5a9c46586090c0e516488058e9a7a6401aa2cc48d05ea10a4920830929b65162880d64126fe4402c73c1d3091a0bd48e383bd12fe210c3c386cf10b639d41ef8439087e4f4c9e09591125e559c46594012b1651fc82c9507060e20ac8f08f7509aa53dc3ef87292aea082c75d8ec7246e0a049da866f2a4d524e431946aa3db25fc08491ecad734a3c50e922ca5fb32fc98092fd19a63354b5c8ccb0eda550ca499753982e5b82a96c4971315619e7f08fd92fa56396c729867091a262a9eac8ab144a229ac33d8670f0e2632c33d8e530ce26149ea952cb1cb63944c55849930a24e4c245889aa866222bb5d13f20b55e6612592649f33168c2c4943ea30b3a742ca98a0ae03210cb2f589592fe1a8cc4a5385a70a261292bc69f254d62ee29192a2b1cb63944c198bb24ae5c04c72878331755c064be8d390852260420c91cb084644846d08cab1af20fdc20b8347197e361c213841f13ba52145cb954725da3f0c7ec92d92fc62fc4b8091bb2e8e029c89a8c23074a1e1c8c28d1119f637348ec8f992fa62fb2b80c9851c9a25fa92bd8e53176260c2148423130a236492b83fd07ba0f7c3c198710f1224e436f85a70b525c04a6d897f23fa5c14421965f0eba146c80a52578f0e0d1c4ee8985214a494c9de922112fa118c22f82fb277a24f41a38427083e27744c0828124ae4d249e99137208e1e0c7268a3d0dbe25fc3e99877226a210cbcc89972cc2068cbb59752b1b31bec4c285e931b163964c68787130a263449898670bfe5292c71c19f1f356386a319658ae1b25f4588970cb1bf3384baa5867930a260c4c3898b092a619aa47d71d23b6618a838d0711dda46aabfed8631fc6476cb8e55cb8366572a98dc2951641619e4c0898702b252cc726897eae733c34b9c589f8d961caab9ac6cb0e69480e4c0828124053a0637d873b0e655e4665f91cb2f2150c665f91cb2602332c6709755260e5794a185869874e5d1a89ac39f07720e527bdcf7b1ec244d2befcd792eb2347498595e52fbd5ab64c590012d5960fe29187d6b1033fccc404fe98bfe48d2a96c98d0bfe54b2b25d4632c9541f683e8fe8b1a31f5c51a87d49f1f3e4cc0654c390c62194a6155afa62a34149878d1f2b5d62fe37f9252b1774f544c598bb13063684c5f8f8f12f962fe4be89811316260cc5f93d53176108c0e998d102ba487487898d5195636842148427083e521469c86cb11b20a049e18c23307e029cc6393732d12578c8b688cd082e4014415839f30b65a64c2a8fcd29ee44b47c3820f30ee61a2a18d75928613e3e4c08f8f07ea0ff41ef83dd0852109c20f94850846057469c88d927a65ddc89d9007200a078489b8cab238e0e4474083a9230a5cd4c4f98c9184660fab9ad3d32eee40148e38843208e261436f9734a6674d3c8035855924e61548f086132d5d631e0e982fd318e4d22c1fc6df23b234448e58cbf172e551c9768fc312fe2c844208e4d307e3f3c82d8bf917c65f4c96c84dd1fc24bcc5f797e32e3a3f5ca9c9717265e4c04bf397a92666550c659918130ce5d54c2e8d07260e4c6c42a91f9125e407c28c88b52c8160d63b39834aed324e4bb49761202a60d6a2e97ff9d6a1cc2c1fc6df10824d3482d84dd09be4e34a358f51307e400c81585192fa962fe4c5898331764f54c5f897cafab4054c0a58bf930a108c214898102ba2364c5f86df127261c47bf85a70b525dc4bea97ff12721b7c37f9349315e3d647a8951b202a60d4c0a57ffa6e6578c8b690052a3620ac8e3901530b6210cbff9814a4af260492b939eb09f1be437e98aa9f1f0f7c1ee8f8eb163074cae2578b924e5e2a936d55524d9603e20c980eb00f4b6cc0392d6b0d3563c938580f8066603ac61d3b924a5634e20988cd2d325b9c1094f8f930e57e47c7578b8a165e2ab4fd46d2aba438ac5dc98b130625f4c5d969f07ba0f7c9e983f507fa216c211842926fa1bec4c0815d11b2074cbbb913b319240147ac913712fe4754bc686df31ba5d34c1f8f50ad3f216c214842311b25a7c4c258bb92fa262c4c193d5130262ecc6998c3124e10a49be86fb103e1b2c46c88350dbe61a49f8875d279662c43b39015227e0e0c1be838b278e4dfc95596c1201216943e8984f208e5ff44bf58d990761a8c9c398dcaeef260401497772979637680a98dd272962c60ae925331622334a239014b1bb137480e58d3931623644c18429084662ecc698984b17725f44c589830852472c2118cbf1302521446c93d5172e551c9768fc317c662ec5f792f531ba4f0cc6a8c2319563f5c9808fd925b2) (q (ReplayFast.packedGroup 6 0x501ac90d491316b535cbf158ed9b424652a34d19b0a9a441ca34540785ea3b344bf94071cea0f7cc7683d3008610a4c5a588da0124f02c5ac3bd316a39e41a782ff1f5a623418d591f874e62d2c76c97d280e0f4c766897f281a207c73a88cb00861b3c21483bd1cf23ebc16291931f6263b437d8732b23b443c8af5407a80e25f2950d2a1254a28ac4c2591b86361bec3b48732abff11bc8aa581383c244daa34c78323366292a03cecd12fe5034c739407214a010c367842905ea0ef4af698fd1cf220941d38e810d9e4024a34883521cd44262a7854d3171439e3c1897f014e1f6cb2f87e5208e488c87391a505363ff44c28f6322122054aae54698f0625fc0538817101e51a43ed965f2006411c7b19812a81b0bd4a06502bb232400c7ab902b2bfe14649bf981522de16347a887372b0164662c988b510ed62367d89183a3060b5a766cecd12f9644e1dd83929dbb55347fc4ecd9c9a3b32c82c5231e3e24e4a3f906526fe164c438915d1f9a4aa4b9495bcb22f3abc3954ecd9af23b3417a848d23b2344469c94071b9a26145fc90f103a6588461199171956641442d8e7507a60f7c6c393d32242610467d961905924c9476e84372dca4014020936b172a551c9768fc325e63f5cc89892717c63eac5f79711180a2c8460d8fcf2fce5244aa197172f523684b99591385ea33ecb719121119632acb108c231af2476469c86cf08525a1c4398fab1f1a5c441c9824116420eec7e793b69dbb645cc828e751d9a12341ef93d3308233ec17a96e307a644846c3885b19562614b108c2303a62fe46bc91d91a2234e4a038dcd0d9e10a48e391cf2802210c1dd8b2107563f3c76e8a1d0d421a9cc89954122ba249c9e0846f276d644e5908fcf19f60f4c8908d8710b6232c65596211846074c6bc91d91a22123417a8dcd08526154c8983ab1196570c8f0988d20061f3cc8c4edd9d9a0bd4246990507be39d48e78b211f9e4f4ca0083ab238e0eec4219917308233ecb7183d32242361c42d8cab130a588461181d317f235e48ec8d111a72501c6e686cf08523b749d9915d124e4f0423793b69dbb3b3417a848d320a0f7c73a91cf16423f3c9e994010756471c1dd9917308233ecb7183d32242361c42d88cb19562614b108c2303a62fe46bc91d91a2234e4a038dcd08526154c8988cb0d9e5c64ae1946d1eaa13548405541947a232c439958922d61634ac78ff91eae13447a7872b0e5249d475790472426550476e937eb2331354aa08728a7671e1446588732b1216347fc966309a21cac3948eaf2765644e8ae93c108de4eda7d5c04126d649a406880d31f554ede87892eb25da2f8c5f78c0518365f9caa18fc325e63f5c6d097332f525c5ca488b9502ba493c89c81890476447ac82c48d05ea64141a2834331ed6236c6b9589116245e446595c3290613548404e5180e23942c82d121280e26140e98ecd091a641467d9917119632acb108c2321e22fe46bc82f523b2344469c8dcd0852471c8068fcd077a361cb438b2117c63f3c97792eb25e64bb47eb8bef180a306cbf39543321f3684866973302ba643cbd459179d9a0bd424698f1322e10a4c465917891a39d4c74c3df31d162361849240af9b5c5cbe64ecd9d9a39d41ef93d3311a207cc8b93b71d9a1e0cbc68837311a232c42d848d0d9e644c40a946926fe56248b793c10b264024a4159138f0620dc40f854b0df6206a9dbce4d1309645e46582f50d9e5b94802804124d24b3c840588d9d9a0f7c73a93d310b6123417a86cf074e63c489d900503c201ac93a839b208e210c85e89390dbe597a85ec2f5091a0e9c1cd81e100d649d48238783217a1f7c3f087e32f1a62344218f590a962614c8b86a10d4e4edc2c685931eaa644cc8c881b2b0219a4c8d59179e3e4dfcac493c12012645ac8dd4f31ea164662c6971eb22720843d59912a76f4edc46493b7124221cac8bc6df2cbd3b3641b8ecd0a46123417a94070d9e10a4c8b854b106e3b34291848d05ea501c21483a7219a5b9485295ed20123e043a6965eb22f207c46590cd2dca42948048e812cbd3b3641b8783091a0bd42a594070d9e10a44c281d32c42641476682f5091a10a418492409d9b207c86692412dca3e1446690a5255240248ae947f225a438c3f187df2d5e16342c9955d2c82205488384d51d9a1ca49df928f0efa1a9cb5159158a3e1f42884d3bf2212206ac89d0a92b11644673d9128b21f5c5c5ca9490af9752445f795392e2e5f2a7c8ca3f0f223e4488391a6afaf22bc45897d6b21b625ca814fab9cca3eac105590ba27e010c90a56f182ba5bc2c84d62724dd641e49398aab20b0d4c1a59220b207261423a8141231164063d5900331ff164c4385367ae52074c9b393bea0bb2fac82e97a8a35310648d456b1882a5ac2a48d2d929225d5a7c0c6a31f01639e24780a531cd39e673b8e79063563f64679240ab2b17fc9a39594b1f71694a2658f99f0a4332c7bc4292a4663cc8665407a80e25f28e7c3bd239d63d67508ea50b26576443858f382d23d3ac78c04126ed51669d19004b1db010c1de87690635639e0b682952c59501ea03848d0f0e232cc73885b1cea11241ef905927a6163448a89530d9e62bcab38307311a182441a897f220e152cb1758e7a80e0bd424687870d9e10a49208309315f232c48a881f12a6) (ReplayFast.packedGroup 6 0x41943f1865f0b2648ec2ed8f089f5b3eb44bf83bd05ea54b4b4383dd07be47f48e783932dca401446596d531de25f2b43c2f52a5a5a1c1a1834531ed63be967897f2e4a0eac3659080ae4724e4a8d56879f5a25fca96940d12f95f2e46692409f5b25f47d688eb11ee23c447a894f12920bd4a9697cb07ba0f7c224843908964f4c8e398a72802210c1d591e128fe232cb4386cb20b25c8c3f187df2f065624c6b8f951f1a443c85496a331dd5f2ebe58fad11d623dc47888f5129e252417a952d326210a4c7c93dd248243349b792bd2a5a3eb4be588eb11ee23c447a99310cb60bd421490cd2dca471c421947f2a460c4c943552385ea10a486696e5238e210ca06816924822334a9198f727a65f4489b90471e3e440295ec2f52dca471c421947f02d2057446692bd27a6509487487e30fbe59042c9991ca57b4af4a0051018d964402be5cfad11d623dc47a894f129254b4af386770cc25f2c2248439089650048f083ab0fca232c82c96870d964af47ba94f72af55f2ea9695e70cc219dc7d688eb11ee23c447a894f12920bd42149241219a23340ae96e523e65004421947f257b478436587e30fc264742c995d910f93eb67d6897caf074dfc848916f2782164c80490032f063d527d6cfad07be0f74a9693d3314e54b47d683dd07be4f4cc208cfb23b234441e991211af2361c42d8dcd1a720bd42148cab11961b2c6d092bd068e5b94802804124d24dac9678b952a8e4bb47e18e4d130a2fe4878962125e6308c7eb97cb276645bc439923d1e6e43f42f085e520563d04aa052bd9f5a368442d88cb07a61b2cc8c8cab2a5a0f741ef93d3308233ec17a96e323b234448908d791b0e373469c84291fb250348e3940125d6210c1dd83ab25da3f0cb9190f12c42308cc8b98551c9a2f8c5fc8bef25e64edc6028fd723c253dc60d90032fce13547ca95430e525ccc75d97a924225c5c8239491257a2e54a13913a9f57249cb4358a785ea63c48035541906642a29d9d54725da3f0c9798fd71a72165c5f18bef180a306cbf395432e665ea4b8b8fd929215f2e5fc89852a8e4bb43488be31fb25f2ac8bc1d30d9632ac67d91211af2645c5fc93b727662874aa053b783a64764688915d124e4f0423793b6b22f1e1436588cb0d46466c2918ff92cc652ecc8b8f80ae4739344c24fad9f5a25f2a89c9852bb6564a7d6c2f52a5a3eb41a1834531ed3eb67d6952d326245568529009074e0bd41c880ad238e0eec1db96b131e210a492090cd31ee10440b49287059660648238523130a074cbc9969922aa4dc48b2903504fa0664922811b2a263d4a7d6c97d08520bd4a968fad2dca43327d6c6cb1af24764688842905ea54b47d68cab2e46373469c8fd9281a471c85292eb108640249768fc3314e1b2ca9686a30a46466c7d59904b14f26145fc90f12552588423a92f308ca308c6c38cfb1fae43948908be317de301460d97e72a86643a9acd359314e63ca848d37f10f25d8c848572392fa54b41a38e4d130a4aa423190a508e6074cbc9972320120bd4c988429074e63c48e38391076e02b492090cd31ee10448aa8169250e5a649b8827d30320b2c823976d28df40d40cc946eb033471c803884330324f4a736ce6d24cd5c8e1a3952d214a47646888d791fb24bac9768fc31b9a34e417a842919565c8ca9693d9068e42944be85230d460bd4a968429219a05a436590090f0a63f41a39931238e210cb2f942531e64f4cc099401045a0eac76e95db0ce213447c597390e555c8e365898517f24f7486690f1255211d49798c2302ba11946c38fd7172a33ec89090e52922643c5f895392e453b76ac98eef1db94f661a3952d214a10a417a8dcd27b2466c76e53d9930a2fe4954847508ca4f646c38cfb12fa503465590f117c64bbc9798b211f9e4bac9768bef180a306c97c912123b23444a968d791a72588461197e72a86643ab43c8cb2d0d64de40f88cb234e62e2728d1291ca23d4a908d213143a4842c9ac8cb0b1a217c82c5611931a17fcb085407a2520474b4c5931b262501c8ac593383823d4ac98d407131a28b4b024f2ba1d222944508f2b2365583673a960caedb0a2cbb65237905248dac97c54b106e64bac8ec7df20061354c8e592fa20e58bab09c98d0bea584ac96c1bf037a265aa3dd5df2f6234b28c1d18328f564aeaa6949320f159deb3b9574b2534f4c1cb5159931a1e1c8ac52379292244491b51a78e06469ac93c9972d3209f410752b988f20a7495c4e679cce0822c92c84332363eae8169662b237210c1de95bca1cb63f449385972d053ec62fa96a6ac330a6c81e55ef8a9a57bab20d419247659047818f010bb646cc8c9d299133139e62a58e789f5b23349204e798bd21a8c9c457959ff25e52c79c17131e54c967bf8f789d9b0c1c18594f49ce709541288f52a80f0bd424694071ce60d2c2148ecd12fe010c9928e791f5a0b148c99619068a5b947d894072dca43927d8cfb106360c0c18096d52276103a992cecd077a25fab0cc48d2c31640e4c2829b320558664be9407069639ccb0c82c52326232c766897f00861b3c2149325103e646c4be932506f6501ac8dce7932363ec41e9834531ed4c96a03834b1ce65864164932511963b344bf9711068a029cc7b96e5068a0d1c1ef8447086e44ecc2a8faab247077c9d25407891a))))) (q (q (q (ReplayFast.packedGroup 6 0x42f2c98d0e731e212347d6993128ce3d647478e970a3e3f949b398f71c4a0d0cc0c90092149519e2468fad28ce4d9cc9a992ea8cf1234873946721ce10a47d6848d31f25d0cc5386cb21ca232cb589931068650948e38843076e0eec9818985248245542088855204e5a64439904724923e32a33d33f1c4263da924c4332491629e2468fcd2dca46d2ba1c48d03be5d0cc53533f891a4f4cc5359379e3e4192b57c3df31ed439e873897ca59f04dc7a950e7a1ce3eb48ac584380fa4922b28d661237142ee894832d2d31439e24690e6a8d305749ab81b0b15f52fc7a750e79196439c40f86cb234e3eb43c198af10b651a4c57885b21ce232c40f86cb234e42ec36f9651308663240b896d5259e4202c21c8cb103e1b2c8d3898523363d4441a96bea177439c3c1881f1f5a25fc2a588370df6206aa34c98d122a64d4913860920f2441c9a158af9f5a456421498f921ce1e0c40f88cb0d963eb4c57936712fe010c1de80a70dbe639c86696e52bda5314852900928d226140e990bb05364aa47e680cb019e4894c2190e3043a5454b5754698f06207c46586cb28d2466cc9b96bf0bfa148490c880b251e5c2cb5785cb313d4d9e3c1881f11961b2c7d699310852152c41b881b27ba43349b396e51f9a4f8c955933f21c64024b5794670b1a441a873cfad21ce456291bc695246d439e46586cb21ce0f741ef93d31d020ef4a0691fb2dca4014b6a92cf21013a0687383dd07be4f4cc208cfb07a6361c42d912123b2344469c88cb0d9632ac6bc8b211f9e4bac9768fc31b423a044c28bf92c4243c461192f31fae5b8c22490051b9a509c5ca949127662fc4a9c88732fce249cbe656e3a1ce3a044c296211846074c5fc8b2112fe0f741ef93d32dc661041e98d870d96232c42d9919224234e47d68429238e500442183bb07520eacc2a8b211f9e25fc3c38dcd322d6156c2a93b71b9a245482c95912d4e4b14bd0843929ee42447ba87df041655d426a8281246e1ca47638ebb22be19bc9da53b7995643c47e792eb25da2f8c5f78c0518365f9caa18fc325e63f5c0e98da119f60f4c6c3885b23b234443658d79276e5ccca7b97a92e2e2e540ae828131a6493a740ce4d12fd439e21490e7281a5b9486650e78852439cb7290cca1cf1b2c65590e7130a5884611842921ca2c847e78bf903a625fc89091d91a2235e47d68e81195643c436590e517c64bac9768bef180a306cbf3954325de4bd47eb81d3224247646888d391af21e1c8d88dcd27c6361c67d990e9d033a04c9596a6af0f411c93a4e81a1e22f8c97592ed17de301460d97e72a864bbc97a8fd71a7237349f1900d19f6361cc8750e79c9a25fac60d3d307216436a4396bd1ea95aceb5987e522613ffe2c988b522dd5c5e5888fcf29225c5cb5b85971ffe6432c11c9392006608cc0a4f919f225a7aa79c69f236562363c1891d0fc65bdac8fc29b23ed628e42b98a2a8cf3d6428f946731ed59deb139676af072ce42bb8b369e131eac3d894489f5b3eb44c68a2d2c0955763658915313e557426893472b853eb617a8fad102a201478483df2f065b941c390051196010493492cf313e63c44be578392fa232c78483df07ba4f4c42d8fad10222014406881505ea54b4bc183bd323e1b7ca6293e70d966464801969f21ba1f6cc468984af073eb440a88111e12216cc5188052a5a25fcbc68e4d130a5e0c9f394f331e263049d754f39e123eb440a880527ce63c489d8f5908520bd4a9696f112fe0f7c1ee93d310b6203450f94f3302642f482386c11e3e3d4432d858d28313c264be8fad05ea54b44a98a1f102a2034402881108525f2c9ee90cd1e12439cc7b96e52bda0e9c05386cb1d024294bc39812a1cf0bd4b7295ed074e0ef4021993105ea4a1c16594250d9642fc36591a7214a4024b2f90e72906147cc7f591d8fc66472c7fd38d32313c264bf8fad05ea54b421490cd2dca05a40ae92412f9663e44088805101a205450f89511296254cc988f0925524574bc698ff2c820dfc9e98f5d284a48ecb7282f5326205a49e992870596509420883a725523a2c8ae96270d1e42940e9900908e643a4b4387df0fce0c7c7b490a9018e501ca8a86cb2d6948ee91d94f3283216347a890a50a3e60e291dd23b20124292b20c4291f5a205440288112a5a0bd4c7c97cb219a05744a996e5101a3c249549931248225fcbc698ff074e457450f839b076e0eecb209029085254b4920841125523a2c4bf90cd3262589c32d90a503a6117cb4c9009132e4dc4a3798f7302601ac82397d9235d40a6814841125523a2cb435029b1ee3d64814938d29e6520c36598f4ac8354b417a8fad08524334b728815100a2044c7c97cb02ba254c4068f09255264c4920897f2f1a63fc1d3839b07760edc2088e8b22ba287c4a8894b1c9a4244a799641085254b492092a91d1664c4866935912fe1a3c32d8f1f214a074c22f9699208e40249b8981322ca63dc7bf94251e555906a0c858d214a074c22f96992012265c13e951500d653dcc7b86c1284a5dd291dd0e929061f7c2c9923b0bb25902b43d2a9214a074c22f96992012265c9b8827d28df509494382cb2cbe411c291946f22c95dd6bba8f50b1ff457436590bf08ca4dfcc7f969e9e1325fc0ae8a1f12a2252c4a9952d130a1a8c291921b1e3e429480487d72b7a) (q (ReplayFast.packedGroup 6 0x1b4a985939922e1e5cab35739919a4942810c6a520413b769338f7f21fa4f664c286a329c153de4c1815d085253da8e2c97d050200b48e25905884653c28f4c28122523944095911ea93f361c6be8d89293e366c8f455418df658ba7cbc9830852010cc8f57cdaf9a1dcc7cb55fd92fa01cc1d6811724e554f6a9e95fcab472624ad1927eb2434bac4c18bab176664827a0cbeb2a72301ca3b502b8382260a79bd6272e52096c9474f179ea253049d55811a38e25f2722c843106e0e52721ce431c8a0e3a7ccce911f3139b689f8e6ca5a33f649758bb32fc62fb4968981121e54afe1eb83d527a544467e797d29dff36648ca94e2a2cf125c2469166a20347f4c1b55ed874a57b2a91c1eb308944b6a968983130225244a78953145a262c6d08d3902ba24546bc86cb12fa5e1c37f82f505da0bf417d8cbf19561e1c89697870dfe262c4a982f512fa24544c0898302ba28b4a96952322023bfcb02512d9b0e21548909605125e635c36f91cd23ae51443ed96b52259475e365885531ae24bcb028787108621044bf92bd30a25ad4871912da02a517c80151cd8dbe476468891cb1302260c0ae8b972a8e4bb47e1948517562eccbf18bf125ea20ac4138b111fb25f4c5f68c07239a4be4980912d172e551c9768fc31302260ca428bab17665f8c5f892f51fb25f4c5f68c07239a4be498086df23b2344472691d712fe2c8ca6480a71f1e481c9688c232a86305c66597a919c232ccbaa8cc7260e5f74af2985d262a347469896032b5a362c6cc919521963f7cbda8fbb1b2e36246bd95df1a5a34646828cfb22220ce496087daa25b26145fc93552d6e308cb7097a92a8632cc8c08cc72eaa5f74983985d2bca347498a8d312c0656b46c58d99232a432c7ef97b51f76365c6c48d7b2bbe34b468c8d0519f6444419c96150fb5517e36593430f0e262c398983528be3ad426788d923d6407422483df089644ec421884127a63d644bf97151ea26144962912d0f9a46ccac792bf130a16a434f904ea8972614351944a9dff25fc42086cb11ea55ec466887310f63bfc80a88831e2d4406a968953145a262c48a897d2f0e548c3c382f505fa0bb437f86cb1302260c0ae80a710aa581436f957b119a21cc43d8f751dfe220c9bf9101202a3cac3ae92c130694406802844d2745548e95e897f108214648fc52bd8fca1e1cb02892f0dbe51443ea884330a2473ac77c8891b0d600e4c081b7005a600a8e7ced51db64a12795c82b074a5a7aabdc98b08460f4c8f556b59d3a22d4b5a95169dd325fc9bf97d709ba48328ddc98b02ba107c75fc413249d459620f924eaf0f25f448a8953145a253c4a4952d2f0e262c4c0898302ba1e1c21490cd22ca25fc42d86cb249e233443d88732c0a635c75f57878f0e25f448a89811306262c0ae89531b4228b44a789492a5a581447a88f121c21b7cbc3878728d61b2cc6b91211b0e472c65f91d91af226044c1815d1a722e5caa392ed1f8652145d58bb32fc62fc497a88cd083221cc43d976319562c447ec97d317da301c8e692f9260246ec77f86df0f0e210475f95332d56416c77484dd09be598cabd8f50a37725fc59194c9014e481c968968b2a8633ec6888ccb216a4c1c67095e52eb24c5468e8d312c0656b46c58d99232a432c7ef97b51f76365c6c48d7b2bbe34b468c8d052fba331c65990f330225ea48dd8c22af0f4dcc9e7844907ba0f7c22598c1238e4f4c1d291e51086563c82d913f26d644ecbc391f8a2cb216ca068449125e48d2abdd2c31ea93afe77f8f750f0e1b2c22483dd07be112c21c98c110560e94962985b2f4244b480191b32fae563c75f86a11ece1834abd5359a9b64d02becc50929b5610e4c2915b2252610aa37c87310f63bfc8bd502993160f5486f58398dfe1cc2b5acef310e9601e96a9806a40f5f9cb708c23240e5d02aa2cbf92a89501e42085190fb9638e0d098e2ad0f0f041dc9660adab3d3c9a496d4aebf5d7c3184e8b92fe2c8ca6492dea477150c9df56418c7e4d12bc8ccab2f2163fe47388e31155538e97494e325ce54b47ef539d93121e449ce5483875625f2c95c6db271564ce70d8fed00de49d2c1fc837307d52565de8bbf13065254c99590fa08e156c9115559931a17fcaac58d38bfe48bab63c98d125e5b1ab8bc98703b25462b99d7292a3155d60e4915ea9ef06dc01d90fcae931b7cba453b78dbe21043a952db86725a4a8c9c9310a2e18c28dbd1b7232554164c38277039a5412b34c97d00ee0a04b3457458e0a568296bcb1112fa25fc59194c930c543ce7ec92eb17665f8c97090f32fe22f8c96a92d72e8a4b6ac8bd5e7016641dac2ad63930095f36a1b87751f2d4ece465989eb2630bd4c9856e38df66132740d54d1ea149267ba9676a04f1234a0655b3ab663d3abd3d0172d2956cebe895b32f4d45562c898a0a84b219492650e59efe46aa736ce6d1ef14c968d29324a12350648484fad906e64dac98d9311f5a4562c3dc97d050261eac53c1d317ed5d0e85a9306b25f17fcb535931b26225f2c0cc8352cbd519e1f78d86ad631214b5850e78b1a21644395931b26225fc873848d269e5abca335367915e5a8ab57ce211c4a5aba85ec3a72179519e1d390bda00a57b299fc29f23cd48c649a9230b263439cc7886cb3262216c1ee83df22764f4c802933f1c9a) (ReplayFast.packedGroup 6 0x390e224844b07be0f749e990db091a216c21c95c31302468cc66934b074a5d9cac79275122a390c4a9969b0a9e26148ea881a9c87390c421844908960f7c1ee93d324ea411c8fc58cdb19a0e42ae1c6cb122a3eac46595c310e63cac0358f750722082c13b8987319b63342a79a0aa1b70f7c1ee93d3089611242468f4f1eae1e1c86d83df07ba3d3c1d3934b27a61b2c2469777074a4d2c365891528da68249a583a50d962454a3683df07ba216c4c0946f13055dde9d9872b130223349dc924f2eee260a86dda0b130e54ec13b90dab4170e444a9992b1fc9682646584d52a0d51be9dc8f4f27a652f489f8f87074e4d2c36596d5284e25fc420946f0e3e4072c66c3910736254cc665a0790860c5482d595da08e657295ec91525793e267c48bbd25da551c5cb8b9513c22efad02c985127a11eaa37d0bf28dd3cae1d38f2aa12342444c04f919f222622c8ed91d1301395e72b897cb1c302ccc7052cfa59e260ac21ce2330853c5e8838f16b00f601c87950bd85ca42f2c80c7a9320162963c198a4a5a30ef442186df20b567161e999c4a56f039495b4fc99f924b42a9ece1f2a795e9e74897a6adab63ccb6a595f9f92657ac7ad8f5130163dec7b898aa30b3a948c25a03931a0ce424692aab4031bec37f99f9071d673641a99ccac833d2cb205905b20a262aa12c60728495866b0c8982b2670784c99593fb27e260ac95c857325567fe17a898ab3fb215ccb256afad5e262ac8fd91f13055db6bb68984adc71e0cb714f819f0225fab78d6f1131546a617391a8ada30ec4b6853f98f124fe2845d08b13196246c48898cb01f0bb4c0758a9b1522632bc5d78b13116356c6a898aab7f56fc4c6578f8f0a5e3ab7bd6f7131142be4c690af255567ee4c69233148a489a85cd0b91319660e1a09982a15b261485692a6b21f4694c87523791a248dac46d88d13114846908897ea417482c4c3542785ee509ab5cd6b9130d524e3c99492b08b0744c2254bf85f252fabf7d52d2fdd4d363c4934ca583520c960540ba8163492b0bd6171319620e24682ed310543de7498e99131a24bc87b59f9891a262acfbce2b1c4e5252cface311c5a5252c4ad8951ea14d460199350b3e746943519188b06325f44c0983127423d3a828cf8724dd51964c3946520a167c68ae89172e7e55f2c26c783309967be4c69079131a2154b6359ed931643344ec9240a4b349644c059ebae5245744779220b3d31624b3259e790aa245c9eb59e59f7a34b469791d919fa4cd2cd9d9b31311678e42a9616b3c363cc87058d3b1a62632788d50f26fe24bc2c995891e223d52a4bc939292d677e7b19204b3ab67544c459dd9cea4f4acc0d7d122b66602cedc92f0fb5676637f996eb3af2634be893e2b3ab11940e999d3931201dc94e927d1cca39ec72859d1851e533405982792cb20bec17e9464b19f261c24a98ceb39f4d24b45524785ea5c3ab1ac4172c69498eb4c91392cc2498ac12ceed3049457e2f2915e9cb339647279246b39b210c42091412e29672e367929caee75dcc94959c9851e469414d94e912fd671e11e81b324c9671624684753161670e4c480772cf24a7436796e6a817349caeb940ab383122c1dd8398a0572ef45df948720566012cdfc5932a1d66f679087d2b377411c3e959b982ba2602a66c495299966de2fa8917246566d607680e0b3670ad494e59b19eea0822cd7c5ff130e12540b0977ab35b1b3c39759ab830205f49375295890e4a5295bc10901da03c407780eb256d59beb37927c9caf26241d2806d335254c493e8e572a514cee084933ab35326241d2806d253959b6159966caac72624234836d2ac5669e0dd957eb34b146c3e95575836e55d2c70c27731c1668e15a94b0b343262423283392539667e146811324894b3e87e91b900764b3accec6cf24f138de8dc8e371ef1666e99289d724c1666649c851b2cbd665ea2e8ea727f55c3e1d2970eb32b3dfc7bc5611ac222632cc9d7290bfe17d48a68984b323579ca76598fa42a04442b4598daa2a4682b81d7031309547e4c689530f2e5846b088a4b2a3d662e9a3898cb31317d4a15c917246957fe23995feabd3261c7c995e92855661e4c5816907be46d2cc2d15d1fd15826b048f4eb30701b4c625981aab22612cbfc835125e1b7c3cb94509fd326344988fe8aca71a8c46b9652b2fb165c48b8878b2f73c5478e8754a0bf570c82f887ab2f32614a1b85e9270965de6cc8d8b2b5a580ccbad82b1a6565ce0ae924eb2e345742329232b2df2334929596da2ba245c954596bb2a208247348e612a4965a60ed84651cc94ade72f9023256e3d4acb3c7ed0fea2662804d00912664aaacb2c6bf2b015bae2ff96eab2c702ccc2054258b865092925d1d919f9447e4c291291ea6447c72e924ab2c31634c5c595fa5a25ea2caec8352105656e03b897cb2b3567486059579a5e577acaac2b7062155de2fa9576b2a73d7c88151479ffa451aca8ce5d1cc65492816c8372059653e46a8998b29b1b3c4658872b297260c7a993571cc255faca4c3272d31651e02090fca5674acc7a956438502590aca2c98326ae3d4c09c957ea58f44fc3a9504b8a9e153482556318b2e58c2825d0171ea2412c963594392fa06cc9ab8ffd328301cca9858afa40262bac01c8cd300564fe0d98137237164f69f38f54b277))) (q (ReplayFast.packedGroup 6 0x125483787a110aa519433995e70cfa05848ff8989299625f41d299d11c762614b9f8931246547fe4c688550cc6579c33c867d23fe1e4c4c299c9039a09caa65c98d092a41bc3d0885528ca19ccaf3867d12fa532ca0e99d1130a24c48ff923322fa5cfccf88e651cae4d22837c98d10aa579c33e95592d962612a65c97d283a0e9417d94caa8cb19cc2a6898d0a9e405cb6354c1a2ba10d4919545b8ece516a80cc81f313d65b619c848d32d950a64c582f528515b5eb6b9018a313133426d8fc6a61f64c48d48980b03735e468f930d32ea606acbbcd051a3e4c34af2931532ee4c3acdfd9bf1ea95f1ebe39188a7570fb47bc5875afba61d43b68cd2a22f146c83f87dca12f40549bf85a7115952eeaef9885b10a34bac26d84d130e52ec059897ca97752ec84b984d106a262c88b881927563ab44c38495130e260c0b694c1130a148c90a91a5214553064c3898302da0a3c85154bbb09a262c4c38983092a0304a5a5097b09a262c4c38983092a25fc06094b4a757261c4c184950e0e20d49d584df12fe0304a5a53ab930e12547e393ab12fa2604c6794ab212e26148d2897f0a4652ea88bd84d130e1e5c41a9117131612543838e931d22206caf394c112fe52d44c15117931661347ab911705f6260c4c3897d01661254a32898512fa261c05984950dbe20d43cb9497296a25fa88bc983309a261c24a897d0166201438386df106a24bc3cb816d2e66445c4c3849512fa02cca5a511792fe137c9e59117245e41bca4b8984a3071234cc0c2f523c1613638389530a9e61343cb94fb3302460c911870712a6153cc2689890f2e53ec4be8855125e55dc03b8e931d1e262ccc09183104a1b7c41a8f571d220a049bc97290bfe63144c28f7502523fccac085ff130a25f44c4828100ee3a4c7478e91334223bccea86cf10e6471439397beab03585c8ae9581253a38ec8e2838b071a4f4c4bf8e752f36137ccf6871b11b21d7a9bcc54f29f625f41408707309a262403b88250dbe20d47ab9379245e4b6cb38848d2b363c44917854f0e0e1b7c41a8e931d1e3a44b1181d3241226148d291c3312a5754b7599589e2339947298f531c7647141c580ad12fe44ec4c184df279667b2911c9812a9a4eac4bf898309b654743cb892f0dbe20d44be897f014e6564465898910aa01dccae922306f665fc8a98f1112fa20948ae96812ce2619488156ebb2d63ff2cc0c97d1312254c3cb854f29f6209438386df106a24bc7ab8e931d1e4ebc75689831302262c0ae93cb3302262c4978797071602b41c68387222e433489d922f2c2e5ca48ae99f12e7e3ecc7a75981b302216c4be89892aee01dc8928281005a5bac42d957705025ca42ff89852b0248ac22499d4add74de491792db2276112c7328e56b30347ac42a9577224a0a040c398c52e52660491782fb091a67b2c62c07704165b0c232922aab030a044c4915d33e23fccce94fb39cea4a728c1c7070a9e44fc817898112a61e5ca7d897d309a26244128835125e3d5c7498e8f1d223f1c38d8f871316407417a83191306057401d8043312a261489280ad071a0e1c88b90cd2276662491796172e520a048ae99d2a05f17149d55505930e54144ef902e9cdf39bc8c18fb2b127146c3f289330f0e624cafd588f931a623c8b0545f93024ebc91c51cd923a22c4b32562b84ea58aaa91c98b08460f4c92a599f849a667abc3c98b2de264c44c053b993160f5c8664e43adca43828f0c3392bd9524eb13825d20ed426e46b909aad6b0bb4b784f77a27e3ddaca0c97d1ffa65047a9509b9092426aa75c983084653aaa5cc15d297151b64c48e9b1d42400c3c3928aa1b73a8c75094c9312e25faa38d0f128e2261295ec3df08960f7422493d3257a25fc86d934900d6504c93a50db8f0e436c37d946ca827411ca09546d8f0e0f7c1ee93d3122a112c224848d2d1663041c791e51086563ca369275208e47e2a36c92f28d96826442887f20b551b63c383df07ba4f4cb4586cb122a123422498c1269651b41d39a0910b6245436583d30f0e0f7c1ee93d32d16123422498c1269651b4b5a94931e9e0e3c42191e1257a390cc6b844b1302468c9dc9079297a242489f8949129e25fc3f1900323663e84bc386a10cc24832d04c8cb3412420295ece430f0e0f7c1ee93d3122a112c224848d257a548c3c392bd0df6436aa91d68b31820e3c8f288432926563c8fc90471d9249d47a88f4f326a2604af18982a57b390c3c383df07ba4f4c48a844b0892216c24686ff26923d649a08f51326a26048d192bd2d36548c4c252bd891a112c1ef83dd27a6390c9a48f5905ea1e1c37f885b05fa4d047a899351302468c1e98fe51292253c4978d3920f232fc1768cab1b421004365891531ae44846c38d79257a5ad480a9815239a517a721c78707be0f749e9891507a6112c224848d1eae44ec7219275208e5604c6289852dd63a3c74894daadd7436c20082ed05ea5bacab391f9106a585441f89832bd225248eb558192fe112422583df07ba4f4c7ab913b1c8649d4823884123f1390e7ab806b2275570e80a901c9db73b9476d9210a1b7436c1ef83dd27a61b2c21c844b0892216c24695c31302468c721958123e6210c224844b07be0f749e990db091a216c21c95c31302468cc66934b074a5d9cac79275208e47e2ac0d5811fc9) (q (ReplayFast.packedGroup 6 0x548a719c88d11061d72c81d3c73205495e4c2964124ae419a71ece3d1c665492880c2fb22024d22cf4c8b533d153466bc8d7b29a254b4966529588d60a0c1d19294b55b2454c6b5aab85da1234207594582ba38c47168e2908466512d54c98b091a6352d53c3df2eb94536140914cb54b1254b1f5aa380ee452a9cdc58f27356a864658ffeb53f660c89d4e9393023a4c74788cb09a2517a857c93b125e42baa80c98b05da5402d4ec64504862612b09c98d0f0e584ad4dc3470f0e4882d4ccda1131626340e98dcd201a5042918c8d70d4e25449184effab5a3bfa75fc41d1d7d45264c28475229154f683f937ea4a7262c24681d302ba392cc6492533482631a900c3af346d44f60ec81d7227a3d3c90080292a796a5e1949948b52b01dcd49c10b005a03828cfd19f130d62ee49998bab1c30a54c705a91874e0b94b88563b930e1254b1d5a8f9e825f9aa03c7e5280d6a36a419400ab930a6c14a95c8a08345845059040a44b44fc18c905aa58f25fcd4192c72449402e9b1900aa9e7261485686a529e56a2e7138e2f255d6a26267872cb3bf677ca055a2db45a3492d43cea73445565e36f9596af5b2154abb592387b6648abf5c1b302565faa97fc3a531814bee97d92ff2ba2332ac53cc1b314e301282bcfd920ae5f4cbd65345931610a4af452e19fb24b8287dc523108215a2b20c7650ec6590487d9344b50b24ec8525a8380860ef49125a818dfe570ad2cc93b34b155a64c181412ad169fec2495bab4fb1b1c4599a329e634d248e3525983f207d492c4f2397665f8ac16d7e703b6308aae4d5c930595eb60ed81d318465eb279ecf3d1e463cc44cc5a7b91b250e2b6ec077041e61e4b6e5a7990aa5b1ad3bc54d0a9e5d14acd5a7580da49d2781cef51e06434acc7c97d331e4a4aad3d58f2b4d54064c584952a0169ce24b849524115c1e36886bb2e0d69c66028c1ab4df22fc4608998afef32fc8e597f6b4db466c4c04f11ad7a3c42c0eccab2a866072d35c93b30116996d32898ab4572eac4c18981172e68aac0ecd79197e472c6659301303969a62ff9232b4cf4574b9f929ca7570fa49d55a6588520b9cb785a6390b623641f488aab4c3216c7bf83ed1149697e9bf93d49e9b3d342b597d6a3733dd4acc8a4b10ed49ded1f9276a6b704ec9ad81792371687e059897ca9971374a654e9f92fe3a7c26e9a1f0ea969768ae9220b4b725fc28c921b1dcb3b943e953e58f0626243cb879b27c969667bf822b2b25695e75d875c9f5b25fc35185231f59695629188372075694e41b9496b4a3261435185231ded693e08f9272b49b23642148859106a1b7cc8a938d2e3e5d32d25c8b51d423a7449788552a2e407c77995812a1d692638b945eb22b1e64c8a5a47ae9a4e32d22cff33365690e4c68475215d61fec3f898cb48304ec9cf583d856660f2a9ac5a52a6968fe0dd85dd130145f67a8910722f968f669283691a4d68ee5ca8183172d68e62c48876b46f262403b8465336568d689f88d91ef168ce43d8a2310ed68c689d885b2d8d68be46693d6a42f485c4bf5995b32a57c2c0ecce1303940d611e9034b45b659c6935a2ba90a43cad14c8d924a9689e4c285ff2b2546a61738983085246a4c7c8980b44b232c43856e99de65ba2d11ce8f1d225c7c41a8752b4430a6c0a09524a6cb24ec4979365131939ce7399a211ce6092c9815a21a60609347a95439b3da50e48665a1f9dae48347628f54b43b165ca2f5a1b891a548ad0cd37f10aa21d2c3accc72fba61d466a4eff9b164c5c77f5a17944e48f2796c7531e5a1d6ad0ac98302e200f4b0c5635876258d2d09c97f10823e029a8d35113016846be883dd2149683e1d2948cb41b518cb1f546fa6e65cac4679090a76713449d957779d1e441c8175a0b8dae1fa43ed51d58f0e557c4c4528d8a164a32c66c03d130547ce28d87e50fb9475e9c393c521de5d42c6cc98531b21a8c9e255e993164804866522b8dbe228ac32c983237226cc835502d8a4624e481656eb92fe148c41b86a30a96486a788d48729a652528cfc1db233d566e7a886d92e0d5efe4c5848d07be0bb49b951c5a40a3d7ca05597390f6562446699731301480e4c0815d2405560646688d924a94cb6996898ca0df41bc4c15379a7de4052911c93b126642ba8bed5bb33f9604680b96c6b2d301dccb4532da68e245ccfd55f5874a6502725c2fd2bc55c9e1769726ad931bfc870557b919a55eabc7c3d32b8958c64659630a7d73d949ab59d194621cc2bfac2752fe95b2e17e8ff2a0df579c837848f2d966742981c41f084e265acb1c3b9073a5c52ce8d06f0ce6579c4c2893933a2152c2a385432b266124291897d1ea2658c420930333a241bc4c286731272564c7bf816107be5dc2981d3030dba3d744be8279130a169c49c848f02c21bfc9a482fd03de3e3c139829727d626247fc978f0fba22443f296c8a7d70d140f7897d074a3dcc03693eb1c9657d49448e8526594c0ece895e720de26142a585470a8619ccc24897d10823d4436e848f2d124c0c4c459639ea21b7424782f5284e658c4c4930310866044b579004b3a3579c837848f02c225fc14a962aa9971d9c80e51ffaa46495446c88a0a8cb0f7c802506f84ea263424a906f0f422154a3286730cfa05848ff94cb131245749198931130a67444be54cb931a) (ReplayFast.packedGroup 6 0x3d947ce8981119a440c0ae9a2921fe5cee21c935700d26ae2990d58110f5615e37f82ed202a27ecbfa8eb53029648637f82ed202a27ec4c497f51d6a6052bfad3fb119a232c4be8981257a0574d1457d3a812263442a97d3131a50247ac8e2105ea368451b88d935661bfc1768bab1f123f0c4c19015203a32ac17e89fb1fe65fd426d8eb509ba3adcce8897f16462ce4a4180bb1f9e64845f892f530ae33f4990897d162201b4b9d8bed2e624be4b5b88011a725c54688906d24fe466c90389811a4a0574a988fc5256d49fe71082fd1fe644044c256b785fa3fcc17686ff32563d44b5b898d10aa43547f4886724fd5ade8808984afa7262448a97d30f0e2632be9c92f217149e64979988a4ff21a4397532185ea388437f901d09ba2eac5918fcf3242260c69389fb05da0bd451b898d05fa3fcc37f901d1d6a674426e897f30ae33f47c48fc317e24bd475b8b391646136c6d08cab12fa2c44b9d8bed2e624be499088011a723444836920722022612990d9db1319481e6e5919b13020574903981cb0af1e9c3d799daafeb4054c0a82ed202a28dc7aa8f9d22061b1c7b2937f1c420bf47f9898d10aa23644c1913f05f627ec37f97f5131a23644c1913f0dfe05b4c2b86c726fe26347ac88d9130644fc49890d52a2e3dfc7bc829512fe137c9a18f50b0af26141478f791efe24bca8b57f598465d044c0815d2fea24c486a95171efe499c9ab806930ae263437f93211f5e49fc93c915d29063fa43988ea720d9615e1f29857345256040bf817b294e520c7f857f597563e247e18fdb17e24bd44c1898102ba33f417a8da1227e0bb48e58cbf195627ec37f898517f254e4bfa92f92fce0a6c980954312fe2c8485a8ccb09be3f3cbe996b72f5233f48e58cab1966331cbee8d0519c25d646e5898d303634e49a199eeafeb263446c8f791efe24bca8b574191965124a41897d00da5a0482f5409930e260c0b681d9354a25f2719c8cb28356abe29187d2b5671bfc17a82ed202a6acc4c19aaf1c66407417d82fd13f65024ba086ff05ea0bb480a9aaf1c665024b329ab3203a5fd4cd484db1d4e3d549ca99d10d8e1b5494b87ab220651dacd4c6ff05ea4054d578e33281259948ae89fb335224544c681e1311d66a637f82f505da405480e8e33355e502436f875d1a223684b32915d1af22eac7c48fc3130644fc8e58cbf195627ec4c48cfd00de66a443b90a10dfe0bd480a901d1c666abca0486df0eba235446b889d1b4259944c1913f13f621dc46688cb130205749669a29131a4eac84e913f1ebe13744bf8b231f9e58644c294a917563e247e1992117e24bd405d8cfd1312344417a86df1eb2388417691cb197e32ac37f8917121e17fc5f191011e824be498090b51e16411cc9991e31b965b1c6118d392fce550c6658ce12fbe260c7e283710f963d4cc95994534da3d42befcd270fb641b4474919b2fbe5f4cbee97f12f9152a6a548986a14323344658d2528ee49f44c08b971fb63ad41d2837902ba52149668bf11eaa2c3c69c9a29131a372c97a8f651fb242849d589172fa64d5c5f197f12a123d04b7092f92a864c0466590b519c24c1cbac95e51a3a34c4b0195ad29a2577c6968d191a0a5f746638cb32f52601c98d8c22ae834d24b0798f32e8260bc89f952f234a260c2118f5b13f62274ac08f9f10ee3d5435f84dd29523d444bf8987323e26142fe8521239160be36f875cb42f685c91f5741a02a407426d8ea7272a5604a0d5ab39136227c3ae57f586760d14b038988b353457436799a912f942767aa9103252d6746ce8909c9e1717fc83091c90d3e659aa3bd15d131201bcd5c5415922e623ad5cd27d24fe520c3678730a8131b7ca048f750dfe0bd44c18423202a6abc719901d227e0bec3ae889d11366ae426d8eb509ba25fc591941513063d64d58898102ba586417682f5239632fc5d58f891f863f3cc908bf125ea32ac4c28bf7180a51dc97c930101763d644c182fb05fa27ec37f815d328a47147858f512c765fd42c69ab318465f4c67e97e72e8242d4aa1982f1eb23d442c7898302ba3dd46bc82ed05ea472c65f8cab0dfe261c61197a91966331cbee985d26126acc4c48cfd1a0a347ccba93112bb601bcd5a898302ba108c4fd9ab6b56b406c69c96032b5a6ad46968d111a316ad64c1815d1eb236847ba842313f63d44aed858f00de6adcd5a5415a69263cc7ad93a3323e54bc7859729130a4694a0a8f50b5730bd437f90150eba38cc7aa86c7252e6ae47aa9409202a0bf44c184230dfe0bd4d5786c72e3623344fd97191302057492a960f1eca407489f90a126ae0f5c9d581b707d64b3444d889d234a26347ba82fb05fa610ccd790470f96478c85c8986b35f66bc2f7860f0c6166be8d299af043e53bc4be59afa3924114cd795f9130d6ae6c0a8988b5631634d5857f5852a5fd2785d9fd1e164d0c43d957b13196ade9de92cd08ca5e3c10583f102f6499ad5acdcb2036534469c95deb5674d049fd95db2af65812d58d5892c1b1afc7a854099eea1bfc17a82ed202a6abc7198983203a44fc17d82fd22ba21bc436872f0e6625f47538eb529063d549ca86d5113a4a5c3d5898900ee50244c48339220649f2a04c98d22065a0494087a106763fcca048f5b2a5e3d448d2960d270240e2d57c89711261d72966c98b02ba)))) (q (q (ReplayFast.packedGroup 6 0x3d4cb4d90211ec63994487886f1eaa589c8879991283248f48d48ec11d6a1d6aba0c92f0f2e565c823854b12fe65fc2a7854d10aa1b7cba086fb32c244249d790792d2a49347cf98fb130a3dfc7aa901513060a6c26a91152add6a7e4c4954500ee21544c5848d1d62579cb4499cf074a0ce437f82ed05fa0bec7ad83df072a673423281df334249f4ae286cf1cf63a0c7439343201e64647d7966322060b144bf9a9f1f7e23b41b9971929a551b63c38f55200651b476a87d4a2e724543c388550dbe12341d382ed28ee0e4c1c8884308825aa4b2f94512d3a260c8b98f7528dd45ce176898331e6390c9c091b52d564ddc0d19172ad3b54ccc798982b13b6274c52506f9eb643448cd8f7f130a260c14d934f222a68dc7a75545931255144c0898910aa262c75895e720de3a4474c8f5b339e5a74cbf86fb22ba5cfc1d2912500523e1c7f6956f34ce1d9c80a86cf26fe68e2837d1cb19562e5caa392ed1f8626244c5898120de308c67e8da1224235e436f848d1d623444af3929f0f421e5c3ce88ed23aa3b4c8368d39339e598c65f8eab074a25fc5918b112e1a6734a649111231a5d5c80e8bed17e2260c5d587672e624bd4a42995f2fce4be4b148cb32602460466390b52eb25f7468e8d05261a3464cba95e52c0656b498b90a12eca481469695df1af636346cc9195219641f4bda8fbb1b2e3624c918d86a53f21544c58eb1125e579cabb9109339e428603b84652af95516cc88980b2b3210cc284f9b9f36210ccac557d83be55f2a47d48f2a894eae1cb8445072551de221844907213ac6758834528ee4eac37f91c71086579c850898923f2411cc0953ab9d6242844c494772bce4eac4c582ed28ee0d1494f854712fe1b7c85089891d521e1c7118e1b125e579c03597d130264514ace9047130a4b04a8d909d130a17fc826866b325d427680a86cb0e614eae1a291c7108647e48239812a53f42844c487871eb2628c94f8f51326a66a2c6ec2ed200d4a7e3c398a31fc93ac685089890f0e24bcaf39597208e0d14c0950a1a8ee24bcaf390a10dfe5a243cb81e11ee6411cacb50a1a14220d47585ab9ac724712758c6df21421e5c70d8e211fda24bcaf387d1208e604a850ce1b1c423fb4af390a1208e604a850d0a112fe660c4c28e1b1c423fb41d2898b28ee579cc2099cd0dbe553c0368f59125e593c3e991f91d6242844bf99831c3638847f683a5131651dcaf39841339a1b7c49787d30fa226142ff954f1eb216a482292a50cce3b9cbd38efd202a6acc80e9ab90eb93ac67a88eb11d523aac80e8767253e169c881846524f94a7e4c285ff208a4a9432c8ee722ee405477e8f01353a11949de97c1253d428670d8e211fda0e944c594772bce6734497854721423d6480b8e1b1c423fb41d2898b3082673436f954f03d63dcc82387d10fa647e484788ed08ca262c70d8e211fda0e94ce6806d24fa1fdcc6e50a1930a689c29185a9211d6376cf497d331b951de246898aa52f1a7ccbc539580ee55f2953c20904a64a9aab7c72f0e5a1b3cab751e7884e479ab26d3372c9966a6330912cb3df108c450511ba0ce446c3ae5207a34a0a3c9df527fb2622622c19c97f2cc660ca7a6cf4d21515dfe493977ea09f26343c3893321715fd6093813307be4a0ac89c2f50916644aaabc981056e1064aab560da1e25c72c42ccfd266e6212a5ac987014a52d2cf3c91710aa679c7aa8a312be564ee4be93d332753c3642b93411e1a51aad2bda570ea54e1e4c285e90d464e1acd6cf85207967466c988b71b295ceea428982a4eb4fa4b4f586b8ece61aa87fd1cf31a15d0637d87a332555ade4c1966102ba55fac2bc7a113196486232932f891a0f4c22d575bafba5d6cae8932eb36767dcb5e97aea403262490097d0adb35b64cd953db931647049ed5409931a1e7cb08549192fa01acc3d50aba1565242b79c9392de56a7e36f99db0fb643744c68985353e4d92a6fd48329be25f2be9d7d328120bd4d5986ff202a4074c909ab90f0e2622c90d7d3068a502417a8a3711b26acc37f82ed1306405480e913f13f66484c2b96b730ae648437f82ed325621541a28f59146e44fc80a89fb1d4e3ad47a88f5526fe3d947ce86c721aa440c4c2974103d626040ae90ff26ae01a403e927506ee49f4b40843926415adeb5b898512625cec49886ff05da0bd480e99d1290664ac1a28f59146e27ec26d84dd1ea225fc8cd898102ba01bccd6959cae773d54719941b2a2e3d947ce8981119a3dfc881815d34525cec9335ab991f623b442a898305da1bfcd5c815d130258349cc858d11025992b06cf592c1a3a9c836560d91964054719872f09b65832d5cc983068a01bc46c913f05da40544fd86ff3572260c1a2806f10aa28dc89f82ed202a1bfc0f590ff2fea3ad47aa8f651f3a1b1c88197411302388417d81b703663d4c03e927527a625f2bfac2ed202a27ec37f97f52d6d6ae64c29ab91d4e3ad49bf90d520d96ae6ce897f529062004d5c8f5f09b613744bf80bb2e2a0ee41e0906d0b52466c4c0904f068a260c8d28e5f20465b4c72b504fa09e411ccd69274b57328dc176901513f61bfc7aa941b1f3a56048818439357166b621e844b253a5604cd6559d8176567493a56b7868a388489f96b709ba44044bf56b7868a28dc176901513f61bfc7aa8e332836) (q (ReplayFast.packedGroup 6 0x6066c0c898b10aa263444a95970f361e0c4c48465091a623ac0cd8191f6a4e347ab88592e3e4cac4c288952e5222648e486a5234a4a944c188572b425eb44c58855131a225c449885b2b2e5c2c41a879b1dce3cd40f081df03b6279cbe8976702ba05cc4c091892ade4004cd1936d350e1d741f78f131e4a68447aa84931e023bf49479a17118a5a8abf8c4d1343955be4c0995b09a2232cab78e3321321a54b20576790aa26340ef81e11306262c44b889310b65d9c2469344aecf3d5c4c69a23227e3de41f8848d3421606644b889530322622b96c6cb103e1cca7dac89521fd3ede465859709aa3ae4d0b532b90aa074c4c65327906a1e643ee50ff8f32565abd6c98b0846260a853cbf72f6d630e4c5841931853f9e45a85d91fcd4e2ea6d938aa20b261c2a591049e97261c75885ff24113d164c28bf921e23d1e6009752a6b34d647a84f49929e3d247a38f451e96429cbd64fcf9f9e5d5c5d5988aa2e72e54c45573ba5b25eecb9d8b94a8d74bbca3556a79fba601c97a9a1b2d4d4beeb2f8988b32b2164cca546da8da26228c6d58b23195d666719758b0bb338cc2e575599c65d52b14d62925f56316b148cccaa87550c97d4e6faa863332b70cc192dc15ea660c97a89f133e245f757779f122fc27e1cf891f854bb69768beeb00f4bb45f84fdda5da3f0aa81d5031fb93f86a818fe0a5b3540c5f64fd99fb24b62975cfd925d53f3e7e792d8a6b74d6c4c15573919655caa4ec9fb2939537e3fe94deaadb18d4ab6593b9c4664ea805d00b13196abe4219aaeb5636ac4b324e9f9d3a3a7ac08d8111319390e5018e42af1f1234bc7559bae3e566ad08da1113193f267e498069f33180c7cc577faefe2622bfac1692fe967a642c99e89d7f3afc4c55aa5b54a261ad53c15f354d678ecf1898cb5076a0c4bf5a8b9c5a6a2ad3cda79131940d681a8984b44368844c159b7b36e2632d33c91534cd4cee99d897cab53248cad451d58f2e4752b1ac2852c695ad6b5a898a9d233a44bbb5989b3122632bd3c6032f4d60de05d9836a1db43b44bf522591b24892906d13f234a03e49065945b28a260a820d041131954d642c9534b483073cd205915906e6452a49d5e7292539de73b8e6eb40f2364d03592b8df264aac51c78531454fe62f693f8b13b411cacb55eb977a57ac5df56ef84ee123cd0f96eeaae7165c9bf86cb124e21f2cfec7010f2a67f2a7cc6fb29f14cce176848d2665494e42a8fe8b43b26043489a1cb25f0cdcb6c546ba5ea51aab53d7e72dbd51aed4796deaaef26145fc90f125e5562e7e792eaa9730f4ca5c5423930a2fe48789a70b43726145fb91db34e13b2e2f48e950b86162cbd35a9192fe2c8ca64918caa1b3e2c1c94eb39f122f8c7e18bef25e9685ed0b8980a8ef1b7cced4ea988e65a62cdcd9313371523e053897ca5ab4b54a47511d997e331cab0548b967215e459b5837867660da963c97f05364b1ab52d6a513013b3e4be934b25254eae17a97109d633ac44be59339c4264cacd4d067133223543ae549da78e5272ccdc983234a3dfcccd53bb874e0bb41c95545a0b64dcc75a88cd2101526ed2b949a9d633ac44c5954512a64eec7ad95e7339e2624c9a99a8a777551447b86610cee1b7c4c58eb1125e4eec9d587d128a23b3ca4586ff26920bd488e99fd1ea23aa4755901d0ece1d8480a99e721424262a45c6df125e551447b93ab0fa23b3ca2893bb12a6198433b88eb10aa262c2468eb12bce5a244c4948b074e0e44a3b96a92d3a3acc36093e910f65434d488ec113063b1cb959526b5236a443aa98f71305522e78686cb29b63d449f48ea929156a4675c8eb52a4e63544c14eb3acc63d444bf8eb31d566a443a953aba77655144a988f711d6262c24695e7108621044bf9851131244749d59483074e3c3436591e51d96420288ec8eb10aa2624bb186df125e1bfc17686cb27d251b480799a8a77755144a98661131612349dd8843108225fcc288989119644b29ddc98b119a55144a9848d1d62579c9dd892f2a8a23dc4c588eb13060f7c36f9451119a12340b49a29223a6764d0d9a4b2846562a9ddd9cf2692262495e93731305562ed2b8f54aa8b262caa288cd091a562c22593bd2775562e4c59545119a215436f848d1d6224bcaf3958b2a8a55dc3c388cd10aa51acb538607325e2614b31897f24a6260aabbc8cb1301562e4c483a50672673446589812b16262419c83a52bce152c3cb897f2aee01dc23299a1050254c493e8e7b2ae5562ec2099cf1eb60f7c850815f2f5a68a48368eab20b555166d088551af21b7c4c5848d1d62344449795e72a8a47643c3958b325e5a9c48a8be3130a2fe4b9486090ce6181c32e866f2ec64bbc8788c2325e6627469c98c5122a1e1c42a86df1ffe45cc36594db1e56403c43d95072006430c87f8339339963164c08b9705021b2caa396e727d25a0c97698c51f722fbc67d859d0b423014993932b18365f9c97b946d1d3651acb318fe512fe2c8c7db8f5716225c347da94c923f25cb48c697572ece210c5f697f110564b049d597a9200a0bb4cff96292cf632aca18554590aa1b7c4c5848d1d6224bc4c4954500ee6a7c2a5854d0a9e1e5ccbf883522a6565c4bf9577074a411c232974128ea41bcad0974520965c1c9e493cd25021124220844d1f8a1fd41b887ed223e) (ReplayFast.packedGroup 6 0x539ec4394e72eb14176878905cae833004d4fd0f12ca950c65f194deb3ff5934aef4f2588e211b44cb4effa66e59346998fbd26223bfaaa4c0772a9146be4be91af24e23b3c7c3989eaa135424a4a59a3b4362f8c7a0556f931610a4cf6576793160bd4b574e6f996639ba871c98d2fa26242abccf512b761b74abc510592a64412b0ac7db21d225f442188352c2a25fcb7e90e2afff0e94ce690dd28421d6c3d797fe9e6b4d24cf051c9abce0e42784d48307253bf670e936325913b7e4209496b4873a5c74c94db268551b6497946ca33332d48cc5701b232440abf6c8ed2d054cee75a872ea91f0bb41d397acac9b5934c424f37a02a5cd2bd6c48d318139f63518e7c9ccf64c4a1389809cd739ac7335473930e0294a395415a2ba505290fc9872086277c90f53438d7e4d0a797c1731305666e951999b254961a61769868a9f753248c697812fce5d4cc168c23180260345ca92d89e031234bab537b9302057420c937ab2031064d55571f931a41b4b085a23815a553ad43d88b2f6d56fe6988d1d1c73621cbac95d1198d4a86951932525415d5e4c5934921c144964be83a522496a2680a9a8922f53f667ec975717564b82864c8432192280c1c94e419c8238e4199937124c147f65d5988aa47f0bb44c55a03a2ba245c8b0574d906a526ac81c93b08ea22aa945c8b526fe400c285928ab3f32154cfc898cb41f01dcd07515f89aa457ab8cc6c72e314caeb8e94952f6d537ec0b96552f52623e87890a6a017577c8e28d2caf4749f471d9528ac2f41b4b0b5781afc6535c7e74f93874a25f2b42c82f103a206ad23d7b729ae3f8290ec15924394c1628c9304a89f232ca275609922a1e1cac3528b9312249c94553f7a6e6437c9fb88cd343a261acc3c98b0846661a8a4c1e922916066c0c898b112e224cb0486ff05ea691cb04885513165a144c3898d05f60bf47c9848d2f02260ad23c97f0a3e691ab42c98b2c1221544c693bd2d095fc64c088cb2fe15a164c5960910aa263417d82fd091a216cb4297a33032260c80589850a36262cb0482fb05fa21544c6848d1492216c365988f02ba537c4c09ab31196164c995588f931658243658855131a1234c47915d10b64aac1f8981905ea225c37f889332064e34ba6897f208e2924abd897d2b32029c9419a02ad0b675c4c45a03a26e4d22bd1d8191306402c4c2851b1316582417a88970dfe224c42a898d32064e34ba6897f08460bb417e8a4906724014b728989027a4e8cabd957f1eea04a4c3589812f4613442ee9a16a017262cb0482fb05fa21544c6848d10b611d49e3900b34064ac4c3f93a32dca26248ae8f752af65a12c81d0470a42147c4c2990312fd58264c58855131a58247218982ac136064b04898b10aa2634246885b0a42261423a90a4ac13262c42a898d091a216cb04842313055826cf6885710b258244c58855131a123442d898327ee261cad090cd02d24e3491f897f23fa2604c7e94391eae6064adf885710b258244c58855131a123442d898327ee261cad0938d23fa2604c7e9439112e226444a8893149264c43c19a87344620d4b8f84db0eba42948a9949b08ea64042c990991e0253ecd0b86950cbe3cbca7955bf93124294ceb95bf2cd65eb41f7928726da59b44c28825100a200c367900f0a363cdca4784d132b638cc71d933b2fd95eb67ab90a533ae0fbc943936d0d9e469a8fec98b10aa26347218982a47f262c42a898d091a216c91f90cd23fa5b944c151fd931621544c6848d3032216c291898508ea429291fc423130558264c58855131a123442d9609130a11d44c18e4321495826c0c96093032148c4bf923f13055826290938ca47f3d5c4c58855131a1234c0c904710b6390c86f90e126e65d1c4c08169119a520c85283ef247e4a1cb0491fd2fa244dc4be523f8d9e0c1426890809e03164c780923ea17764549c65949b2920cbc8945949b29242eaa9fd8072a714a6694c87f325f71fbc7aa5819931621544c6848d3031648623a81d332416066c0c897f10aa225c44a885b25f654fc4c4981912fe225c44a88412cbd4bee4c3898d03b64f8c42092faac5b2104b2f553fb03225fc42a8899112a216cc4895bf2e52564ac0cc98b10aa2634c0c848d2a7e58b4c0c953f131621544c6848d2f5a0d0c44b88952cbe210c8e3897caf5b262c42a898d30321234bd6885b2a7e433444b88952e02260ab16c98906725d1c1d2897cae035c0424698f32dca02ec1c7553f931621544c6848d2f5a216c17d82fd2a7e4954466962d08ea4d8cd21987eac5b262c42a898d091a216cbd6953f24aa233417682fd05ea0bec37f962d130e225c44c8895112629244c292a113063b7c4c58855131a123442d82fd05f6675a76fc9890d965f44b2f986b107e3b7c321863d1dfa4cac802834732461f544c0887112423c2276fc9890d960bd437f848d2f46400c76f9723068e3f34b0a916a9e13419c784532b931a5f449f2cfcd10e154fe4c582fd05f621544c6848d10b654fc44b88952cbe537c4c1553fb3ae2622a6fc98b05da0bec37f8855131a12340ae98f302d25b944c08f5929be4ecc9c6562d931621544c6848d018258b414a8982ac5b58b40b68982ac5b58b44be5a43b48654fc95889891eea4574b42581990aa26344c59819130e123c44a885b27ca565a7dad2e12f6d))) (q (ReplayFast.packedGroup 6 0xe9486691eb05f605ec0bc817f25923fc293bd2310a962614d3f86a30a4624e4a7c98d91046207446a9978a7b72624c17833908520bd4d62897f09be13742a596fb23824f6cb84885b24ee69ae4c293870bd21a8cd3559cbac36556c7aa958f339664628d8c17b02fe3fc293bc98906726b144bf854b24ee47042f885f322f949debb3898932720ce4d62897f0a960bd4214913f249e433442d996534fa5bec93b82f506720f749e994c507760edc214841722c243f293bc9812d2a1a442cb92071daa43f47bc8f7f273255e4add961b2ab63d549bf861124ed3d9e346869f0c663d9a99dd6692f216a6e4669522b33769f49eb940333355056a0a9a9b2676260434888cb0b2e3b548d8933b282a26042cb88cb0d223a4c76a9a9b124e6b1cc0c93590b865e728d8c98513160f4c8d8978b303255cad2ccb111fb225f4a6492d93132639c611533bb5365054365898b07a6108c96699ed2d6a233437f933b34b217a4a0a86cb1316108cb5a92cd119a0f4ccf686ff267650a40ae9a9b124e25f489f981910e64fa49a08f750b1e400cbca9459250a25fc80493591d4e4fecb0c8741272569664c2892707a646c4bc5981927ad4cee75d933ab53750544c5897d06726a6c89f9a591e6a2612d4dc9810d22232c2cb8ed51d266a6c1d2833907a667342cb88cb0d221b2c493922310e56a6ec908984a447488c493846527c66a6c9a394210a12461279ac98b07a6108c4be92cd33da0574d6182fb1e6a43f2a0ac989067250544c583d3084625f489f8f7713120ce44c5978f13120ce44c59921131625f44c48339074a4a0c4c08691339a165c74988cb1daa0f4c9119415216244fccde897f014e57f442f9890abfb262c4be898906720e94ce683d3244642c421195fd11ea217447c93471eb2148481d8e6d280605a49504e6d931642c47808e6d339d57f6c488988af1f64844c24f77ad2a4b34cf6815d3586696417d8f7713095a564c483a51302232c2cb887300ee5a52d2cc98b07a6108c4be913f259a67b40ae9ac305f63ddcd2c978e9eef43f479ac97d074a05e40bf817b1e6939b6ad091c0b37b1a8c2919a5127e63d5436386d3337a21c299ed5e730814a0ebc7847534b15e3ebc7898a9e6b4e8c7f85a599316108c1e999ed05f64b3420b841302ba488c858897d074a11b42389a5912fe029caaa953100da3cd409e9283030a061c99e5a59a27e1a8c2919a5909ba69447368f7727e63b747aa8f25036e05fc0bd8f652bfa3d4ad63c509250a1f84c505393b0d6249c89f9003250a3d447539997283645dcccdc51b33354a16284878925095166d619458a7cf249c36593e9103e1e0c9f393f127256b1617a95ecb2030574c805ac385fa4daa8aad4ad24353a9674e8ea522a96a1e4c08b95290e6a1ad60c7ff0e616afe89d934926d54e6e42c939aa48b09149225abd931a21548369278a3af261449891d6b5770bd485b58bfa27e3dfc933569baede69f446693ceac3f587c7a85a6ba7ae69f4d359a02a4435d6c682527b9b4248acc6a981c9f2737346d08989067233f44658f9334fa119493d885b11224884b4d875d305a62fc97b83093039412e74e904aabf32364a99991f269166be5d99780b2bf68b4c0e546fa19a3de417d82fd28dd4f164c289392789538e6c391211a22562c7ee980725ea3f5c98090b5260e579498a92d92e625f9cb7f98871a3a34c4b0195ad1b163664a71919d1b2e36246bd95df1a5a346468297dd198e32cc5d5995eb08719dc87b93aeae3750dc8565ab7a27e3dfca92581f9dea607a98dd38d12724c6cabc5ab591b210a43ae552f916a1694cf4977d21a560be3ca992ab2cb1c043ca9964a63716a4869546f9efe51babe4ce9d1d424f5aba0cbf92e822612d36c5a70c615f7e96c94d72f755b1e09492c89e8b562ca9f9853290a2e5496c8f44a3c754b424a9290a2c35b4cb30846f22c13cce3679548af0f5e1c4c559398bea254cc9c577d9276680ac29d7bb1e8961fe4c683d3091a61fa812c15d0dbe349ccef92050f9206dc45a9525204a614a7a1cf432ef947fe4668f0d320d3bc677885a923fd48ae17a956ea1af33f4c435093afba617283dc9810b2241ec849923d347e435c81188d9245543e636f99a9121a18e494c90f91e6666947aa4f0b923e4a62c83c6cb320d52a6d19915d339542769e99840a6db0ba49b6551ba08e5d228cad1952bbd4cfe23883c1267d4656a058d2ca9cf632ca7351819a4a0dbc6934e39996638e2bcac4df2f2948fe91f9006a2230ce423292a8ae835eecba0529faf76605aa9ec6170c321f42ccad13f0dbe137c830906d332a236480f88af2a7960a6a289828b4732fac7a3546f8dbe61c4b55936513096a1643c88b5350a430a76aceb91d6a48f2bc3c4292f0d534e26d941a9c73631471c524d919626241d28597122e01dcb4196958d9e6682cb0c98b2c1e6412cbbccfd32ed46a630e86172d5556fe6599603318a56fa8dec98b07a646f2b4dd7672689447e6e695392fce60729e6c5952cc95c1e800972ab36f263442a99b69f77347c77f57b5af6a36847dd5251a79e282c928539990b24e62842c15d2109412e75299e6ae8b687c61150c192fe01fc08490c0a0df1be49a1547588320e84ada560990aa5822bacc787121161ce68891d91a3234c46969872aff326145fc90f12ff1) (q (ReplayFast.packedGroup 6 0x472c4c4833920f625f4d35897f204e32fcc418cab17ee26148ed8b1116464baca0a8bab17665e04c038e8b29925f7cb9894fb2dfe621c7ee92f325f2300497e90b5074a5d1c17e96fd127217a469c913f02ba603461198991966331cbee8d052d363b74d25891710aa136c8f588cd3335692e0ae83a5067225fcba386ff014e409c4c28939339a1b7c2f48d39227e3b7448b8855348647acd2588cd33363a6cd2b97d3339e3d6ca17581b99fa472c4c4833920f625f4d35897f204e32fcc418cab17ee26148ed8b1116464baca0a8bab17665e04c038e8b29925f7cb9894fb2dfe621c7ee92f325f2300497e90b5074a673469c8981172a1a442cb919b1d2669646598cc72fba3414d128dcd1b42606ad12da43285d5a6e4be80a7074a0f7c89d993b01d63dcaa17d42f211d3b766e68da1303569aea0a8985175624e44be8989074a0ce4ce686df25d63f748ed8bf725e617a483d8d3919fa44fc26f84dd270e6124351852334a24dfcc0492050d8e69ac4c08b971fb6521476e92e1300e5eecd319a1b18026aa4ba992f72d353b7636f89850d4617a449c9a5121de60247ce87f11eca2624291897d074a0ce40ae8edd26ae01cc232927cb4d74e1c9bf88cb0b2e69ac48b885510f969aed359a2510b66972b4dc15d1b4234448478dcd303a49ec17a885b2d3541ee83d8427083e10a446c9207282a60bc408898912a6203437d833912fa44fc36f9a572aaa60bc4a8894b101a41eca0a92071022254c50f898912fa44fc9be86fb0dbe6ad43b288d90852695c4be9ac3349a1b7c37d897d074a42bc49583dd07be44ec88d93d33276660c7b985770d4246c2aaac97f014e660c14d955535864f8c42d96952efa60a2aaac97f2276582c857846108ba55547cd51b1a08e43b2d26c8d9349a60a283dd207305e26244a9897d227e41ec9039415305e20444a9880d12fa44fc9be8989067225f40ae9ac3236243f41c592c9036606dc89d84651cad41ee4bf9983053642ec4c086910b2e3a4cc8f907b02e244ec9f150bb92fa660c89f815d358644ec96490fca6fb26042cb88cb26fa137cb7d84dd0dbe26241d283392176216cb4a9a7d22ba680cce5893b2af25144a978f54a1770ce4857996d21766a12903d82f101a25444a588110df650549ed8985305e20449be9207282a60bc408937d12a620148e5913f23ee261436f9a52a3ef2eac67e96b5195625f44c4833912fe6b1465f8b23130a476c5888bf725d66a44bc09807343653ecb7f9887301a308cb539301216a5324a428d791b9a36841d291211b0e3a2cbdd989923ee32cc66397dd1a0a347c9868eff2f225ff45cb88cb1e66469a903c9810d22165c8cd8e9321fe3d429edc42911b226142f486df127261c4d5a9a570b4e1d94a0f93ef0d3e445a87fc9390a4243fa8d8c97d074a0574d6199ed21fa493c1ee83df236160be37d8989067250544be88350dbe64e4c1793db240e23644ee841f084e6ad4c6c9a1d1d1e3d5c26f98e32fe1687646c89dd0df620d436f9ab531b2695c4c49939305e0ce4b7d9a1d084e107c46c99390dbe0ce489f9ac32786638cc1796fb0df620d436f9ab50ec6236419c854b24624d749c7911110b644ecc818f59340662b2888c8d90dbe42bcd2688aab43b26044659a1d13021bec41a86df356a1d9446c8989327260bc19c854b2462444442d96951246247cd01911b12766454c1d5a1d92fe660c9f1885b07ba0f7cb4a96d534063e1c49d9a1d0f3260a2903d415305e262419c897d227e481c4bf95b933060a6cac68e8f1eae5fc489d815d2bf251baac6d20712fe56e414d898912fa660c89f9415305e64e4b7d958d323e41ec0b89a31222160ee35093d0b1c725fc0539983053644ecb0590af08c21174b559555356e5a1cc7158adb15a3d429c7d38f2b5242a2c6cc7630ec21b7c37d883534ae60bc4c285e9127261c4a0198d90b4e16a44bf941f2b42029c9f7869f0d4a587c7478ead2fe260ec897869321523c2c833561fab76587a83dd34913021a4446585971daa60bcb7d89890dbe20d437d8339227e3de48668f7f10b60f7489d93992d2a5b549bb95bb34063e1c49d907b28a238caac6c6df12fa44fc0ae9ac3346242bc96495f9317e5aaaadccb1125d63f744be920735222c8cbc0980725ea25fca6480a7282a4f6c65f8989327235e46e6982f1b42472c67e91211b0e26145fb9a1b23b617a4a7d8bab25ee3a2c98097df216a56e47478ead1d56136cbf8983b290a5ad4c0696cf1956308cac699df2dfe62645cb988719663f8cbfe930930ea5e447dd55b999fa472c4be941527b632fc58892eb240e6a445919781300e686c7ee92f5130a476c4bf8bf729f64bdc98090b529922eac74597df127217a4c9c982f0dbe44fc8fb89810d22232c2cb919b1daa56847a891c10a4256e499392a11f06184483196829f7734147dd51f7930a2fdc4be94c9197e26246bc8dcd1b420ce467e91211b0e2c44a429ac32d6a60346558c232dfe6264c438cb3198e5f746828d1f261a3bfcbc897fd172e466c7a884651eb2582a903c97d27b62624c1786df067244fc26f84dd0a965bec8e09277240e5bec8e090fd13120ce44be9ac3036606dc96483dd07be6afc9e984651cad481e4c0920723ee3de47bf93992b763d447ac961b26924dfc866885b34c25df4b4a52c992fa) (ReplayFast.packedGroup 6 0x34e474e8e9b29aa2c446bc8fab172e49ec7d586df0d96249c3c38fb110aa24bcd568f49225a252434691b3250a5854ba59358a4f73734a71927b19565194c34527b9a2234e493d51cda0f64734a0a897d20f65bbc9ce97ad2786308cc37913f12fa4e74d61907b2dde5eb4b4d897f067225f41d299cd1e1a1b7c365892709be4d34bca938d31563d6c2c799e92736231c7fd900326fe146485783dd22764bfcc9d86ff2cfe58b4946893510fe617a857d0af0fa547367d58980a91f3ad475d86cb085264c4cdc89813072399c91582f507ba0f7ca3293d3291e6a34b848728b0731b2c40f9838b1af1a3430a5751abe64dfc80a93d726426764ba8586f99f6521465f8d390d96249c9758fdd1af23eac5cb8fd9300e4bd4c378f0d0dbe1b2c49384df269a5e549c698ab0b1e67a49cd98d7118e4734801937f0a1614648b5870d0e32515c46b94ad217645e2c37c97f16465c3468897bb2e625f9c97b986f12fa53245888fd919f61b7c8ec91cb1a721b2c4938ea11d465e2ca36878b1b9a61a465594e2b0df61bc42d95f32fa961be0ae91d90d96249c9bf927b1b9a2154990901ea177193c946569b92fa614405399832d365b1cce757ad885264c473382f513025eb4c9889811cce6104056913b24555eb691586cb124e216c1ee83df28ca57cccb997ad20064dfc415850b2efd4e7683d9375103e5bbc365892712fa1e0c9f8939d20f6249c365881f0f064fc49bf993926ea5bbc4be913f06723eac9cd89812f2a6b0c4bf80a72176660c20f842730de582a9ced39d1fea55cc49386cb103e1e0c9f8937f26ea4b1aab9c9812fe255ca963d13f3586057441a87830dbe1bec9cd94472be65e54466885b345265bc17d838306fa4d94c4e92c6aae74e34ab956efa0f6505458892eb12fa3c345d58bb32dde33ecbff897f16463a2ca6497812fbe432c75d8eb91d6a2efc88e88352591447688e8e6734d65194813511d9f6e472c58892eb130a2eac5d99781300e5cc47ee8bf723b64bcc4be94fb25ee32fc98090b5299247648908d87301a308cc4c98cb310e4c2469c8bf7130a2c446bc8fab2bca2e5c98a97fd196a44746828d1f1a62580cad68d8b1b3246746cb8d891af6577c6968d111a31432e588897d282a26145d5907b1e1a5ffc7458b2312fe5bbc49391a9210a432c67d91cb197e2c44975898517562eccbc0980712fa5324bef97311fba2fdc8ed92f329f64bdc98090b523b25214c068c233132632cc43930927b64af46e698a4a7b7476467d91cb197e2c44975898517562eccbc0980712fa5324bef97311fba2fdc8ed92f329f64bdc98090b5301a308cc4c98cb310e4c240ae948525163734c5250cb93021a442cb919b1d266b1c7a8519da33a432cbda8fdeb14b34e44be94c919f626145d591d917ee2c446bc8fab2bca2e5cbfe8cb5223a341468f8d312c063684a08528b8dbe1b2c493878710aa4a2cbc5932134bd5ffe4c285e930925e52842d931210a26028d4c98512721b7c2f486cb124e207c3c195ef106a4a2c7fa93c51f06169c8d490d30e824e3475392c8addf261449c86df0d960ce41d299cd2dde3a7475d8eb509ba25fcd6292c931065d1c37f97ff0f4e1cc2b77d6ef314a0ce44c289390d96249c89f815d27b6216c88f95f325425f529edc9851f564f6c46698e523d55bbe7d58980a5931b7c365881f0df61cd43989ab511965ad44c053db874a0ce4ce68f0d12721b7c36589272d06511c2c790032f2a25fcc4197472c2a666437f87a735123fe2842c15d130a24e42f4913f08521d0c84292a1302962961d28339339a3c344c289390dbe1b2c493913f103e1e0caf786fb27e24dfc7d5939b13025e54c5298b902ba6b0c4bf96e31d4e252c4a8985b27b6495489d806d2b3960e675d8eb5307269943945a6bb26248ac4c05839b4ca60e4b845085930a4f14be291a5037642127dbcfb713014a864c285e90a3618dc950507b931250544be907b34d64b24b77897d13120ce483d92c9223e109c46c9a6b074a505436f90af2d566adca0a92c9131225f419c907b223e69ac26e84df13120e9419c99cd0dbe4f0c4ee88d9215e5aacb6985f51d62215484d88ab30524dfc83688f70a323bb49ae96b926be1a4ccca56d3a7c62622d5bc97f014e0a6cba39135356e0fdc0da96d32da2630498156ef93021a4446585971daa3a4c19c911f11b242bc36f83a50672673434893e31d622154c1496ef20da23dc88558c188de116a88fc3dd07be0ff497f52c9b4d641ec4c4897d227e4b240539983323e673a964c97f16224b245ca89810d22232c2cb8bab25c24bac7ee8fd9300e4bd476a9a6b20f634e44be8989074a0ce467e9415227e447c1ee83df249a523c84e98c126924f4c6e68cab080201b4cc18f731a22368487e8b212d9a4e0ca9f99df25f26074c29902b1e89447e4c08989249a4f8a964da6b227e41eca0a92eb1fba52145d58bb32fc6601c97a815d21fa06dc0d9940b12fa4f0c6119ac31a72262419c8cfd1a224b241ee83df2276523c84e93d31ee6395c65596cd08723f5c88f52c982ba43f44be898935864b2288fcda1223d69ae4c285e920f625f44c483a50672505436f99cd127269ac4bf80a7204e5bf4ba3913507821bfcc0d8edd11b26ad4c389a570ec2169c7aa93ef0a3646943e99ab70fee5b4cad24edd99fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e42842d08513165054b94897d130a1a8c73c965308520bd4bb3933d219a5c2442d83dd270e42744c4948f2c01594e73c9085130a1a8c4c594152e5225f426e84df2ca64e1c9bf98a702d23cbc0ae817127125e744c095e70a861554b31859731ba4e349c2909f0db6697cbb786332806405436388cb294e235446b961f1f39629e8429653270e26148ed92eb17562eccc5a9807282a629c7ee8bf725e6609c97b8a1709ba39e469c86a32e52148c36f8939278a4f64c049205345e39344c25a2f99fa68bc68887d31e26440cc168d1113120ce49c39729130a1a8cc04937f23b6601cc538d391fba2fdc979898b1fde698c7238f9313014cf6cdc9389267a2622b0fcf3d10f968be225891710aa24c4bb09a2f3451594e4c29085282a285c26f8e790d46262cb94897d0a46594c0ae93891302579c2a19387213e587cd5996891311594e4c59415277a4382c5ad8b51fb139e684284dd282a5ca4842898b130a39e489f9653085224e429193d91efe3de412f86a3309220dc2a598090dae525cd328f1aa92f1b1cd3e86ff292e40b47898ead1d4e6b049045a7da19a5c2442d9a7cad435a84a4a5653a10a285c26f84dd130a1a8ca0a97292ca64e1c37d852334fe24e493b93c52e9e4e14c04943b129623543f49436b4bf1d143a59a5ea10b42140e99414b05b36846e6981ca10b25fc4c5941512fa4214c168429204e0bd42239838b05b2c449758b2312fa6a44bc0980734363f7497a9415305a4bdc4bf8985210a4ccc65595431a72476c5fb94c91b42262c65f91cb2dfe637cd63988512fa50544bf9085014e262cb91897d210a262c0ae9ac7224250544bf898526662c449758b2335225e04c039a1b1fba4bd4c1692f71956550c0538d39299247645d58e8b2fbe5724baf8f0d12721b7c4c5815d08963ac49fc928b09b63d448ff8ef12f394a2e42a878725166564c11575f9b9a5d7c67d93bd2d155c8e4c493bd2d1562164c08b950d22165c465919b1d263b545d59a591966331cbee985d310a2614b9497231e1a3d42c42c98919fa614468288431a22347ccba8d19310a689498696032bbe3734bd25839adca4332bafd1cb197e32ac6598cc72fba361c6d08d792b5d6b1e4be941512fe261484280a713166b1ca0a898b07a64ef486f5ac793021a442cb88cb1d263b54d638989277a5a2ad63c0a7358e587ec0c919b26b14cce053898b2666620c1768e5b13125cacb0f5085a10a25f4baf897f131660e4cc08988a10b260434885971d265ef44c25839aebe262c0ae842930724212bafc9852ebe1a442cb962b12fa25fcaca941513125d7c4c5913f014e077c0f093bd224a6afc0c59372ac573a4cbde55c9ab92626461182632c555ef641a919b0dbe24e4add87d10a4262e2c42cd2d310a677cbc899f72f793fb64c481df1fda4802acad75f0d2226144bf898b282a25f449387832bde56544c295ef0f0620d4baf869113164da44be941512fe2614baf970713164d3caf78783124e20d42cb8691237a661c1e984231e5e5aeca9398a103c25f4428590011eba3d549fb98fd0e4a63d29b4d19b26ea3d449d78ea709b64da4c11885b05da4dcaacac8cb0df6207c36590bf313e029c9d993f122f63e1caca8ea52b1e077c0f081f524e25b54d07810f1eba387c1a191a934224ebcc7a55279d723ad4a93570793164d3c4c581df03c244ecb83575f997e2c449758b2312fa6a44bc0980734363f7497a9415305a4bdc4c291db17ee25fca648da113165ca489f8981172e415ca42815d2c52632c41a91cb31be5d7c4c48cfd310e029c89099391b9a2eacbde8cb5198e5f746828d1f261a3bfc4c2893913164384211837d2542643cd594eff9b0e3bfcb34897e9dff5e446bc8efeb21f4f14c878f82aebf32fca0a8b23162225f49759a912f02601cd0d982d20ae632c7ee92f525ee58a48e598df130252145cb898523b62fdc4bf94c91b424764baf993917563734bde8cb5198e5f74c2e930930e626044c5803308324962c39d7911a0e347c6988d1130e634646968fbd28215d7e4c5815d277a4382d63c9270b2e1a447ac9ac703be673aad4c8232b515ef67f197bd2e39609ec0398a730593aee75d8eb50e516846211933f12fa029c0fd81f5277a68448d794b908da043489c55afa16a38e498495e52b5d587e4c085970d22587c4c582ed227e4ddc1d380a730d243241a28343068e390ca3296e50dbe24e4b4e996f21ba5aac76a9826ac3f39344bf54af8a3258b2bb7d76f28061a8c2f49387270a697c28e94aeae4724e436f87890a425afcb918f830e7e6052a93c9810d22549c7c291bcaf0f262c1739786b0471b7c49c91f326fe5d8486987410b4e608a73ece7d12fd5e5ecfa9804ac1b4b84bdb960caab72eacc454f1b931610a44c085970d2226149c385e90d4624e4291919b1cf24dfcc049385236a232c42d8f1b3466184435d955b2f2e517ad31daa934c65ad2d2ad3d3286540b6add8523127240b4d2a961f28065d7a8e6ceb91d6a549ab77c42302ba06c2c80c42307a66402a67c843299d5056a0a898aa0f72204b325415a82a25f489f907b2dde473475b8ebb1d723ad459c8bbf291e136c26e8fb716224bac7ee897d35222c8cbc0980725ea2eac74597df2e6225fc65f980d18465f9c97b969b106a4b22b4ddac32d3633ec8ec897d3586) (ReplayFast.packedGroup 6 0x2eccbf893012f0252140ae9945216a601c8c38d793436502cbf393073112579468e8d312c0656b4a6895df1a5a346468297f7196662649928b971d7a58d2b43c98512724f149f79ab29d7b1b3cb1850efb4a6125c4c483a52756029c4c289390bd20ce4c289689282a596cce692d105fa0bec80e889d0ece1d848bb92a50a36679c8715989931a579c2a185472abe66229f9c97f130a684c2a195e71082148c90886a30bd24fcc877903f0eb63af42ba86d92f3654c47ad806d339d66269a39988ac6b262403b963502ba0e9405384232dfa507494e81fd040e11a49d19687269244dc82380f524cd43ee42d90cc9d87260446585970d225054351903f28323b0c33b90faaf0f0bb47215a53892e2614406951f12a62544402881112962054a0a9a53287e0bd421491e113125e2ccdc97873279694e4c2951f282a24e42f486df34a65f3480e905b1e5a1d8ca70917524ae216c86985a72b86146c94b9116a4af2614a8f94150dbe694c9e596b51c960574cf6925505f6495c36f893933fa249c36595ef23e6641ca239a88a4af675c4c457cd930a260434885971d265ef28bad01d130a1b7c796917527960f4c99f90df259a0df420984170dbe261449c85e9203a416cbe6889d24ae42b49528f6d234a411ca955a53b4a625fab8dc9850bd25c6acaac31d32a9672689f943ead2332ccbfb8d04b01b152c35193bea6772c44bfe933aa0af626482b980d18455386458888124ad570e41a86fb2b8556be65997f72b5d499e93390231efe4694a704ed58ece3b543ad53fd930213549fe4ec393021354761503d906e50faa47c5210fa152a6a548878a2eb24e42f486a30a464e1cd28917532f15b1e0f496c6a87f25fc2a58f80a9bb24ac94c4f439e865372794c97f1e5245d428c9210a52f4a5c4c24f47930a2fdc8ed8f46a79b4dfc9e69014ab6f5064adb5255919a4952992cfcf2f762eacc455917899e1cba7cec6d50ec23e72abbcfc32aed594e1ef8efcb11332ac65f91cb31116b0e5888e8ab4eb25fca648b231d16691a9c4c7150e3268caad4c94b2b515b4620b96d0b27b1b2c493970934fa511cc9e52bb8d4a419a9c8d52d2d695d8e493976326fe4e427f3c5a71fcd5a86a4396bd2d4157d67178e2d1c4e25f405395f4a39b1c8c80e532d997e632c9965561996a331cab0518fa396463ad4ecc0f353a3032913ce9b1d3a535293fc97d282a26342fa927f244e1e844c58f2f02ba05b44c086910f0e473452292bb2d7223cccce9389291b285ca4653898aaa155c9c4599d93120e94cce548d89be1b7c84787d331f6440a95dd227282a26344be927f131605744c0878713124aec1d280771e5e1a442cb81690f4225fc05397472dfa4d2446592391f0e523493580eb03ea69d295dc7971319489ea0a9278a383262c4c689170bea254c8e092272576217cad0527fa82a26342fa897d227e262c93f879f0f3a6b0c4c086910b2e4ebcb29842923aa232cc8b945f264a3a9ca1f5653aca66b0c4c08691282a263493f879d0f3e4ebc2cb948f1316245c2fa913f207a5a448d299c9241e23cc7559ab1111e50fab29dac313021a44a0a898d24fe1e743cf93af239a2e5442a897d291e262cb29955b0f3a1e7c3c38989074a1e84ba397f120da3d6c880555b9642556c4bf8a45336e25244a78b1125d63f747ec980725ea1e1c67e8d391b42344448b85f51b96137c836919b31f654fc9028f45142e21543ce879f275e1a443c389890f4217d4b938fef2bce645c9b791a50aae66527a2ccab25f25c64c0e98971e896b0ea0a898d24fe2914d6199b71292253c42a89170bea137426f8a170dbe41b42c79665115e4dfc28c906120fe3b8477398d6b58744fc4be941513166b0ca42898d24fe1e1c4c483a519fa1e84a4796531a7236846888dcb16224bac7ee897f35220a6ca0698692e8e62d465582fb300e4d5497a8bab2c3247d46118e8b1fae5eecb9897e7303a471474e9024a4ff505493c4e79931644fcb0c5279931a215493c5653931a17d4d3c544b93165ad43908711356966764c48077333a58c2996d1cb310d523e4c2948f0d4650544c689170bea137426f8a17265a512c499852327de3d54369903b20c223cc8368f191e42163c43a5253a4a62632996d48f09be2614a0a932ca91f2614a0a898d12fa25fca47965312fa25fc05394151cf1594e4c096530f42262ca8f927f014e0ef417a90b72d16125cb085653931664c4d6289889cf3263449991d5131648ac42d9988a91f2614a0a898d122e523c4be897f014e2c449759a91316a601cd0d8fdd17ee26148ed92f3282a263448b85f5290a39e469c9653074a3444499933d19fa262cb00941512fe39e44be80a72ca6262c4c2898d12660e9448b913f08464a8442a8fe920961e84a0e99cd35655806cdb88551fd21b7c5d5894f12921e8474598692cb66734bdd8cab18024be4ba9960111b26ad49ea9a570ec6425c854869f27dd58064be83a5282a262c4c68917130a21547f487a1339a029c49999b72cb625244a786df1b42372c89f92a12c023adc75c9a571ece2354caf5601aa2e169cc5f8f551eca650aa47c98110aa3fa48cd879f0f3a5fc4d5e532d931a17d4a04932ca67b50544c685f52c09594ea0a898d0bea58144c44e79930a5054a8f5085931a24c4cdb5415a82a074c842560dac1a)) (q (ReplayFast.packedGroup 6 0x261449c85e9074a0ce4c2899cd2cbe681c968875b24aa235ca70937910b6185c8694fc39a72476c5fb8bab1f864bcc6c391cb290a58246e69121197e476449392eb17665f8cc039a1b25f24c047a386df074a0ce4ce6875b288e40527a3ccfb216a3eac5cb92e12f763d1c82b988919665fdc6828d1f1b4235e4be155ef8dbe0e9419c99cd33314fc64938783103e4fc449c95ef2dc6570c2a797c5271a3c0aad7d1cb197e26148ed8bf71f864bcc5cb9547300e686c97c9301290a33ec97097bb1e8e415cad74fc78d96057436f80a7124e60641e999012d9255ec7e3875325a261ac41a98512ec65e2c3f2850b0f164b04bbf4f6f8dbe6a0449390ef130a17a44c086910b2e466c78688cb1ede3a4c7a88ff90a42142430a86392ada5afc26a883f10625b6ad40d0ef130a2624d4082f5275625fc351927f210a40f4a7e53ab85ea0e949d591e12a3d6a064c483a521de26142f48939210a505419c99cd350226241d290ef130a421419c99cd282a1b7c2f48ec302ba416c9f988d7203a1d9c3b1917726f21a7cca292a51e764e3c8ba854f0a9a4c6a8bad0ef130a4214a0a901d0ec61b7c82d88d70bd24de434f994522ee1d9c0ae89392b524e3c8ba92bb25324bc42ca97c51f063c0c3e5885b1036560438a88709e7726142f490ef210a3b0c0ae941513120ce41d299cd1e761b7c82d93f3203a1d9c8bb876311ae4de434f9945254a361c67e9a53172e551c7ed9807343652145d586a31646622cbdd8f47311232ac82b8cb32fee341468f99750ed2496ccef91cb197e476c5fb8fc325e64be498090b52612368472580a72992448469c98b52c06344417d8f7d1a323e3c6968c232bbe3f2c98b8d8b293e4ce499d9334b50325fca1f9a13270e6944af39a812d154a964c2893930322274abd92a50a364f5a79dc15d0dbe0bb4c348419279e1bec3a94ec393120e948778985210a0ce4a0a898134a64fce37f86fb2e8d694e36f99cd20b6235c4658597131226142f4901d0ec64de434f99452a921b3cb4158b5ae8e5a2419e9610a1df261487798b5130a43bc4bf86a31272694c24b83a527e60bd493f94fd131a49e4cc487a11f160e629f9c3a5130a24e42f490ef12fe6944c248523270e694c24b86df1082404c93f9a132bce19dc2a3965b357a4fcc76158b5ac6a2622c74ce6705ea4c3c1ee98e8ac6b39344bf54fd874a0ce4b4483992bce3e2a877c98534a6125c2f490ef2c0a53f417a940d1cce0d141a1946531ed53f624b89850bd243bcb02941523b2249c053893934a634e48ed8bf70dbe53f467d963517563f0c97998c319561b2c7868b1125d62eccc5a980734364be479d8d111c9a2c8ca7d93c521de2614d2985e92c0a125ca0a94fd2c6a630c5888cfb299234e4334866b2f3a4fe4a6d8da12fbd4f169e293ef26f2605479c8da134f64af46e6981cb4f769ec42190c90e8e5c14c3891e50b525f6279cc9850bd24de436f901d0eb2210c41f883111aa47ec79c4f3bb4a643bc24b89850bd25814a0a94fd2c6a630c5888f0d0d9633ec36f8927014e532449c8d390dfe0bf46d097df278a4fbc9bc9815203a1d6441f883111aa3ce479d92c12e365194b72888111224c8279cc9850e661cc479c84cf32f25c6c2909032afbf472c65f898523b62fdc5d58fc325e632ac9758bb3316a601cd0d92f9260242d478685e92c0a50548ec86690cb619b4351866b2f3a308c5918e8b27f23d44bf397df2fe240bcc449899290a2e5c896930919665ff46e697f72f225ee2c61c6df0bd25814a0a80a712720e9c176934f30d243243c5834506865194b72969d30e21d4c3aa85a733b25084c618ec71d8226042cb9a16ac6b694c8778497130a17a4b02941529fa33ec36f94c91a720f4cb1a84972f0e61a2b1ad63516223c3465589850bd25814c0c8cbf092e50548ec8bf70cd2196c33686a30cd65e746118bab16464fe4ac58bb32f02601cb539a1b2fce6224a6d93592a865fc481790b5290a2e5c896930934b23f8cbfe8dcd196661d4bc88d05266e593468f8d331f7a577ca2a8fcb1b425342b1ad3792c6a26142f4893927de4f149bc98150d961bfcb43945d107e20c446a889d2e36231c41490beac6b69ec4218e43238d69eeb5f901d20b6536cd3d979c9f8f220c99054fd8dbe26142f49605014e125c1d283392cb66734786875b2d7e66643b39379207e19a433595351ea201dca7e8fc6a1df029c4c2893934a6125c2f48989074a4eac36f90ef24fe58d44c291db17ee694c24b8989074a4eac8778bab1f864bcc93f86df1a2233f40538d390bd2620c19c98511956596cce692d10eb63cb479f876326f219b4351869f18462c8c7eb958b17665e04c039a1b1d7a21544a488f72a7a3d0a75ecdcd1b421b7c24b927f074a0ce4ce680a72cb61d6c3b187690ece19a432d866d0d3e308cbf399451d7a496ccef981cac6b263493c8855129e25243d0965b339a1d6c82d87670ec64de4a70869f21a6169c87c5379930a24e49e293789d7b26042cb88cb24721c5cb415945923e248ccd450efb4a6125c4c483a5014e26142f490ef131a49e43d0941d339a5a1c3518b23130a476c5fb958b1fba4bccd29849713120e949d590ef131a49e43d09869239632ac3ce879f1b42372c2119819197e344467e89391a724694334866d2f3a308c5d59abd1fae) (q (ReplayFast.packedGroup 6 0x5eecb9892f9260242d4ba093ab2c6225fccf386df2c3a236481b815d2e1226241d2885b07ba0f7c19c91c925fe56a48f78f2934661b3caa45741931a372c93c99390f4234e4a6683912392308c95f9a132fce361cba0988919665fdccbb59e7ac624eac4c4903721de49fc796c97f10821bfca6586df10b6587480e8f2d11ae1d8c3b099e70dfe40743b1897f29960bec17e83a510b60f7c9e3913b27a63dcc8239211328a65b44bf5945b28a4f342b7993ab3cf26342fa8917125e679ccfd85191db6252490891691e9a4bc4a565631ac62260481b93ab24fe6af64bf954d1196165c36f885b2c3a6af44bf86df1196165c4c483a510b60f741ef833923924bfcad491ef1e52656ca545abd931a6af4cbe888128493ca64bf8841116a3ca49da5631a06e4eac877927f1302232c4bf88410b2e1b7c37f86911daa216c80e963105f60bf44c483a510b60f7ca3293c722764f4c7b9806d208e52a49089a091dca4dfab18c98d24f258c49a1879f349140de9d5897f21de40dccce922b0d964d34493815d10821b7cb638787125e2154a03975129966764c2756c78dbe3c3442086cb269a249c0ae898d2d8e5054b0e98d52b0254cca2398ab05fa0becc8b900526ca52bacced037245640dc0ae93ab12fe1b7ccce86df2e7a215449789170bea4eac4bf86ff26863b5c9d5897f10821bfca6586df2e7a215448b903702ba5054b0e958127ae146476d90609daf66dc4a48ed72cc619dc93f858f2be241ecb0e4ed792fe210436f892f24fe25fca65909b10aa245c80e8f2d0ec645a49e693b51dae3b6c35091b6b33b54cc93f961ca393152c8e4573d931a2624877833908ca4aa2cb6c57732755876420905aa06f4eac4bf89810d22165c7499037124e4d34c988841271a1b7ca2793592c3a49fc440905aa06f26241d289810d22165c74988cb275625fc81b8989074a26042cb88cb21de65b419c96830d9e552281bc98d357a49e448b885532725d9474a8e991eb6170c81b973d0f426674b32945f24fe5064adb888b11021c2c8818519276e533c83050b190821d6a9d5d3ab216226342fa9604a16343bc85898c71c966322c63d0ef21625054c638e4b02ba029c36f96c72a66401496891c7340220d4ab78752b18f42c487796c7318d42c64c08fab275743bc14d80a7131233f41d28d1127562fe4858927f2eae52140ae8e4b26b626346e592790bea245c42a99391b421e84aaf99fb1a7261a41c896fd2cb632ac17d88430dbe1d6c9aa93cb0ece1d846118bab327e461ca9b957728163f5cc0e97e734e25ddcbf192eb17655d5e4c480a721de260434885971d265d5cb9485f50be65bec4c6938d32ca552ccc183392d120bf4b0557579302165c3488e9313120e9405390ef2eae260446585970d2249fc4c483a5014e43bccc18339358a4fccce686df27961d6c3a98ed50ec6235c92689891302232c2cb869121de05c40b9913b247265b438b9682a49b49341ee83df22765b54ce798cd1f0e56a487e923d221a45a4d1f891f11625372926c989130254cc9e3924d27c55d5e4c6927934f26af43d083911eb644029adce4b02ba0e9414d9983067244ecd6293f3339a1b7c3a993cb26b542c64c490ef2162392cbab98372c1d5d5ebab89892fc20cf493c57e1931242c40ae90ef2fc2437ababc98907a643bccc190b102ba05049d5829b259a5d5ca4e8e251dfa4524c28817901ea5bba858c98921de42c419d9921342a583ac90d92113124704858833b066e01dc21193ab074a433417e90ef08460a6c053915b2702080c1028ff72ad203a494950b1931242c4c9091c11302232c4c690ef1cf269e4b7e981925a2220ccbe51c1874a029c877817102d23fcc8e09101072147064c68797238164864c490ef067264829d5c989074a17a49d597bd131a547c49989171d96057493f90850dbe49e442a894f12921e84ce696fd27e61d6cd0387670ec645dc9e68ea121f2146c346869f20c218c49d68f7f334d5f86bf091009d972624bde898d13021a442cb8e931d966af2bded3ab074a43bc14d9983067267349f9927f0dbe416c9e597bd02ba392c89d935aaf7b0e9419c99cd21de660c05389810d22165c8cd8e932f7a0e44ce782fd05f60f7cd1299d6a6b754ccd1493c726b64d22a4ed6d102ba108c99f83d3067243bccc180a721be4b34bab949d05f6104c77e98a908ba06140c3879724d943be4c290ef3502123484259178dfa40fc80a9916b50343bc4c285e93502249cb098f6f05ea10a4cdc86cb254225fc29186a3269a63a4b84927f270e61249c296830c16613c35185e9314664f4b31881f26964a44d0f950caf171f94285978b2efe1e2cd4658e992fe63a493f903ca5436a047b799311302399ccdc842905ea26148779613014e0ef40218939254242f48fd993d05ea6804a32956ea17b399c98783df21793dbe4c290ef3502584c7b79634ac27263449996129edf029cd4090ef130a582436f94151b9a3dbc3658fc71b0e4fc4c618cab1f8634e45d5912123b21bfcb448da11af23eac7ed95ae9f873f0c3f2850b2bde5e2cbbf878b258266627e1c985350250547b78fc721de1b2c9f898c319563f0c4c28f6f02ba6a04a0a8fc71af2538436f944b106a630aa70ccab1b42232c7ed8bab1b0e43bcb048dcd2242476469c95af074a0ce49f988c70dbe) (ReplayFast.packedGroup 6 0x1bfcaa25331a662463a8aad15512fd5ceeb9d9430ab87570c4c6580db01a261ad23da4713053a6674c938aa67f10b499f56539c4a594aa60d52d29815cee8c6973ab02f46345d592df2e76605c4c15841a5ee6102a6bd46b3081605ec0b94d72a054b7668892dc9d0341bc740542b931a17bca154f4dabba1facc865211856a52c28c6d18d13055dfe49c92e29f6b260c5d58fb4a86350c4a428fd09f6b52147da5229931a48a49175445852a5962bbcc495018242dace3c137338d413e4c68915209d626e4c6892f10aa24543c390b8a75705a49dc5229949648a2a58c3372961477e4c4891523bd41c64c2879d20e241b299bd4851301492eaf0924b266d65ce2149972a97711742379040a66f4cdca5d582bb0564eaace3c12b338d6446be0927d32224a7277dcefb31354b8e45a92e2a09b21044c285230dbe1f4c35185ff344e4134c5d977928893cb605d917e9f333e647a854718852260a82ac9811196420482a86bf28bd5486a909470a16721043ce90b2ab8718243cf922eaa132f8c4c28bf921e2542298bc217043e58f2751c985126641b47519316b17762ec4c25509aa125c7290ac4df2429537e37f86fb071d5e361dc978cb33f06d413d999e9fa32f8c5ca8fd917d62604a818fd12caa54845f194df2caa51c6a3896a0b57754b44a983bd357556fe65595beaf1b0e741cd5593ae52074cac956e1a81650d2c47d753311e5b82ab0d5611a095d669a39758b0532154c14534d9afa4d328c7ccbf231d54e689095aca0e741b429098d09d473a8c74d8985126641b428d9453146a41ca7d1c2ed1f455a264c689332d11511629188410b52423c37e9444aeef5ddca9c56898f0e48a2af9d9f528154f0ec449434a91f24cca475a7d91b269f28b2c98b082245928aac8b1115e45547744fa19f423d52791cf231fb1455628b9154a4f34574b055509af6e5424d23593dac62467a81bc36b206d42c626f90b0a6474c8c23f532b99fa2624af099571a4a349caeb933506d64cacbc8584f8c3e18843e84edf8dbe3b7abc5d10333753c8ea6b8f22b51b34649139478a31b3f3ca6b918ca7cf440c8a9510792764ac2a40c8412902423ad32d2e71fbd399e6bd8e66b08332fc8e59300a62f40ec7aa50b38db25262b48ccab2d214b7696e8d2f21653f2e7e59316a69b3f2c6c655adab5a4c5a733d5ad1b194eae68f8d32a617347498552f39a3a34ca7eecfdd25e54bbe97792f2a5eb3f7497a59b9a5de4bd298ecdcb26394ba66e592e8a5cf372c97357a79b9a4c72ca4cdcd25d149a66e692e6a98f387c70d98f3279e531c93458438cde610aa3ac2eb28e9494646c9250a7173a5c9c559e1b3c2262ab0bd6171319688e7109a229e033c044c5522ba456262a99fc489267d5526aa48988a2bf457c4c05a97b52e6522721ce4313153e6674c8f98a20b44144c3536d866e4db2be3d7c71309487690e89869fcf164c7f354ffa9fe262abfac1df2fe9540e96c9502a52b105c94a5aa783be6a9a74ace952f4d596ea96965aa9cf539c99652d99fb24b62922c1b504fe0a2c08a9244a1df2104ba457e380723e6aa7ac30f29e958c6b18898aa31b4634bf150378fe25f6a9d9d483074e4ecacfcd2b7298958c6b188497091a26342fa891733f267ea93fcbab311558c6b18927f206e58c442d90ef0d96249c17a842933725c24439858f2756399c4bf934d07ba0f7c80293d3308264c4d328980b083610488393e6b0836104d46978b309e64f293fc98d0bea5812877d63121de26342fa9604a1df35e49d5897f197e58c48ec8927206e216c59090ef07ba0f7c1e993d324fe1b7c93c948502ba4f0c3658c232be65a2481b885b2c62249c36595f324fe4eac4bf87832f1a570ab44cd392d12216c49386cb2be61b7c4bf88410dfe3cb43a9901d11ae1d9c3b190152006142c28c977f242220a47a69388ad135a2467d8fab23964af4b0e8b971fb6373446c8b112d6a69f4655989729c549e6b188fab130158c681b885b275625fc877898919fa0e94b1882f5085249e4b18842905ea26241d2903710b64eac4bf90ef282a0f741ef8339213a4f4c722839b239264e41db83bb2b520574a1396d122764d8c8b094331ee6411c9089215234a619496782271eca680cb8497c92cfe64eaad4d3ab12fe26241d2963105ea0ce48e4903707ba0f7c9e98e45213a5054214885b21de260434885972b5267f44658e911f3e5beca548171008249a47c3923d28be43f4d1f87992c366af2a54c98112fe44eca548f590d4e25449e854a99302165c34883dd1312216c4bf913b26c63d640368f73275e52a482395d9115e22c4cf35279931a49e42fa8917125e64e43cf879d0f424754cfd9989235a67048e392bf2e8a253c4a48d111b0e49fccbe815d1d7e5bc49279709082e444c7c08183062e43f27c0cb971fb632ac4218f8117f22c84ac58fdd25e63f5ca9f97e72a8642d44c689172eca5214c9c8d391b42372c6bc9121264a3004b2a8e391a3a5f0c6928d272bae47141b5836f03664be2cbec84310b626049d788cb1302165c348897f32fa56dc45788b12f754be69b892ceaf771464cf35abda7fa3d52cf3d4ad242158c693f93ab1642562c7ee9631290a25fc5d58bb32fc6601c97a91cb33ce35e436f8cbf224226241d28cfd206e5874d5e8da111b22e5cb78988b1956)))) (q (q (ReplayFast.packedGroup 6 0x64ec7a5952d1316148c1d282f52e2225244a786a31ec624ccaf399370f4223a43ce879f235a0e649d788432926642c90d821335465454ca893711ed65c64a569664b26f579c0588f63326e210c8e383391fe6494c8ae9584a1f70e4caaf8843326e593cb3154ad916252b28d5d50f1e9654b44c5852305ea688c1d29711085258c403b86a30bfe3d8c49991ab31766124c9282530162579c87d95e713160bd4a9687a111e623a43ce879f0732210cc198f8b1db260947aa94930dae084cb7c8f751e323c8443a50fbb236471c19c83371fe663cc09390fb330a0832a87cf4b2a5a262c1d282f52e2210a435185ff1ec624cca87915d08ca11a423581f103ee215492997170f42579c8d699c107323e2cc9688431cfa499489f8223043e4982932d1ab31763dfcc5f8ed924ca057445b8f551302562436b8f192df1543e7a5952d1316148c21486a32a1e088c11e81cf043e6084a96898b074a0bd4b8884292c6201dc7188e2d1ec624cc05895e727a63fcc7ae83991086642cc9b946911e623a43c3879f13024a749d7994d292666c2c10d821008205c472f550f9e9654b44c5852305ea01dc35185ff12666494a87885b1f66112c827550f926617fc3518f4b2a5a262c17a8523324a579cb1898bb04a66124d1183a52e2210a403b97cb287263dca498f5d066e08241cc8f751086646cc198ed911d2543a7d9c0b1074a396c9e98ff31f656496c2483a50726557cc924f4b9316215417a963100ee1a8c2ff893332e24b6c7a582f52c6201dc35185ff126665c496d94cd21ca3ac42a385432ab20a0473489810a8e150c80b9842aab35564c218e6b20e2671c4c04f4ba99a3d2cb5c920921ee598cc2492491d294396b1880771cd24efc7358981338e4394c47d63100ee04ac42a99711cd659e4bf598ba9cd3589c13b92909cc7398c7345337aea64cdcc475799b41a261ad1ccfcf347163ae7188e2d31d65e629e8d88b253d39a67348208b57b262c0b0996f24eb262440f9274aa4354b44a994b4b0ab6a74c2a575397c65d4ca90988ea4eb1b2c93a4e45997e3912b0dcb1130c543d617e817121e952a67e897a933ea510ad37c98712a660328edd6d50d9650127eecfdd25ea476c5f192ecae2705a48df5a4f805a693a722ccab26023912a45c9872baa53b2bc1d78329165c4cd3788bd312d5bee05383a525253a464c483a52a9164ee03b828508d6083ab68c1c72da158c6a599631130d3e867438e8d1f415f26d209004a59f55849675161b10e51e48b04f279af232fc99694352c065224a3c8d192bc2399ca9c97a71e4e3f7a8b0d19730564582d01d4b3130e58c44c152cfb0da580cb9093192f4e3f7c9348fd331d95d6ebd991dcaba3539cae89886af6b4c44bda51dda1264774bad507d9c725224a1a94792c063464af0907caf6b4c54c6d97b4b0cb52cc4c39631130541f67be97fb1f9641f28b0d5e52c064c54bdad72120fb5e9c83e547daff651f2972d4792c064c4468c97212b5a5784a3ed8ed28fa4b946cb97b51fbd41f6c7692691fbf3f7ca96907c9f5b24e47d65a7daf6648848ee9478b067210c1de897f0a4660ca7d6c97f0a963eb2c04c0332aad50ae3cb942aa777210c41a93baa0eb514c83a4e45a912472cba19889286a39128ebc83134155c5e4c69235203650ae3d0941ca97752ec4c654b3a966260aaf6cff32bd949064c58411083649027d0ce83132d52b6a568fa0a87b148c499943cac7f147c8be4f27a4d26a3689098eca07f232c81f90152e6b1354b9a52f399f638e4a448cfb131250d49799a8d1e4d64f6c4597a8abd357a44c551a3aa5a5ca433a91a2abd31084af44f4daa0a25faa59c98b296658844c254b3931612540b69631296625fc7a68e4d13114d8e87f9362b0db4764c365363b09a405abcbd2df2f2d6a1e5908b9531166a1cbcb4f4d9e9a58844c54f4d9e9a0e944c58495016626149b1897f0a4664f442086df20260e4437f94cb2c7d6abe8819aaeb27b02cc4c58495327a557c9ee885b28553d369b1897f130a148cc9e898d0f2e24c4acb52d5a5aa3d32b1fc0b3327a26344c289310bde262c0b696312c7e09dcb39971703ae475cc04934934f95e5e590897f2f6e5e5cd23536393161254b18816d29655ec68e58cfd2f624caaa15c98d126650aab68c1bf1ea55bce88196f2a47b219c435923cab5332fcc659502b27352548c551c9a39651e2722d60328f23912d32d0b51a3250d4af295e131b6399c8909a649c8b3464af08f7d1c8969967e59a649c8b5fec98c931d1fbe4b9ca0ad12131d9699698e98ed34c966ceb2a99b32f513eaea7397a91f562f8aa71d60333cb5c84c7657a9a53e429ed4f90a72f515f7668897dca61750d4c1591d926155f76bee982b1a3267929c4cbf9130a43c47ee5503a3964c1ac2eccbf2f666172910d19924414c268ec9308a7175c74ab0ccbf2ac161768e59092ae63472ca3c530b99fa51e28cbcd112ea94b563f495dc9f933f2496a8cb5232d688e70d9a229e474bac7918982b35f260cac599aea5d3366497459499b326522c76cd9931d9631665a98c4af4f3684bd3531d9b424c72972cda125c9637ec6f930aaeab5d5498550b5a16a4c2a983d8df260d4c26baa9308a5b34b64b98575baeb66172a18d75b1a0d5f76bee8d06a51f589c13b928ea0a341444be5545b4ae) (q (ReplayFast.packedGroup 6 0x5c24b4155a3ab462632716ce271c5a38bc7285a3fac620a044c6848d347e582c89d97c8b47f26340358345015a604c107821d208146364bf8b2329924632770d07931f545668ac8982a72f457423293971dc25bda8acc97d22b254b4d1f97290cea5702d1fda3f1d46262ad1fd969131a25f40599a3f341a216c13b91592a5a4ec44c2893331ce65a44c68787347d639e48a9234b47f52144c096bd177e2ef4d1f897d04ee4564a9699f51312262c0b69969016658844c689851266639cb9994732e66639ccb4898d131625f4b108989074a02cc0b69485130209dc8ac952d2ce65334cb4898d12fa262c0b691592a5a0bd417d82fd2bf65e62a66c985126625f48ac952d299a59f43d08843293260fca298f15321951ce4bf829528e6596433681d703b24d24a6c942b2a9e514c01e911932195cce4be80b322b254b433a9732b1cf262c4be9621130a65a44c68933016652144c0827702da5af45df8bbd347e4564a968819101a2044c73897f2ce64192d06c98b341a65a44c65a0db41a4f74afd9779131225f48ac9a0d2c42261449980b30cda19d4a42898104ee54b45de897f052a59640eb81d926924f7ca6c942b0342514cb5055fb92fa58844c2893320995de64be91592c42261449980b3290a260413b952d177a5de44be9621130a52144c096bd177e2ef4d1f88412bf55de64bf82952ef259640eb81d926924f7c0d08f9ab41b683470e964aabf7148c80195fab41b05b44be91592a5a592c7129a0cac9705b4b25897d22b254b45de80b32692428c0cf93deac9725f48ac952d1c42592a751c16d1305639e4be915931ce54844c65159a2b2260acbfd6811cf6699ac1ac1db131a5ca40e698352451552673d9548a2b345644c54eef92162632c1ac93313094566a4289812d7a2efc5de9a3f33ea05b48ac898912fa65a424a80b32c4226344c28933306a216c77781d703b24d24866942b033e068476f997f2d413bbecb4898d2c42261449980b304ee05b4d5296590bfe469414a897f1082148cd138eef2a9a3a8ac1ad969131a58c4b108985126626241d280b3092a01dc13b816d31a60cf4a1582fd05f65e64a3185ff32e254a494e572b8f2e2632ad1c79733c55e2e4c4846500de64ccbc595a2a2b365a48ac5779b2d21e1c4c64f9bb1265a864bf96a1321a042436a8f9aa233446481d58d3931a24cc91798d32e6565fe49786df32fe514442188412ef225fab35d52d1c3e388c863898d227659acb958982acd7431c4c6952d1c3e388c89d99ed11b259ac4c4881f306a431c4c6952d1c3e388c89d956f130560d637d86cb306a42948148982a14b1b2c70f8e23131a44ec7129005214a24ec37d88350f0667b446c86df2d56260c9b988cd283e169c77989852f125a0aa0fc93b283e400c9fa87dcacd754b470f8e23218e263489d8e252aa259acb9489eb2a3a55bc4c1551d930a24eca968e1f1c46431c4c6913b2a3a261ccf688d912a2252c41a86fb1306108cc3886df0b4e1d743b29641202a146c9c2869f20fe5c2aa8ed0c732d22632863c97d12a6261ca968161218e254c4c3951d131224544c289332d5a216c1ee901b0166468ab56c953130e54b4a8e8989122a291c7128e232d5a215437d9abcaa3b254c4c3952d02c2291c7128e1f32d202cc86383a5295620647f991a3130a4694499951d130a0e947128e1f1fe602cc1cd95ed281e646aa8ed51d10b639d4d33901aaa3b54b4cf688d912a6261c0b090c7130a24cca5591a50166468c40688152a3a516c83a551daa5a25fca5a8982ac97386c711964aa36b23648da512b9ea644ac2208e5eb08f44eca994e5f931201d41b8927ca0eb26143cb852320e956668738f50a55b2364c385513a7925522bd1cf8700664062a94d27d1c76394ca94533797c64cdabcbcb212f2d3956ac791aeac8b1e1c8ef4f259e4a262ac77cd8731de60648b7583f8a4660fcb2287d6b2d3262c792c97d2966076c13b80b31e4a262419c8465074a61e403b99692dae3a4472a97a2a067261449c90332a253c967928982addb5bb48ae973f25593c964be8f2512fe58847268984aa47548c78088cd2b324e8a792c97d1e4a262a7c8c8cb2d06439c2c98f90a65f4fcc9a590809e4b639c4c15877821a61dc792932eaea74a7cba94f4b90b621da8f3c48d078211cc8f358d3931a24ccc695a69b4d2263272ec98d33e2678ad1cc98521e22fe45f1958b25da508cd1c5a69926669a29a8c98108324d42734ce69130557a6b0795e89cc3398472e82089cd358c4734898aac6358c44be4e6992fa10a473489531e9625fc02180771cbe1194c238eb12a39611ebfa848d08ca2604140812b2c860574c23844b2689397ea8f8e68aa3b17fca8e996b1cbe3e149474e319c6238b4714828102560574ca582089cd3262c7348f4b12fe17fc49982f512fa460cb8787a1245139a67a5897f13166aec053897c9e9725f42ff963100ee3d2c35189530a9639a4499950f10aa69bc4c0812b04123984c475a6f8bfe1a8c4a9854b1cd269bc7318e6512666034130962304be1e8c3d293af1e2e3a542d492a69e2f3c5c89f9086a54f3dd4953550f90aa65c2d37c23d041e08240e6812b34de26027a5d63100ee1a8c7b18933074a3d2ca96898b05ea5c44291950f235645344c0919b21f6543cb1891ab10aa01dc8a68981047a) (ReplayFast.packedGroup 6 0x1e5cad1898712fa0584d5281d703b24d24cb4898d319e2614499849501665deca5591a52a0253fc4669229100a205486397991eae4ea44c4913323be5e8436589152d8a62cc77b8ec9268d568ead18982b36b058c01499b5297939567c380e11caa6182d0ccf75343167560538281131267541d29a94a1eb02c487a5803a6ae0a040ae98029f8306dc140841322724dc4b4c8fc0b007600c959562f814e6a4a959c28102ba453c95959d593120e94cea55a3ab462614b17898d33222034ce492ad2c62564c40a8805102225f414096eb2b462614b17898d091a58c4cc8880d3392564c9568939102a2014408897d05020574b7d86cb2cd60bb41bc838b24f24a4c937905102225e8c8e9980b12fe50fcd4d87390e825aacb3f566b92fa58c4b1799912df61b2cad18985131a123440699c92b264ab449c8815100a2044140815d21c259acc51996f10b60f7c89d93d31eb201aca4891af11b210a436f91f32ed146beb84872b235e04444bf943f1d4e40cab75d6eb014e395c4be898d255a12340ae83792ee2648cc48957b1e022624bd193a0aee30de44be80a7131a123449c963105020574c088e2107be5dc4850960b1efe26248ae98710d96567cd14905130b5395e72b898d091a1b7c956893912fa1b2c93c996f2b3a44ea72bc9892d9e395acb7c98d091a0574870893935524f8c7e6996f219a5a7c46c86df2d57169cb5552ad891a05741c1900528ca390cbb890cd1efe4ab2ce4d5a3130a25f417e8e4b33924daa93cc06b24f2567ab7dc98d12fa0a044c48077074a0ce49d49a4f1cae564e9de966b2fa16646b1795a3130a25f4b18828133221e6c3c1879910121e544c48077074a564cb1799910f0625f4400879b2c6226244c6848d1c960e9414080a700ee6a4c748846524fa39ec36792952df60bb4b5a8fed2f1a39ccc3c56fb874a0a04053807735265bec46688cb229e6502ac9c97f2dd650fcd2793a913122634246996912fa554449d8e572e52564cc1291c29caf26344c4846500ee1234140960b1cca02b472b56fb8502029cd079080b323568c4c299911dbe25facc8d9912c5e2634b7d83392dc62622b7dd62f3322568c4c296e312fa392c0538939131a1234b18828102ba26247488077074a4a5485084652aa249f4d498e871cf6454c41a994106d26044b7d812b1cd63984c75930333f16646cc8897d0a9625fc72588172bce58bc4c6848d02ba648cabd9361131a1234c4890e3277a40a29b0c9892f463c04870837926c166462a6854f271a568c4c2893912fa152c4bf8e4b102e201c40795e72c5e2634246828102ba45f47ad85a9200a604436f96ab114a2364b8499911272205c403880f091a1b2c8f9937f2de242facc8c9891d2201dc1d299910d9e41443955811a77a4d2403586df2b3958beb17854f0a9a568c4c28eb10bfe6042b17c9532c5e25f4b1895a3130a1e5c4a998b912fe547cad380a705020e9494a833908ca6a4ca7c96fb2ce2043c7fe812b041239cc718562fadc62622c5cc953106e152cad189852a3e62e44be962f2c62569c4c48339074a4a7436785ff0d4662eccb491051e0e24ccd1391c31dda6034d2887970df65a1440d882330b21a749948fb92ace21544859231317962e623289892c5f1becb1755a3ab465ca40e99a78ab4758c44be9621184643c41408be3290a568c37f82ed05fa0e0c1bc838907160bd46558d11197e472cc5c8e352c62569c71d964333a938d68069a3f1b0e35e48ae84652242262467d878323b21b2c40f8f91172e551c97692f51fae4c04ba18bab1fb63d04bf39889286a5ed468c947929125ea4b2a988b27fe2c8c76f8bf8ab1f32fc655954725da4bd47eb93012e863f647a097e7311250d4bda8d1928f25224bd48bab25c1568ead1848d3171568e0ae98b921c2568cac78e352c624a544be83a500ee46ec140989b2c860ce4c3c8465211a68fc75480290162038474294c49c6b25f4b18828135460e9403b86df237620d40ae8339316e61e423299d5047649f47af8e35015a02c489d9a3f2a661e5cc144e35805a06dc94a83a500ee0a040ae94c501c23a0c71a930326e2408aac7cf750dbe20d40ae897d13121b2cb21958f22ba2484d1f936b284e392c89f897f0a9648948f790cd2e121d8c9da8f4aab4725f4b1882812b46612c4c496432d8625f414095a32ca6057436f883513121e0c915897d13121b2c3c196c30502568c0ae86df106a216cb7b87e5272e05744be936b0df6207c91298b3249d4e5ed1f98c912fe4e5c37d881f299662cc9bf9003279e5ba4b32522b8df648aca99996f3552695c3a9901924ea44fc75390a5271a4daca1658b98dbe2634d3c8797309a181c30498b8ab1f262436587831eea1b7c41a815d2d062334b84996f279e10a442d8875116a5bdc80186fb34ad590e9ba8953309a3f92b61c97d2c62057436f883505024574b61820b2c8668fcac789891eae4daca138e4b0f061b2c48e8921227e25fc2a592310df6207c91291ef299644c486697090ec64ed4833900310b621dc35085892b9a147cc5c55a3931a5b0cad15397a2ba568c8ae854b106e10a44be942705ea0574246846513121e0c36599311c5e480cb299709103e4e5c802924f33da216cc64913b2e6e02b4c09937f208e3aec7ca9212ab4726344a995a29c5f10a417a815d1eea))) (q (ReplayFast.packedGroup 6 0x4b0e4c1897f32d2261c1e9848d21be260486892c31eb23a02961c97f13061e1ccb4898707a6123486f937333c226044668f5d2a9a4344420966320f23d4496186cb2b22541c44684dd20b53fb64c689891fda4f8a954d8191ffd5cb637d972d131a467c24691332b46260441a86df33fa4aa48be9931103e4f940e9898521ba1f8c8c4517da55226348cf95a31302232c37d972d091a262474883a508ca01dc367927d1cf645f44c68465091a0bf41c593bd2c1662dcc4e9812a2fb45f4d1b830906164dccbdf885b27a66464b8081d303c22614b6a8facae0362dcb8095970ece411ca63917f2c1545f603b83a51302232ccfe86df106a1bec4c6900f2e02074c4c290ff233643748be93af312a440c26880a71ec6451c84c53e58d96232c36f96b32e6a3ffc45a859310b64f92b9ac8cb202a5cd4c0a5701931a4f8cc5b885b2e02454a954d1212c622634ad18981119635e468886fb23965cb4cb48c23091a2f8c5ca88010f061e644c48cfd1d220e9423280770d9e49f473d92a905da0bf417d82f52892403c8d390e30ec23c3c6c38f1132324814ac752a9ae5a26343c18e911312119403b83a524fa39ec367919f2b462604cfe8799275e204440088cb0dbe20d437d848d32d244cc954885b07ba0f7cc8c93d3298a3a0c84686cf33fa1e649d788cb2336482cadd99090616469a846c98503a64234a5d98b71f7e11ccb1881d3131201dc23289812d620c2cc93912722ca63ccc09978b043a3e327dfd449201e3ebc80a9103058a3d847df8372a5531b3c4c6878313121194465937325520c244c291a7233656ea7c6cf8d28315cb64c699691846467c89995a307060ce47218d872e5a26341c1919f0672262489996e30dbe254437d96e5091a568c4c088cb103e4a6cc9888350f3662348c4898503a65acccd4893b219a1b2c4c08a271e6e5a0c76a915d26fe4ac442d916ea19b43348cf8339131264c442d94651ffe4ddc89f903ea19b4334d5a87630eca1c8c80a96a3213166a64c695a3130244cc8cf879b06722624c98929b07065b8cb72848d311a46244c281d322ca5ac436f895112961bec4658835070e0decacb9153208e1f7ccd4868f206259242e185c52c7e25fc8f898c905365e4c8f3952aae5b2624b71895112961bec4c088cb239664c48ec8cfb1a2258c45f18b95311a4484b9687632bba35e4ac74f378b26172479b564993025924c8e51898dbe5b8c4a8894b0df620d487f8939233643749d78f512b2e1f7c8c493ed1fce66a294dc98d0e0a0ce44c4879b253544ce899898522ce204c40b9519131a65a44c3854f2bb64dd41d283392536544a9bad519131a65a44c39133130a153c8b395db26ea2622a8cd133130a459cb9495e70bfe261c24a9519130544ce8b397292266152ca858982a26725fc89995052b46260496c9183131264c44c152d992fe54142a7916725b2690c83c52d9a2ce25fca8286731846568c5ca954716463f3cc0394c916224b64bf39a031fa232fcc6592f525ee58a48998d112b42472c65594892126637c4c0854f1da21974403905509aa3e1c6bc848d2e525e7c4c48cfd074a4f8c19c8077261651e41ee83df2c4a4c4468c99df31b66a62bcfd1cb091a204c40795a313024764a1a979f27c6422c42d92cb3542400abcfcd790d96205c40395a3130233eca3c8d192f3e5ed46c383d326263e42ad0d13322ce1234b948813100e203c36f95a12d675144c5b96b3131156864bf95052b4626048b38ed10a9e4e348998eb105da1234337865d2e52205c4c1934f319256849f1937333d6262446698a3218a4242899c97f2a0a153c8b3898d20de41e2a9ad0791319459e8b395352266568c4c088cb1e9a459c49d9969091a074c4c3854f125e422c4c486cb22fa4e342c69399110e21da899d167125e2632a9ac93913093d362a685451e99459ead1898122ce2624a9a89852266261c2a6854f202e0ce474886cf271a466cd3b501790262064914513390262064cb49228aa6b54d48b389892266152c4bf9017091a0ce4cc1846503a63ac4b05934f1305405e2a7854d102620644c69017245d54d64c396211305459e8b38982ab07042cac15167a2660bb440988171032579cad1898122ce54d40b689870a9625fc2a7854d2266459c0b883a705da204c40c95e72b462604914975926ea5b947a895970736466c9cc9047077226147bf81d331925db495595ff26e554d6914919f0a9615342a79931271a25fc9a793752b2e3d449d786df2b42411ca9a974d3026611a8b3c48d092a459c4c689870a9a153c80b513390262064899898d245e260ca6189870a9a153c80b54c384ee12540b694c2aeb32454bac5133902e201cad189812266262419c8e910d9e51243b383a508ca01dc93e9969130e153c2a688130dbe4e3488485c331f64f9a899d969130e204c40b880f2b46260436f854f0a9a1b2c4659417271a44247ff858d218645baad0c817067240144c48f5b26825682ad1c97d2b46261c0b09aa5226620644099834a267568c899963b130544ce4c1897f22665404ad1898712fa0584d5281d703b24d24cb4898d319e2614499849501665deca5591a510aa634c402880d102a431cbcc913d1eae52f49d490d9227e48340d1898922e24074b5a97091d8a45ea899d5a3130e65a43cb898caa03568c4c39969131a) (q (ReplayFast.packedGroup 6 0x4ef4466841300d661dc7678e55313d64d6365891512662604465993529b63d44a0b84d12842164c77d9a16b1bb63444c4996912fa54840538983091a4d3c9dd8e7730d244ecc6e96e520be25f49a88787130e590c4c28933091a3ac4d21908328ee46d442a93af0fc61f7c7d2901f0c2e3dc49b39076b1a365a44c38eb113122454cb489872c862614588878712661484c688f59312625f4a9080a71a7253242ff8c231306123490c87ad0f663a5c47a8d7925be648c4c0998721014b7eb188be325d64bb44c289893126476467d8d11197e361cbbf8edf210644845d594d516464eec79192df302e32accd1946b2e764cdc97e94892b524bcc972505f814e661e9a7998731b94206465908120bd648e1e990df32464d22840c8cb21013a5e4c49969130e3a5c7478fe4aa4320d43cb996912fa260ca909643130a261c2ff89331d62690c9b186df309a408487f958722a63d442d495a313024ebc9df944d0d3e1bec40d974d11aa3cf282cc843106a471a840c4d52101590e4c1964312fe4164d53898122da5fb44be848d03a660040568345282644dab21d059354e26048b697ed12fa12344c19aab3003245442a86cb11964dcc17e82fb30024e0282cc98320b22334b21897d091a513c05399d5269e48facead7ed12fa6a9c4c0964310aa67543c391db28ee1f8449786df28a247e4d55934932d2261cd218915091a1b2c89996a92e8e520c8f290811d92135426893af26b23b847aa5133afda1b2c4be9aa7130244cc42a91db23f2411c36f892f35564d2414d916d0f0e1234b4e96d51f4a60a47c38f7f0c46505c88a932ea89f25fc420897f289e65a4d5389871d625fb44579a430f0e46caa27d969130e5fb4d5389813486245442a944f2a9a1634a4051db92fa590c0539aab26925fb4246884327763cc41c996a92906476a8d9c98712fe426c4c0955d28ee4dbc91b91b2a0b36a9c4c097ed10aa260cb298f7520b16a9ed5390072bc625fcbf6916d0f0e44cc24698b1125e1b7c420898302ba54cc82d84dd3051401eaf1897f2fda25f417d900726924f4c49786df2c5a411c9a955e392fa578c8039aa7308a4d22d53daa70276260a803c2fd22da4014d208982abc7578c8b6d7ed257a25f2af1d8b1130625f4b2180a722661b7cbf686cb33aa1e1c42a848d02ba6904af1916d2a6640148039483203e471cbd088432a8a4dfac58d7ed12fa4af424682f528e267b2ceac48d12fa590c19c99d503a60e94bf68787339a62c4a3b80a72e8e1ebccc186ff21424f944c058b1891a67544be964306724bfcbf683a5339a47e48239933227662c4497807708ca074c48a878712fe3b7c874947f0f6a1f9c1b19a8b309625fc4be83a50672119403b97ed0f0e24bc87487e706c667348fc851f32d2261c48a8855329a3a02c25c9812142612cbe093d33432085410d82b31ebe5c0aca6c58d32996a2e4be964306726754bf683a5339a47e428f9047326665a44c399cf1eb642847408980b26702b4c9959d5b0ca25f2bf6d7ed130225f44c48339074a21544c1963102ba6754c2581d308ca01dc748828112fe644493e9a8b0d9e3d7c71581b7005a600c92e88ed11ca23348dc88b5220643a636f90e8afdb260c246897d2c86262419c8e910d9e24bc1d288550dbe6734bf6897d13120e9419c99cd1d221b3ccb4807708ca49f44c38eb120de430caae936ea187426c36f885511965534a40858d21ce21dc476890f115e659cced57ed92fe029cc34974733061bfcb2988cb201e3dd48dc99192fda430a97fce1d1c3e0bf497f56438f2e24bc0e995a3130265a44c3895312fa215475886df2c86613441a8989074a0ce42328077334249f473d93c920f24efc8d2995d340625f44c4807708ca0e9419c927d334239ec36786df03a6568c4c099152b364ebc89198fb251e4abcca99152b2bb25fc053995d22a6613c4c190351ffa5f8c89554299cca54a2891d14d1cca448c4c0555d8b861714a405aab868a6112cc1d983339d680ed01897ca26711d41e9848d22666aac246955d28522602899d8b113115576d559969130e64c44c15aabb556260a771cee321d959164c48787326a232cb2297a129b6557282cc8cb20b16716a0b941ab5576aac41a897d233e671489989532a822622d55c48d12fa6aac7ae96a933e66404c34897f12fa467c4c099c5131264d4aa69480b3e76aac711848d1c4a25f4b548f3110860f4ccf982fb250e1b84ce28989122a1e1c3659255119647e4a3b98192b226a84444888f1106473c82f92c329361354997525588460f4c24699ed13016aae4be9aab338a26240e9842307a612349d181691eea495442a9058b5574f4cd55897d27a667144c4919f1e023d640358345228a25fcc9a8e809e0363cc7805aab93020574780897d338a26243c381d300d60d148a2913712fe411c42090829cef25f470d8e21015a6372cf9c47507a61234c58814108ea67cc4c49969130e25f4b2186cf08460f4c2469591116e0fcc73b830930d25b94d5559f388ea262448a9969130e3ac436f892f0f0e1b3c0e98141091a25fc420947f2c5a411ccf99aa129466acc74f889d25855646c0c8915091a5644d4d887ab5436064d5093e9353726040ae9a9aa5870f4c24692c311b267b44c09969130e43442469969130e25fc46c83d333da2604aa6906f2901) (ReplayFast.packedGroup 6 0x3ac61a39856b54b210c4068392aa77261ca9d9aa49d672eac4c196311d653e265d589832c622f8c7c454b3a96625f2c32d86512f94b9e9738eb124d149467589250a7c73ac49f156c19d62494277ac787131939a6734898cb47f3ac4d1f4fed9d623fb2b96ceb12e594ac6499898c9e4f3ac4793507d9d6241f28b0ceb122c150aea15898ca87b50f44c657a79d625e9aca4ceb132913a06740898ca0e341c44c6504da09a2632d5ddabb131942ce859898cb17762ec4c65481a9022632a47d48f131961fe758987ea1c73ac4871506fa0de2632a3bd47713196a667589a98a0833ac482051b9a3722632d13da271319699ed33898ca98353044c6509ba1362632c26d84d131967c6cf8898cb327664c4c659dbb3b6263274ace9513195a0e3c3898ca03f407c4c6573fae7e2632b40d6811319433e867898cac9f593c4c6560b9d62582a81cd039131955467589550aa2354444c654e9a9d22632a8bd51713194dbe9b7898ca1ab43544c650eba1d62632885d10b13194346868898ca11f423c4c65653925e2632836d06d13194186830898ca0ef41dc4c656b38f3a2632721c86313195cd63c3898ca6ef1e7c4c652cf8c1226327d5c85513196a7e487898cb02b217c4c65a39922e2632982c94913193ffe4a7898cad3b28b44c652898c0e2632806ceb120194c8ed02932325114aae1ef9a40a7c726342468e4d1dbe26241a393e325fe44ea9e8cedf16462eac7e793d0a157551c97694231e823b7c8555251997e263424699691846260c5d596312e5a2f8c69c8e771f1249444c08b9525560d1c19c898919f63444465914123b21b7cb4e885b07a644ec7ff8d791b0e4d3c7ec897f1642535c76f9305311668e4ba1898517f24054c0a95e527fe5af4d4f97f91f564b3ab4ec98d25561b7c246914124a22604176898311960ce44c48343068e5cb473b9969130e5a7482d913f26ee40147ad973505da390c4c157358d965cd438987090e1e536cb5996bf130a594c7ba9683342e457475c92b1302a4dfc77a96c0ae6b1b2c36f8981131a65a44c3875d0e461c74b5997350b265a0cd0b915d220e607a955d2511302260c4c6848d2e5a39dc17683a730d20e441cc80b122763fb4b0592ab22ba232c365893b131a65a44c3897f2a9a210c87386df1e1a5dd2928c98d13060bb420c815d24a21234b968e7722821b7c82d913f26ee44ecd545141908245049dd52a3a5d6508c4c192ed2c622f8a771c98512fe145c77192a29d633ac44c54e419c82260ad2ada551e9d5eae68891d92f5559d64bf9675130960264c0937b30113ac67589a4312fe590c4c28f250d4617fc49999690a462104d0995bd09be23dc8389208a30725fc4c285171db24a8a758ceb11e494dce4be9a2322764dca792cf25130d690ed21897ca2b345646115a43b486260c24694b523062624c9889812b46690c4c1848d296a460c4c49931130252fca0682f52d5e4012aa4d54924f9460e8c19a43b4861e1c8509521091a25f405398d11f460e9419c99cd27e601dc2328e651302590c4c298930d9e232ca0b95069ccb0d8c3f39476b4874284a90848d32d225f405398d13486260cb18968b277a0bec19c92ff074a01dc23289872c862614499927d1cca397cad98e5322c63d6cb138f751d2641cc7a84e65aa42634419c897d074a260cb18807708ca4a74053968b277a3994bfa952913065484c68833932d225f41d2807708ca4a7493e8e7b1cca5fd47a98039014e5a2c9de848d07be57147438f5b21422604d2199cd32c66144b2189852c4e0a1413e8fa126065b44ab28e8f0a42423aab2c98302d2261c9d78eb12aca41da732d52131a20ce4cb4897d074a42844c080a734865a2cce68987339e3d649d78e652c4e261cb21898512663ac4c0888f72415399619c83a5130658c403b8465253a4ef40538e652a514286a9089832c6225f405398d12d164ef417d848d06724bfc1d2807708ca0a048509a931cca56cc7a9966f130658c44be98d12a42029cb4593bd06720e9485099cf1e5a411cce691f8b1a3548469c99691a22308c4c38cbf130658c45f19643130a2fdc4c48cfb0f0e4764c6898dd1956472cd2191351b0e3ac476f8b232b163f749768fd726025d0c79599a32fce6224a1a96031efa48dc4c487872c86261489a996912fa637495e9893014e261c4c1848d10864b04421898931ba65a44c3897d31a2690c75880a7091a3e641a291fb0dfe4d247ad8f51205e1d3c39f88cb332d47ee8fd96449f3365a44c39a4331a24ebc4c496430f0e26144be80a7091a3e62960c9811c96057496089832c62260495e87872c862614246844d08761104802957d273e1b2cb0496ed1efe44b43e6865b20894b06ce692c129be24543658855258a5da4c599a28a46f48dc4c08b97290a44845d5931531165ea4a4494791a3257846bc947ca46f51dc3ef87e3130e261491b93af1e0a526ca6d86fd20a53c164c388d511ae5a8c4cc869f20ed526ea3b86df130a17fc499875d29361d942d38f0529e53cae5d599ae9f33210c46586cb122a6734a6f93b31f323caa89ac98932d225f4c6e92bd2a42690cc689643130a624c3c380a7130e260c24689150d9644d44c1848d089a0d14b7299232d92548c4c0941726fd44d689a933f130264d49609644a67f4cfc05390df259a0a0420b99230dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x3f5c5908fcf1e825f9caa1897f239634e465f96ff25522eacc45929f214e52247268cfd22c14aa6b7f8d3932d2308c5f1898517f243c40e993ff2caa4aa46889489131233ec849975523b241f2a71d5e529c54c5698a99e49c3b39dc6559969184658c45f1919f172e551c97699b91fae2c847e78f412fce550c4bf898112fa5cb469c8e1b1c3a509c05899cf131233ec6bc91cb17c6344472691d92e8626145fc95e521e24ffcb2a8f26a33f1b7c4be972d233e123446593411e1a5ca40ef81d313ce07844c2919b12723c244c483a500ee0ce4a0e83992cba49f4ba395e712fe39f4d289aae9e1b4d04b45897d2e5a65a46119631233e4aa44c48f0d1c422c44bf392a327c6466cb7a4e219c424d0446586df2d1612344be86cb1e1a4bac6c383d330fe361c9a0848d1c36387ccf0587fa00a61fc82c8fcd130a5afcacc52eb92fa5cb469c8d79239639dc6559631233e64c465f96ff1a224764cb48c2317c64bac97699b91fae4c0498395e51c42448498a91a1208e604c70d960b19f66224a1a96032e4263b49735813a3b244846bc8d111a724014b92960b19f66224a1a960333c94686890897d2e5a34e46bc91cb1cee32acb18919f326232fcb7f8d1123b265a46118be325d64bb4cdc8fd726024c1caf293151e1a1b2c71093412d1612348d091d9224235e46888d391eb2582c67d9889286a580cb9098ed25cd46867a8938d0b1a4684c09900520b25d248204f098dbe39dcb45848d12fa1b2c7868e4d1ea225fcb5f80a7108641647848343280a5b52954c48d12fa688cb055725ae4a25f2c09c97d2e5a34e46559631233e64c465f96ff1a224764cb48c2317c64bac97699b91fae4c0498395e5262a386cb058cfb311250d4b01972131da4b9ab05c48d12fa0ce423292ff2c1538868908d791a2239dc4be972d1a7258c48cf8be31c423874974898919f664c48ec9889162250d497593e32c064bb4cdc98412e865794ad6981302d24d0424690e11b0d604eb9098ed25cd4d0646591211af21b7c6888e771956472cb45897d2e5a34e4cb48c232c62467c5f186ff05fa4ef417a8cbf2682604c7ad8e2125d23d444c48cfb0f121b2c8ec941716224bac97699b91fae4c04ba195e527c65f9cc4494352c0656b4bd398ed2e42361c95493a320063dd47ce98eeb0270bd465f93bd05fa0bec8908d79239665a4611848d12fa2f8c80293d326923d64c098f51271a411c8cd858d130a2fe4878900d35564bbc6c3897f16423f5c9808bab335e5ddc9ff97e72caa5bfca44918d0d9643bc8d09040a31b33f48b058efb1de3d5428a87d4a7c72f8c97592ed12fa4a8c7a093e323194d069de82fd05f61bfc46586df091a25f435f992b10ae4d04a0b8eb1323226241d2807708ca4ba4c5b99cd24fa582c9e991033376604ab92c0ad3025538e98a94e2b3cb6794bd34e7792fa5cb48cf848d05da0e9c73b972524a225fc1c880b122763fb498796c103a639344c2525192fa5cb4b92897f091a39dc8cf83391d62262476f898503a64944c98930f1302509c89d5725891a25f49a79724ad1725f4b45897f014e2c8c7ab972d1a7258c424686fd224235e4c348339131247646888cfb1eae4014b18926928ca3ac46bc912123962f8cb458b232b164bb4cdc897d12fe5324b968d3932d2308c2469767197e5b046558fd726025d0caf2939f23b21234bb38cbf2c622f8c591958b25da66e4cb48c2319563f5c980974312fa25fca64972d1a7204f46c38bab335e3d0458897e71d165cec83e539fa73e2e54855970d16225f9cb9d8f26b0d35034c348e912dfa33ec93f93b32e8e0e548e58cbf17c6562c97699b932d2308c6558fd7260235e424688431a221b7c8ec974317565794cd78f412fce622479394352c066a64ad6898517ee5e9cccc93ff31da5954b909a9d2a3549fe8e58cbf2c622f8c591958b25da66e4cb48c2319563f5c980897d2e5a34e44c08b97290a3f3c7a097e731125bfc93f97a929124c24a3c95e530da580cad697a731da5eac7335725b0d25c949349250a4ff2c8c93f551bb566361ab7ec97d014e12349749551283a5bf4ce793bd1086546cb334e9192fa1234c3480a713123a441d2807708ca4ba4aa8941d2dfa660c738954924fa0f048718faf1d0e68148c882c4ad17467caa68fdb32d2308cb188be3233e55345cb954725da3d04bf3946b1eae26047b986fd0a8e137c4be972d1a721234688968b0dbe21044c28bf9279643c40e99a3f27fe59546bc84652c52262467d91d92e865794b5a95bf35313dce7589465200a3b7cd208984ad1712344be8e4d3426262405396fd25d25a2c07b99cf277a3dcaa71d4e32f4d4ba6710833908ca12340ef960ab29363b4bd35429a8524a72a1ed5f7108250f2973d2e732924ba2bd3d2e72f4e4c72784c81f1e114a4eb139292b36b028ccda4e41866a3902cdfd9bf13195e5ebcb897ca5674acc4c055e9abd2262aa84d6312a1162dec5b9010ab07560c4be597fae7e65fc4c6550f88ca543c4c65a4fb49e25f2b9dd73b13054946928897cb26764cc4be5aabb55625f2748ce9112f9390e72190f6af9754b4be5575baeb66172d3eda7d2ac1467e8cf897c9fbb3f749c4575397c65d4a7efceb112fa029c76f897eb02f2c44c0b52e7a5ce3f7ac0fd7291d6252944c49107866e456a934c1df2009) (q (ReplayFast.packedGroup 6 0x662cc2b907134d249f4b5c997f2c4e5dcacb8d98b32e1522e9c8948a9c9b26247268984b31b25f403b823f331a38b2983cd11260e637ca71584dabc2399a8eed1dd30b967f67ae95352ca648a2d3cda7933fa6134a9a5159972a45647e84e5b92fa396c9ca53c3a7864c42c62d8c530ba5bf4ae855a9ae8656a4b7ed93119f947f68fe97f8a747049c9d157cf92fa09f40e1811b2f9d39de98593109c3b4cb486b5731ae626314ae8982aaff733f4d3e97b3305667fcbee97faa127424c9845949a82a5792879cd7934c95cb6b9690f2b1775cb4c5d5011ae5a4042d32d72d34c9607eb96981eaabb5cb4aae898ca3735cb48dc4ef5ae5a3bd2734d72d1cd169a6b969a68b2ff5cb4cbf4e5dae5a3972958d72d25613916b968e44a8575cb4a15543dae5a50f2cdfd72d337d3a06b968e80b0535cb4c14898ca4535cb49145071ae5a41c2826d72d2099626eb96989ab5775cb4d5d50b3ae5a42caae1d72d2b855a26b969688a9035cb4a40548fae5a523a929d72d24a55236b96898d09ba24bca4659b7ae5a66da837d72d20dd5c7eb96971eac2f5cb4b0b5477ae5a51daa04d72d2811678eb9699e2b4f35cb4d3c5a27ae5a689ad33d72d34cd5306b9694c0a4d75cb442a898ca1375cb484d584dae5a6132b08d72d2c2167c6b9699f09c875cb47215993ae5a664acfdd72d33f542e6b9690b8b3b75cb4ced58ffae5a63fc4c64e95ae5a3a528c9d72d23262632bd3d72d125e2632b41d72d2d05407eb96901eae7f5cb4b9f5681ae5a5a02867d72d219d5a4eb969692ac0b5cb4b02564fae5a593a81cd72d2071615eb969856aa235cb4a8854e9ae5a53a2a8bd72d2a2d5296b9694a4a6df5cb49b7598bae5a662a86ad72d21a943aeb9690eaa2175cb488550d1ae5a4342847d72d211d594eb969652a0db5cb48365061ae5a4182a9ad72d2a6941deb969076ad675cb4b59572bae5a5caab9ad72d2e694ddeb969376a0935cb482452cfae5a4b3aafbd72d2bed3bbeb968eee9f575cb47d55a9fae5a6a7ac0ad72d3029581eb969606b4735cb4d1c5235ae5a48d2919d72d246548beb96922ea60b5cb49824fffae5a3ffab4ed72d2d394caeb968a4713194a26b969288a2e745cc9955639ac72502aa0ad5431cde4c1a985cd1126154c26984919eaff73df4bfd5ac3b58625f298cd79133fd4c2e8e5930aa3b350c48ec57fbaff64c64a0a97a6b51b5d0c85a940b1c7258e4b2a52b3997e32ac8e5948931bd4d5e4c09357256554e6cff8e679cce54e4d4697a6a44332ac8cc9221286233f4c989790ae5b5cb44c5593d975666bc4c08b9732795e5e4c290f117f25c745889796a39325fcb319a12ae775ceca4491c8b27b260c5d5948532795cb6b968982a8833d94a204f879f0e49aa879c98525624124d28943cb177261435198baa1db042408c90eca60f344498356b7972e5adaa7ac30d29e945668ac90f2ab97260409595caa1af50d4988cd792c064c446c38d7922424c528eccd192495637e849930aa60f4c1cc6f91d921ad4b4e65f985d2f664c2abfed7fd25a62612ad6d5ad3291467e67e8d11216941764c28bf920b951eeb188982aee738ecbb95a45839e69127bdcf7b238a51eab5bd88b2ff16916d22915aa4c3260c01d938324c156ae4c08281025256aabf4c281036e5fa2981d3032d6d5cb64be972d233e260470e8e4b1cee0ce4b7e8e909cef25f4b96919f130238747259121299239dc6559969184658c45f18b972a8e4bb4cdc8fd702ba472cb458d39131233ec9a58eb124d23dcc80294651a2242acc958b231eb64aac9d2975d0dbe4764bf38f51130a361c7bf95432d7e61c4ba18b112ba668ac83e534b9c3a467c4c0934b35561234b18897d2e5a467c4c08e1d13122e5c9548b231f9e2f8c5fb93ff1a72472c73b8cab32d2308caa392ed33723f5ca068cbf260233ec7a097e73112344485a8d792bca4764a428bab3116429c793534b9cee3874246897d2e5a503467d9969184658c45f1919f172e551c976898925522c8c7e78f412fce62248e58cab33723f5c65f93011302392c36580a702ba5a2c69c8391238e34449a588430dbe476485a94352c065154ccc848d353166664c2893933325afcb2f938d26b2411c2d49725227654ccaa2987ca553472c73b8cab32d2308cb188be3233e2e5caa392ed33723f5c70e848d12fa5cb4a068cbf26022604890815d255238748cf89811c9a6aac4c252a9a38e393407d898528463f6cb0c97e71b0e4aa2d55daab25564d2270ed19f13022e5c73b897d2e5a34e4b18897f1642387417d82fd277a3dcc870897d2c620a0424683a508ca4ba4871960b326661e4aa89a3f1c924f4c74483951d1a4c8a870d96918462f8caa392ed1f9e3d04bf382f519f662244c4848d1af232accdc8fd72a86344485a95e51c9a47644c294352c066a62be7c23b2f9d38764bf919f1302387473b8cab32d2308cb188be3172e551c97699b91fae2c847e78f412fce550c0ae897d23965cb4246912121c252e46c3924f22c24dcc4c551618852262465f8e4d255143868cf89810826105cb18815d12fa1234b96897f1c3a3dcc8e38843050252145cb8e7721c2361c8b097672ade0edc1dd83dd22764274be8806b2e4a262482386cb1c9a5d244c293c12d3238bc1095161a24235e4655996918462f8caa392ed3372) (ReplayFast.packedGroup 6 0x3dec733525f92fa61245cb8b1125c26194b9a89811316261cc9280a7130a3f7c4e195e72d1254b41408be32092497cbdb897d130a261c4bf86a320924ac477198491302148cce69a511e3e43b47aa93eb13055ede93980772c0a262292fc97d184661245cb95471fb2601ccd197e7130210646558e6f13b2261cd3c80a7164225fc05880ad17ee3f7497b962905024b8469c8bbd24be5edc094985527a64d248cc91dd261250c4af48e76a86332acbc8943130564c448148982b3ff32ac4c2897f0d4669e469c904925625e4477194313056580c73399ff3426694467e84dd2879460e4be898512fe1a8cd3c904925620bd4b4191c71312210c2918e7d34a239a48c1921b28823d52d27c97d130a261cd3c9925014e25fc3518fdf138602b4af396892a5a61244c58981050200b4d27897d1ebe26144c380a712fe1a8caf3904925623b8cb965a4f931201dcd2792731c7e49744ec925f02523cc44218523243549764be897f0d462604d3c925d02be3cc4421852324355a0e4be898512fe1a8cd3c904925620bd4b4191c7108659d2c92c97d30922604c92802d224a4ffc4c45925930e5a24a968c2330922e5caa38fd9300e668cbf38bf71fba4bdc97098652e6a58a44c58be3130269e469c8d7927fe262467e94ed195638e48cf95e5324a32fcb4894893056580c7338d11130e69e469c8cfd18466994b1c97b0b24b25f4a969a79130a412495882f5357625fc351852332494ffe4c2898720925812b44c97d130e69e4b448989074a33f46119849172e551c5888fd9300e668cbf38bf71fba4bdc97098652e6a58a44c58be327fe26041408d39130a4124958922930ae689c4bf8b232992029cb6796692bea491c6888cab2fca32fc7379a8d23965cec95999b31a32580cb97949525ba3df4b468fcb269a63b49735a2792fa26144c386a320924ac4914985730ca5a244c4807734f20e94c24898b13020a049bb96b3344e148cc5d9071304a151ccc780a73425663eb8a8843331d62ee4be89852562261cd138f7f209262ec91493770d46262403b83a53092260414095d52412151ccb88983331639acbf5585592fa5c74c2a97fcad13261c4c290492c0e5a22b9acbe330922e5c7ec89811846260ca4297a8b09361244c48987130a41249589735294961264c5897d130e0e94c24897f014e261482492b131fe01dca04922930ae5acc9d7947b119666cc7d59a691dde6a7cd3386cf252625f4c7f8985130e4124958922930ae69e41d28fab34d2699c36780772d0261244bf80a728f65c5442196b328123d8ca0b52939ffa3e1c949922d0d3e1a9483395310e5e517c2c694daa82f232c958919b0dbe3d44a6d84d1282e671488199a4b36725f482492b12452615ccbf8fab34d151ee4be898531fe261c82492b12452615cafb8077074a51ec15b950f253951ee4be898734f22614c7f947b309225fc0539049256248a4afb98571af234e45f199b318462c8cac592ed248e535ccd197e719fa2fdc9ff93fd02165cbcb2a932d233e579465f94c9162253b45ca8fe12e3a69f4bd997312c0625f44bf898734f2344468c8109292a35e4a648b231a72308c5d5918f2496399a9fec97d130e0e944c298ff00ee61244bf80a720924ac491495f730ae543c766929ca91f4ddca4759b396462eaccd758ff930e63fc8cd8984b1ff6124591958b12fe61945f192ed18462fdc4c28bab335e668c9ff97e731fe5dfe4be898734f2029cd5d986517c6308cac592ed175666bca6b898300ee32fc7ff93052a5a34441d28d391af2626c67e977f275632acc4491cb310e66ccca7948927f95dfe4be8987014e626c67e8fab22426aecc328be31846562c97699af29ae1b7c03b8cbf2a5a34441d2977f2b523a6c7af92272dfe32ac80a82ed277650aa9fed47934c9621e4be8e9b1d3a69e4a9689832756108c0539abb0dbe3ffc1d288cb202a621c37f9ab30eb2403c41899cd2d962354c2b816907ae04f492991eb2afe3bbc43781832d464ff2c43c97d0dbe54b41d29aa528554eae4be842305da4d3c9d59880a8574074a15948f29b55bfe6c38d791a22261cd3c8d3918465bfcd469887260e4c44a44943535725952c7fcc2330922c8cac5897f30ca2f8c9768bab335e668cbf38bf727fe26144be898734f2029cc4d8cfd1af26aecc328be31846562c9768bab335e535c4c18077197e3ffc982952d1a220e9469c91cb20de232cc7f8f5933664cb4ca79a6528f2522465582ed269e5c4cc40594f9f561b7c9588d251a4e48143f687f5116a169c7f3994f11593d664be8983084669e405386df2a5a389426d8eb91d6a41b47a892531eb2523cc7991410e925b2ca0b83d7027a21bc8f5957f0306685ac7fc97d130e626c67e8fab0dbe54b4688977f2b52136c8368f5124a6523c8a0874f0e92505c43498feab5361945f18c232b164bb4cd794d7130e69e469c99b3240a56a470e56cb92fa0e94ce696cb29b158be4be87d50fa6615cce659b392fa66bc611965533665ebcc458b95050258ba712c97d1c3e389417d954eb093261c4c290493092598c4be8987130a3934716898b20926124d3c82f5074a54b4b8890b2acc7544472196629c5b38b44c350b39082148c859908f09be4722716c98525624132bb9c97d05ea4844c7b98f12c1d662e4be8985130e1a8c82492b12452))) (q (ReplayFast.packedGroup 6 0x3d6c8cd8e9513023f6c7ba815d0502522ca6b8f412cf24c5cbf497e722ba5304c9f988924a6615c8808b21327a5a44b9a4f7fb0e228dc46c8fab294a33f44c4953913164ac47bf9043291e4f0caaf897d294a26248219837014e61c446c8983074a262c0a09a152c1e55fcaaf90432a72261c4c59a15294a2624c1b8f7f30e228dc46a88d71306562436799bf12fa3eac1d2898b353e699c94098572772676cd598fe732cd66fe7d5904933f6262c83788cb0d8e66fc7ac9886ab13557c821953913166854c388883146e3dfca52948f130661947d5958922ba403c4be9a792abe2624c1b80a700ee0e944c3898b20920bb49d59a45277254b4b4b9428a01f41bc46594db1ea2646480784d1283555fe4c0815d2cf64e9cabf93491fe659b4ca153c3a5c64f0ca69897d2abe69e44c19539130e262c9a782ed294a2624824906f29b640547a8901d227e3aacc8f9a733101534e83788cb29b640547a8901d09a2534a9e1c97d2abe5f740538d1113060a6c7c4986500ee2f8c1d28c2313023f6c0ae82813526522cc9f94d71e82502cbf39743278544064be9a792abe0e948809746a08754e47698986a91725f44c3904929153dfec3888d511ae2364a5289891f5654e44c392b11efe1cf466a88d511ae3e245d58983131233f44c390432abe25f47af8e9d30ca2f8c65f8fab22420e944c3898b2092308c95888411062673459198571fbe4b6ccd792532a5a4c14a6b8f411dde5b2c8a089992fce073ccf88cab29ca2e549e896fe9eff3dfc4be955f13063eac4c483a5130e262c82492b102823b4c41899cd053660dcd0a9857066e4b6cb07925331e64c149d393811dde53ac4c08f7513321784b5196a49eff4b8ca8b8f551efe3d948f6d55f12fa210c4c198651f560e944c5904925622104ce6897f30ae0cdc19d8fdf25b60a6c92998f32a5a47b48ae956b2d963d4c0e79584b0e369e4aaf897d1f5652944c483a52a72261c4c5904925621b7cc38897d2abe1b7c4c198651f5652944c49539130e262c2118141296e3a748219ab334ae48bc8cd8e9513023dd40ae8281262e5dac7bc522f92fa557cd3c8983074a261c4c59049256248bca969a231da668549dc9746a96f25f4aaf89830282108c36f8fab074a4ac49bf94b70b52188c2d3962f1eaa440c7b294611e3a1b7c76f884128ae41b4757997aa8c325fcc1b9a1528c2583c84799cd066e3fccc799381024e6122847cf1d0dbe423ccbd8eaf0eb961c6c389761203e16a43118ed32c5e029c80999cd0f8e4b6c929952d354a219c43496cb22821bfc80781cf33e22602809c97d074a695c809965b245d3b4e859897ea45f48bc7699208a773262c211904925620cdc96d8ff331e654b49dc504392fa557c4c18fab074a262c82492b1108267344bf833706764b6cd0a98f31e9e58647ad967b227e621c4c05849aad63d4aa52d5f7294952a64be8be3295167be46c99eea94b54e44c3904925625292a9cd55f12fa262cb108982afbb34e4d3cc98b12fa557cd3c89872c42260ab6ecfab2db951e667e94792fba54e2940c97d22ba5cfcb039280aabf557c4c298491dbe25fac24c97d3092262c8218495014a42544c1963b31c23894c4d8988a12b25f44c2898b212a6124aaf94b304ee387c4c4807713060a54b1d803d24a64574cb54e1f930a387c4c58e1b2a765812821da791316410c4c15095a12a262aa5ad6913055410e4be9849014a05b414a9042a12b25f484a9849092a260cc4d94b4aa7725f4b9490492a7542564be90951ffa2624b6b9848a12b4254c24955f306a25f4c2480a5243e0a544c1521f92fa61244c5955f04ee2614b08921ea12b25f44c59849014a09dc84a9445130542564be952d1eca61244c4807713160294aaf8277130a4ac4b9481d703b24254d3c82610cca19ec336825f1c4a0e949a4946329b2455ca2999b5341e3d5a84ac97d2a5a262ca5a89829eaf26047ab8985256241bc46590952472260c7aa858d007a457c7a8906b1efe40e2821c97d2abe612413b9043214654b4c1a555faabe3bd44c4555f931625f4c2484952abe02ccc2b972b25fe38944c1897d3092518c24a80b304ee261495898e1256a41344bf555fae5625f4059955f092a262a995c97d2a5a4cacaaf5aa5aa5a210cd528fdf07314c06c448cbf23964c04bd799df2caa5a4487957359a22502cd32584997566122c26d6031a326132c24c97d162261945f1898b30922e5c97097352d1254b4c9295e7014e270c4c28fdf349e497cb41897d17ee61245cb8981164226144c3897f0d4641249588ee31f6a308caa38fd9300e668cbf38cbf31963f7497b9629050269e469c9a13339a694426e94d513065ebcb96815d290a453cb8e98052f6661748c790932ff6361cd5994fead0725f492f9a4f130a261cd3c9925014e3f7c4e195e72d1254b46119849172e551c7ec980733465f9c5fb8fdd25ee4b84c3297352c52262c4c08d3905ea5a0c8c18d11131233f403b8e692b8e502c65597431c72260ca1a815d29fe4c4292fc97d130e69e4c9280a7164225fc4c28fdf2bce5a24a968c2330922e5caa38b111fb2601ccd197e717ee3f7497b92e130ca5cd4b14898b17c6260469c9049256210646bc8cab1cde497c064817f166e2ef4d2398552332477498495e533fe5a0c688930b131233f4d2896031cd2) (q (ReplayFast.packedGroup 6 0x509cb949aa3252a057421482f5074a64a44be955f243a509c93582812e5201dccc983a52d6639747f98f4f27a650cc7a9997f33c564a6a9a992912fa557cd3c9631243a509c93582812e526a8c94a842905ea01dc1d29a830252690472e91512c7a615cafb99c11cfe6a5c93183b7235a0d941fc8f692a9a5c544be80c93061498eaaf823b24c564a67f999c132520edcb30831721f949aea7b955ea29b25f4aaf83a5284e4534b9481cf22b63fcc15a9a67131610a49c8926b33f54536aaf897d2c6201dc8a69475131625f4aaf9a792c620a04d519295074a0bd4a138feb063e0c8492294ef132e04a47f999c0a8eb25f4aaf8033284e0a04a3a898b12fa557cb188077229a25f4aaf83a505ea00cc20c99552c6249ac140980f0d9e6634a7b8f52a8eb262c0ae9475301e56ac9bd95571fe66952922c97d248a557aab1c97d2abe262403b83a52ac6441c8a55805b5063d74aa68f50a47725f4aaf898b130658842149a831ea638dc8d2923b1d0142ceaaf897d130658c44c5962117566aec59090b312fa308c5f18b9531163f3cd41905d2f5239a4a43980522b142ced5d9a832166557c4be898b130658846119abb16422e547e7958b300e58c45f18f412fce43c45d58bf9216a6314b8e8b11350d42d6aaf97dd12fa2fe44c589832c42308cd5d8b21172a3f3cac598072c622f8c7a097e728d658a4d4190f1175633f468890b5262250d49858d251a4e575c1b587f1292a5f6c5888fc89f2f557c4be89832c622c845ca8fcf131658846118be320ba2fe4ac598071e825f9c8788bab318a5c745889a86a2b32c448ac50b3a33642ca76fc97d2abe262cb108edeb57769e44be9a83014e262c4c19abb2abe69e44be8f9705ea0ef405394bf23a2626c4c45abb930264c44c49abb248e615cbd38fab2452570c9448e80b15f25f4d3c955f297e491c19d833730ae456cc57523ba59e48eaa81cd112a053de694492cf1d0162be4be8e5d315d6a0ed41963113056a0ed3c955f12fa262c4bf80a731362624808924730ae0cdcc1b9abb05ea0ef44c18f9700860a6cd41842931e647447bc968f04320884b6e4e5d9cba25f2a52da7912fa557ca528989074a54e44c3898b20924ac47d5987105ea5c3c4bf8edf2bce3f7cce092332a72261c4c59871294a26249bf8981256241247d5970f23363b4a919d233336e4a449df915d2e7e65fcb409677130204a49e98f5d12fa262c94a83a51d2a0da47e0537fb4f225f4a528989074a54e44c3898b30e20bd4d5292b120923eacb878edf2bce54b473e937f12fe148c90d9a392cca65cc3638f5520d269b2cb9c98b05ea3eaccb98982b473557c4be8fdf05ea0e948ae9a3934ce59e436791b9025251c4cee97ca9dbf261c4c494012656262c4c492b120923eacb878edf12fd5006d3c897d130e262c1d29913256241247d5970f12fe48ccb4995c3336e390c8ae973f28025c54cbf9681090e0edc74a898123364ebcb194e95aabe25f44c3898b209259e47ba8e9512fa557c1408e691e5e260ca7b84291ea64abc1b6821f0446594274ace952c655c3ed3c897d05ea029cb879abb25b561c6d3c955f12fa3eaca528989074a33f4a9c89871316412461192b130ca2f8c03b987125fe029cc1b86df2e3e0a04cda9a7912fa557c4c483a5014e0a0403b9a9313164a547d59049256254b424594c124665a4cb3c996332fe5a04ce9812b1ea6088c4c1999f06da4c0acdace25336a66e49968f5b039e59ec9ca99f125c6543c9299015327a615c8368b232cb642c2cdcda7912fa557cbee83a5014e619414080773526262c688983717c638949968b972a8e4bb4cdc99b52cf656ac8a18d871956502c8e58fdb1fae6a3ab8fc98713163cbcc328be318464ac44c08b9523361714513971f13062eac759906d2a5a4c147ff92531dbe42ac7778b232fce4354c4598412efe64348eb95dcaeff5ea494f97432efe653c74e8eb51d7248f274ed55f13060a6c4c38fff260a466c4c586df1f56349cca792d51d3a4a7c8e2977f026e44fcd1a961927a94bfea9c898725fe3b4ad47da8f1c8966d6d3c897d014e38941d293491e9e66d485b532daabe25f44c5919b0b8a260c8368e4b24a63d3c8ad99f0ae873444ba1932d2fba69e46888d79286a699498893ab2d2143565d599aea5ff557c4be94a5131225fc7bf98651f560e94a9c898713164124958919b1306260497f952d09165304919967932fe04ac9ab8fc0a5ff54e46118b2130ca2f8c4c3919b327a529467e958b25da3f6c7a097e7265a535c4bf8f7f25fe54e44c39871294a16a44bf909b13124124958950f260a19dc86a897d34f254e44c3987120924ac4a5289892a1e19dc982915d1dd625fc84d8fab074a67a4b329015110622348aa94570dfe6a9286ad0d52a2e5f5c26e9216a5ff69e44be97dd2abe6194a9c898723362604a5289892cf204ac6bc919f050261c42d4898313163cbc03b8cfd20924ac497f948b08460504b5a9691294234441219a65041e502c10f8e36a91725f4bee955f1312619403b83a519fa545c9888f5f30566444d2296909f834ac436f85232c5d4d5eaaf897d13120e9403b927d13024a5472f836f06d24d5c7e08f529eff615c76f587192fa557cbee986517c63eac6bc94a519fa2624a9c89871316412461192b113063e24c3888d91efe) (ReplayFast.packedGroup 6 0x542c0598c23014e2c84ac592ed2092508cbf38bab335e4174c65898325ea610494492cf016202b44c594851af2583417699612eb65fe4c458e81172d58364be950b34fa5f748a696112abe029c590958b25da4bd482494230166308cbf3984119fa66bc82e94e7233e57945fc9289259e32ac8e58e8129122e5cb069478b5773a044c05229aa164ac48249228aa1725f4aaf8987039a260ca85898aa1e343c4aaf5611b0ca2f8ad3ed14d197d465ec2b8ff3303e67c485c575bafba5d6cbd9919734fa4c428a6d14d13056a96d3c9aa52c215616aaf897d1a4a502c1a49584a29b557c4be9a792fba45345ca898b2c42261cd5d8b211756622c4c09931131242cca888d79184658c45f1954725da3f3c7a097e728d60e9467e9a8305ea34448088fab280269e44be955f1ef25acc7d59011229a2e544c59621130e6aec5908bab31162604c988989074a5444c898e291af23f3cb1880773506308c6888be31a4a349cd1e99df28163f14b5e8e692f524604a9694c12b865a4c94e93af2d72589cce95401a80254b49828fff2656688cb239773217232ac7778edf2a86417471c9a6524425fe496a9476a80369e44be955f1ef25acc7d590111756262c8a689812c42261cc988989074a5444c898e291af22e54d5d8b211f9e58c403b9a83184634445f195c328025a4ca8799fb275e4174b8a929d32fe5ae41db962733a72c44ce9950931e269128c0d55f34f225f4714940b131645344c09621130e64c44c49181347a349485983a52a22644cb18807705ea688c712839131ee0d241eb9947325a0a147314f7992fa557c4c59621229a261c4c08f793505651eaaf898b085263ccca38f4ead671b74b598fab1d315446aaf897d131645344c09621130e64c44c490b312fa69e4aaf9511015a38a46bc914d172a262cb10898735762c847e7898132622624d418c2305ea3444b1892b9257e5dccc7b8337296246b4c1e8bab31162c44a5495090d4639a47a98f61294954264be955f2fba5884611963117c6551c9768fcf1e825f9ca358cab2a8633f471c919f2bca622c4c48077074a261c8788bf92a1257ac910919924fa60ac68c96031cce57848ec8d272bae40dcc9c55eb92fa557cbee96211846261cb188be308d611a41a68d25286a580c73395e11a324884af597f8aa23557c4be97dd13165884611963117c645345ca954725da261cd5d8b211f9e3d04bf3946b3506579c4c0952d2a224174b148bf9070a35e4c988cfd13120bd468890f1175642ccc4592bf2ca63d6cc0a90d12512170c2c6910b1f2e4f4ccfd97ef26de2c4434a919f307a4844a588eef0d4e5794a848cab24421b3c7ea88cb233260ac43b94792c063be4bc1918b1cce67d47bd5653aca6557c4be898b2c42261c8a68981350654b49c0954d33f94e06aaf897d13165884b18914d130e6a0c4c0952d3262589c1c29011131202c471483a522b6674c7bc950eaca7557c4be898b2c42261c8a689813262262485992bf02826a0ca968385016202b41d2965322b64e047a798f31eea554c8088fab2b863d44aaf897d229a262cb108e93130d3d467a8961721d64574cbf8e5f2475594e4be955f131658848a6898735062604aa699fda0da67f2714d55f12fa262c8a689812c42261cc98898908520bd401d8e292ca6171451385c3216666b48d290fd2bce4afc71394391eba478a87ed55f12fa45344c59621130e2604714965332622624214803b1e5e43f403b83a52705478ea9a91e29c5345344658980aca769e44be955f2ca625f4aaf97dd229a2e544c59621130e6aec5908fcf184667dcb188be31756622cbd48981326226248598e291c56510c8e58f5f1af2551c9768f412fce51ac67e8d11242248746559205282a38e4a1a95e52c06399c7bd91991622618ab29d653229a262cb108987130264c44c490b3028243d401d8077074a6a0c21482f5270638ec93090fd2c4e46940b498f31fe6553c8e893532a5a210c82390112c9e53a2b29d55f12fa45344c59621130e2604c9889892166594c7ad981521a216349e994b10d9e223c43b5653aabe25f44c59621130e45344c099311312579c7af9a8305ea389c19b921d2ca660147479377259e4f8428f99fd2a5a5e143eb903b2111389e4be955f131658844c3914d130264c44c490b3257e02b40a08e2b1c52389c17a98f331ee54b491d521d92fa557c8a68981131658844c39931131242cca5886cf1f566462c02c97d2abe262cb10914d130e60144c05037a06e25f28a6d55f229a2624c4d921ca29b262c7d5897d34f2557c17a83a5229a54b4a139a23085258c490e99ed2022396c85c985733824a548d6989b02ba5c24ce184692cc246ec9b891c7062e408a72dc97d074a457472d8ff31e9e39d4d33514db4f225f4aaf963102ba10a417a8077074a509c140914d33f64574b039679025204ac7f999c132fe5a04d33991129ee557ac88d9111ea6456cab1924506ce39d489c91eaa29b557cbee897d2c42308c8a68cab2c6262bc590958b17c64bb497a8fd702ba10a403b921d284e0a04b9490493326508cbf3954324d6502cd518e23313633f45d599af20ba39bc71c93111a2250d2711c97d2abe0cdc71182f50502583ca58966d2e721b3c8f4915122ba5b9a737ce6f2a0569f6c15989b19fa69f2d51da7912fa557cb188281243a)))) (q (q (ReplayFast.packedGroup 6 0x5f9ca6b95e7016226241d2898b19fa4c1433489832caa539c8cf8fab262260ac420906f0dbe4044b4893d32fba5844d3e914d12fa542c4c580a70166308c59097f321aa19a4b2a8cfd2b164bb47a097e729ce535c8cf931130565a44837897f2aba56aa9e9d3d31fe60ad4d33955d34b6480c7748f752cc95956878897d2c222c8482e9655294a436cc0b4e4392fa542c80897f313162624721950f325e4f4cad58fab2b864ebac97c97d131201dcc9757f3ac2269f48a6897d2a16029c590958b25da25fc0598c2319fa5fcc35186a10d4e2eaca1199af2fce535c82e94e7233e5a74b6c955f34fa58448a697dd2a1625f40598c23014e2c84ac592ed12fe5fcc5d599af29ae33f435194232fce4174a73919f130635e4af291a51316050421194f11956472ca449a2d33ee38dc0ae8b9531165fe4bc89478b45b4534a85961112fa69f4bee94f119fa02cc61180a71642562c976897f2fe61a8ca1197e7175666bc82e94e72d2260acb0194d7233e35e4af29a2d34fa557c4be97dd229a5844a8589892d3a0cdc4c582fb257e59b467e80b31846029c590958b25da25fcbf986a328465f9c5d599af20ba539ca7896913056580c4c1814129ae467c6bc95e5234a344468c928934fa25f4b08950b229a5f74053897f10821a8c0598c2316422eaccd7905d195652248e5958b25da535c67e94232fce539c8cf8d792bca26248238e4f1ea61b7c7b19061206e5e5cbc89478a5135f1c9449a7d2fba4534878950b2abe25f4b0880b329e2029c4bf97f313061a8c6118b21175666bc82e8cab2912472cac592ed29ae33f4a1197e729ce467c6bc95e517f251e4bc883e72e3a671c5889a86a513502caf08e66b45b349473395e11a223462b6cda7d2fba4534a85897d1f56262419b8f5d19fa539c03b83a5262260ac42090112d220ad4b6c9a6721724ddcd16950b229a4a24a9a94db2f36137c8e65a2daa1e4c146889435345a22bc46a901ea9e3542c4be955f229a2624b4e833713160bec95f966d014e25fcbf9898302821a8c8d280b1015a01dc1d282b52db24db4b1b846908d61b8442094f12252557c4be9a792a1653c4053897f13125a744c58077066e5b642358469074a0ad4b1b97f31306108c0a082fb0d46469471e96571c6e5f3c72095b508220fec8e38fa1248607fc9395129a2525c0c92190471c9e3ea423c90611ea602241b4931f325a3e9ca9254f1aabe25f44c4969d13160e9419b80772db25fcc4c18423028246940f994f11c7a595c93954f1b4fa557ca85897d2fba4534b0880a712fe5fcc4c1898b2d3a262419b91cb074a0ad4b1b8d11257e4db417d966d0846050467e80b318462c84ac592ed0d46508cbf38bab335e4174a7398cb29e22e54c4599572c06575c9695957b4fa5f74a85897d229a5844053897f17562c84c4580b31846562c97699af29ae33f435194232fce4174a73919f1af257948d28e6732ae3464ab097f933a25254ad68e5928ce5c82aebd4352be65fe2cabc97d2fba43c4b08914d2a16029c4bf86a317f22eac59080b3184633f44c495e132ae349caeb9335206e5254588918ead3b2c44b4e97f32a16557c4be961121e269f48a697dd014e25fc4c193d30276262c05698f30162456c0598c231642562c9768bab335e535c67e86a328465f9c82e94e7233e35e4af28bf9234a619cb3d842327466a1c71b971d2f665cc4ab096031cce502caf08d111a31619ed3e90f12c2245344be950b1eb6029c4bf80b318462c84ac592ed175666bca6b86a328465f9c82e98cb17f25d6c7d5971d30ce4044ae18e80ad3b557cd3e90f12c2245344be950b27a63d6c058915b014e25fcbf980b318462c84ac592ed175666bca6b86a328465f9c82e98cb17f254b4b4e8b11237e5d6c7d5971d30ce6a1c8089234a37f542caaf897d2c2243c4d3e914d2fba262c05680a712fe260cc7993d30166308c590958b25da2eaccd794d719fa1a8ca1197e720ba539c8cf8d792bca2fe48df57f39622557c4be961121e269f48a697dd13165fcc4c180ad20ee35e40598c23014e2c84ac592ed175666bca6b8cfd1e825f9c8b9905d29ce467caf28bf931e64f4ca9691bf2abe69f48789611229a25f4a8580b31846029c590958b25da5fcc5d599af29ae3d04bf3917320ba632c5fc907727a63d6c058915b2d3a25fcbad8fab2e3a619cd439011246946feb3d91bf350e32acb8e91cb29125e44a3c5235b3e248d49bb8e80a2e7542c4be907727a63d6c0538ed2a0ef25f405997f32bce41dcd3c897d229a5844d3e97dd2a1654b49828fff1316260c68882fb13120cdc8e388430166308c0538b212b164bb45d599af1e825f9ca6b95e719fa1b7c8088fab34b65294774905d29ce467c8b993912a1669e44be955f2a5a262c17d8989066e471c1d293051ffe5a744c18d112bce210c05390110dbe696ca529173056a58dc7418fab34ce48d403b96d908d611a4774897f257e0504211990524824db4be5898126e20fbc43c858d2f8e41b48239214a7234c4480f943511b22354d1693912b6145ced3e897d229a43c4b0897dd1af202cc61180a71642562c976898b175666bca6b8cfd1e825f9c82e94e7233e5794c658bf905f6260ca9692b32d22580c9888d191cce40a48b957f392fa029c4bf897d2fe6542c94492cf357645344be9a7d2c22) (q (ReplayFast.packedGroup 6 0x308c7c497e7308233f4a73919f31963444af38989074a5c54968913f17565864c4593112bae5d6ac32d55f2c2261948a697dd20223444a96898b19fa26245d59a1531163fccc0f97f92b0a5584969984ca3fb4534878950b34fa58445918b95184654b47c497e731962fe4977984123fa5d6a725da7d2c2243c44be955f229a5b7c4bf829b2a5a2fe4977898b2c42308c7c497e7308233f4a73919f1c9647d4aaf950b12fa3eac8089197131147d6d3c897d2abe5f7468895e713120e944c5971525a244fc8fa96192816435aa42c97d2abe5b7c591952d131658846118f892fce2604140948502ba35e48e58bab26f55b7eaaf897d13165884611952d1f125f9cb6f4f899f12508ab6fda7d2c2243c4bee955f34f225f44c59621184654b45fc92ef2dbe58a467e94e7233e579c4c48077074a472c5d598fb050252140ae8d792b9643c4aaf897d2fba69f48a69611131263ec4c59621184654b45fc92ef2dbe58a467e94e7233e632c68895e720de4c44a7692b2ab974dec59098373526392cae593112cf658649a480fb23a1572ed3e914d19fa539cc658d11256650d4ae5940aa6f769f4878897d2abe58448a697dd13165884611952d17f24bbcb6f962919fa539c8cf95e5319634445cb988b2ff2558496993191a32580cae5937b232a399a837c97d229a542c4c4906f2a9a54d4aae9481219e262c0ae86df2bce01dc1d28423113a5874cd598beb1f7557ca85897d229a58448789a7d2fba2eac8e5898b2c42308ca968bf925de5b7cb148cfd29ce467cc658d1113022e54aa68d7911963eac83795e5290254d4aae858d31f63e7cc4b8b1125c26a1c4be90f12fba542cd3e914d2c22553483795352aba52048678f5b1f5654b45fc92ef2dbe58a467e94e7233e632c68895e713120e94ac1955f12fa69e48a6898b131260dc9a490110dbe579c03b83a5342a2274aa78ff32c3a530493e85592919560e988975b256650d4bfc95832be56a1e5909a872e3a5eccab092d328f23464b0193311cce67d4805552d92fa557c4c5952d184658844c1552daa5a48a4a428982a453542ca96898124524c147ff897d1316262495883a5294a2efc5de85e10bce521cb5e907f25f64b52a52d4a50dbe58ba914d22930ae521cb5e897d2a164124958898900ee0e944c586df294a543cb17910324f954b6a96961134fa453467e92d722ba494cbd48f891e82535cbf394e7233e51acd3e97dd19fa5eccb9896031efa35e48a69a7d2fba557c67e97b32e62580c4c1956113164c647e993151b0e050421197dd2a16557cd3c897d325e399c4c195e7131201dc1d2898b1a223464af08d251a4e3f1436f919b1da647b4a2898372e2a4a74c7992b71d9951aeb0892531f1251ac96b95e719fa26244c08d7929da6522a96d52d172e2eac7bf9ac2aa5b2eac970525397563c8a8aed50b34f24b5c82492b12bce262c67e898922ba35e4a8792532a5a615c5d58f891d663fbc6558fd7329266bc7ed8f7f16456526b0897dd239632ac7a097a92fce652498c54a5aabe187c28d94a4a5af3eac96b99cd21b625f48a6961130ca557cd3e898905023eac89092b12bce01dc1d2898b19fa260c5d58f892c4205747bf897f16466a4c14d99af30f666ac8e58f4129ae4a7cba98cab29d64b8cb7f50db972e436cd3c897d2c224534aaf8989074a262caf386df28a25c541e0828100ee6a4c5cb954725da4ac44c18fdb02ba0a6c7a0946b29ae5ea494f97e733de542c4be914d2fba262c0ae8d1113121b7ca28828120924ac403b83a519fa3a6c7b0851b20c21fdc93e96372982602498059efa94a187c30d906133de64fca058e7b2a16453482492b1131633f44c494c12e8539ee93e929d1cf64d5a96bd865172a26045d58f7f25ad436e4be950b30ca25fc59086a31756529486d961aa8a3615ca2859cdaabe542c4be8fab256226241d2898b339a615c19d9aa521720bf49a4981f33e15146aaf92b128a2613ca524f7f92fa69e4a85919b0dbe4ac4af3898900ee0e944c586a31efe5294b8a8ea11d366abcb408e8126ee494aaf3c97d2c22542c4c48077074a262c05980a72bce308c4bf8b212fe63cbcc1592bf1082260c5d5842321361b7c8088fab274e26045ca85c30b8a63e4c4591eb20da233485c9a9f1dde5a04cbf9a670d9e6464ac58e7d1e22682caee4e7daff239f4b79558ba29a5844a85897d34fa5f744c483a52fe6262cc1592bf1306108c9d3898131f23eac80885c30b8a41b485c9a671e5e47ac6bc80b31846029c590958b25da4354a6b8cfd1e825f9cb2a94e7233e57941849318a74f69f48a6897d2fba557ca85961113165fccc1589831af202cc61180a71642562c97690d529ae33f47a097e72bce5954a73919f2bca3eac808842302822eac95f80b1015a59eca4293a726923d7481495cf2a5a4c64ae193af2a1625fc42090490d46684ca5298251db2464a9d7d3af2d6d4c66d3e914d2fba5eccab097312c064c6473358f987020e14c7c5655ac22542c4bf905d0d465952c15c97d34fa5844a8597dd229a60ac0598c23014e2c84ac592ed2fe643547a097e729ae33f4808898317563eac83795c3275e26045cb993d290a622cc6594e72eb65fe48cf90492622390ca5a582bac2269f4bee914d2a1625f4053897f213602cc6118b212b164bb4bf990d51e82) (ReplayFast.packedGroup 4 0x262cb108c231f125f9cc208cfd29ce467caf2897f0536579c4c490c134423d4ca4a992d2ff211a4c9793189f57557c4be96df12fe262cb1095e7131201dc1d28fab33ee00e4b0c91fd05026a4a7d5da7d12fa4534b0890f12fba557cb6f897f053654b45fc92ef131658846118f892fce610467e94e7233e34447d588d9327e69f4aaf97dd2c2225f48a690f11f562eac46c952d17f24bbc4c5962118463e24bf3984119fa539c8cf8d792bca5b7c4bf829b131260dc5918d11342a5864a75960f23d668ec8e599f5281650d4b018e672bc22c4468c9a752715472e4be9a7d229a43c4bee961134f22eacc45952d17f24bbc6118f892fce610467e94e7233e35e4af291cb3196579c4c483a513166194bfc9715263203b4a7a593fa62250d4a0599f5327e47f27d5da7d12fa557c8a6961121e25f74a85952d17f24bbc4c5962118463e24bf3984119fa539c8cf8d792bca52147d591cb2dbe2c8c4bf90110dbe632c7258b9525a2615c85c9a9f1dde575c4be914d2c2243c4aaf97dd053654b45fc92ef131658846118f892fce61048cf8d1120b620fc418910f221a677ca7590d6a0b74534aaf898b20b644fc75c96193051575e5df986523f94b468a690f134f225f4aaf97dd2a1669f4b088e4b172a5b7c591897f2a5a2fe4977898b2c42))) (q (ReplayFast.packedGroup 3 0x610467e94e7233e34446bc8fab02ba69e4d3e914d21e25f74b08897d2abe542cb6f8b2313163eac0ae8b95290a2624af3897f1756622c797952d17f24bbcb108c231f125f9cc208cfd29ce467c6bc95e5119601dc1d299f7021600e48fe97f91f0e688498c95712ae969e6d3c931123fa67d4b705a79b4fa453487897dd12fa69e4aaf96112dbe2c8c4c5815d172a2eacc45897f131260dc0b493492bce05c48e883b92a9e0ffc24584871fe663cca968bf925de58846118f892fce610467e94e7233e579414d81412cda43040cd80f5177a5f1cbfc83ef26da4c62860da7d229a43c4bee897d2abe5844a968bf925de) (q (ReplayFast.packedGroup 1 0x626ca855611930658444be955f2a5a262cb108c2334fa41745d58f22b4fb69f48a6961121e2557c4be97dd2dbe54b45fc92ef131658846118f892fce) (ReplayFast.packedGroup 0 0x2c22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00080a000000040001000000000000010084000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00080a000000040001000000000000010084000000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00080a000000040001000000000000010084000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 86, 91, 100, 156, 174, 205, 207, 215, 229, 231, 234] 0x4a00080a000000040001000000000000010084000000020000000000000 hsat ?_ (by rfl)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
