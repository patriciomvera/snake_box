import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1101e9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x123896)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7a0d416825)) (.fork (leaf 0xf21d42a835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x106605262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23dc798d7)) (.fork (leaf 0xe21b43284d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12a8a4)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb4561234)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e635270)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1121ef)) (.fork (leaf 0xe21a433829) (leaf 0x145683504))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xe0dba24c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023fc4087f)) (.fork (leaf 0x10817b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2102202402803004)) (.fork (leaf 0xf61dc39863) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xfb5ef3dc)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc4d82302)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12de54278)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 1 2 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee19c23827) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdbdb024a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xf61cc1d833)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x10ce12266)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xfe1bc3384f) (leaf 0x149862))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf3de0258)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbd5732e4)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x125e44274)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d61b435863) (leaf 0x14585a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac668cb)) (.fork (leaf 0x13224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x116e2626c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0xda1341680d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xca15426845) (leaf 0x130830)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x121812)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x134e6227c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ce1a433847) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x124898)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x7a0ec1682b)) (.fork (leaf 0xf21dc39837) (leaf 0x150870))) (.fork (.fork (leaf 0xd613425843) (leaf 0x109e0c416)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10716d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12b8a6)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb8569236)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12263d272)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xe21a432829) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe35bf37c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2022043c861) (leaf 0x15787e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x14620c11803)) (.fork (leaf 0x1e61ec39833) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xfe5f525e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc8589310)) (leaf 0x17a2844e89b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e8cc)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [77, 80, 94] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3945686d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12681c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x134838)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x5702e)) (.fork (leaf 0x1021c437851) (leaf 0x14a864))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf7de825a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xc157b2f4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x129e4c276)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x129822)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738e3)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7e0dc0f817)) (.fork (leaf 0xfa1d439835) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x122894)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x137e6827e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3ac658ab)) (.fork (leaf 0xee1bc34867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd5da4246)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x7e0dc17827)) (.fork (leaf 0xea1942a835) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x108e0a264)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1da1b43284d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee5d5254)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0xb6565234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x139842)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d21e434867) (leaf 0x146685508))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe25bd24e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15687c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e61dc39853) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xfcdf225c)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc6d8623e)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 1 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xdcdb224a)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xda19426845)) (.fork (leaf 0x1021e43b869) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x10de14266)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x159eac556))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf5de4258)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbf57723a)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13b8c6)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc72875)) (.fork (leaf 0xde1ac3182b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe75c7250)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x19226444809) (leaf 0x63e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11862926c)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7a0d40e815)) (.fork (leaf 0xf21d439855) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1025fd3f8)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xce595242)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xce18c23827) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd95ab248)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x720dc1a833)) (.fork (leaf 0xee1cc33837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023e47b8e9)) (.fork (leaf 0xde1ac3384f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xba56d236)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d21e434865) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe45c1380)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x18622c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11562326a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x15222414809)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xff5f73ec)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xca58d240)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe619431823) (leaf 0x133e6027c)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac738cf)) (.fork (leaf 0xd219c32849) (leaf 0x144681286))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdfdb824c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xee1cc33863)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x110619430)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x6b056)) (.fork (leaf 0x1e61ec3a873) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x12e82c)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc357f23c)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12be50278)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xe21b43584d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea5cd252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xb255d2b8)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xea1cc2a835) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1318b2)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd1d9c336)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x140850)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 21 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd4da2246)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x15a29416825)) (.fork (leaf 0xfa1d432835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x107607262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfa1b43284d) (leaf 0x14785e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xed5d3254)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb5563234)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11f637270)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023c4778e9)) (.fork (leaf 0xf21a433849) (leaf 0x145e84506))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12781e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3544e895)) (.fork (leaf 0x1021f43685d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x111e1c436)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61ec3b873) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfbdf03de)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11f88e)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13d8ca)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 4 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce19c23827) (leaf 0x14167b284))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xdc5b124a)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x20230440841)) (.fork (leaf 0x108177) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x10d613266)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf4de2258)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11d80a)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x126e46274)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d61b43582b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xe6dc6250)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x19224444809) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11762744c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x101dfc260)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xcd593242)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13f8ce)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 19 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee19c31847) (leaf 0x13de74282))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd85a9248)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf61ac1d82b)) (.fork (leaf 0xfe1dc39867) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10a60d418)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ee35c5b877)) (.fork (leaf 0xe21bc3382f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf0dda256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xb956b236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12363f272)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21a432849) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xe3dc037e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x12622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x114e2226a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x12222408809)) (.fork (leaf 0x1e61cc31833) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfedf63ea)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x120890)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13365f27c)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xe21a433865) (leaf 0x143856))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd219c32863)) (.fork (leaf 0xfa1ec3583b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5d03a)) (.fork (leaf 0x1021c434831) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf8dea25a)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x11e88c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13c848)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x14685c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe95cb252)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb155b2b4)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xea1cc32835) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x103e003fe)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd159b244)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x13866927e)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d638c6586b)) (.fork (leaf 0xee1a433827) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd65a5348)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea1d432835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10960b414)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da1b42682d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xeedd63aa)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x11b806)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12163b272)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d21a433829) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe2dbe37a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394568a5)) (.fork (leaf 0x2022043f879) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x11620c05803)) (.fork (leaf 0x1e61ec39863) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12f82e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc758730c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xce19431843) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b324a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xde19c27847)) (.fork (leaf 0x1021e434839) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10e615266)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x4f01e)) (.fork (leaf 0x108a0f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12d8aa)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc05792f0)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x10c159) (leaf 0x128e4a276)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d61ec3786b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe7dc8250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac728e3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xc214426811) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x13a2540e815)) (.fork (leaf 0xfa1d439865) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x102dfe3fa)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcf597242)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13766727e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 14 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce19c31827) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12581a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfe1dc33837) (leaf 0x1518f2))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1338b6)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x110a1f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12c828)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbc5712e0)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x125643274)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d21a432829) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1288a0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de39c678c7)) (.fork (leaf 0x18624c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13683c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xba1340e80d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14c868))) (.fork (.fork (leaf 0xca13424845) (leaf 0xffdf83ee)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xcb58f240)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13466127c)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d21a433865) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe05b924c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x2023e440879)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x110e1a432)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x73066)) (.fork (leaf 0x1e61d439863) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xfadee25c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc3d802fe)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12ce52278)) (leaf 0x1da394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0xda1ac3284d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xeb5cf252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xb355f2bc)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xb215429815) (leaf 0x1388c0)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1422741081d)) (.fork (leaf 0xf21d432855) (leaf 0x14e86c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x105e04262)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd2d9e33a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x139e6c280)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1111e9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd45a1246)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xda19416825)) (.fork (leaf 0xfa1d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x106e06262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21b42682d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xecdd2254)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb4d62234)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11ee36270)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x114a27)) (.fork (leaf 0x1d21c434867) (leaf 0x145e84286))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe0dba372)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1021f43d86d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x111e1c268)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x610a212422843084)) (.fork (leaf 0xf61dc39853) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfbdf025c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11f80e)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13d84a)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce1dc33847) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdbdb035e)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1722dc1c837)) (.fork (leaf 0x104177) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ce12422)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023e460881)) (.fork (leaf 0xde19c2782f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf45e1258)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbdd742e6)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d61ec3686b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x104139) (leaf 0xe65c5388)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac678cb)) (.fork (leaf 0x15224444809) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11762726c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1308b0)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x121892)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce1a433827) (leaf 0x13d673282))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd7da8248)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7e0ec1782b)) (.fork (leaf 0xf21dc33837) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10a60d264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ee39c5b877)) (.fork (leaf 0xe21bc3584f) (leaf 0x148860))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf05d9256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xb8d6a236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122e3e272)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d21c434865) (leaf 0x148689510))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe3dc024e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x20220430841) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x114621440)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x18620c21803)) (.fork (leaf 0x1e61cc31853) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfedf625e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120810)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xd619431843) (leaf 0x132e5e27c)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdedb624c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x20238440861)) (.fork (leaf 0xfa1ec3983b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1348b8)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x5b036)) (.fork (leaf 0x1021c434851) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf85e925a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x11e80c)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12a64d276)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1298a2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xb0d5a2b2)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11ae2e26e)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13e25c0f817)) (.fork (leaf 0xea1cc32855) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x107147) (leaf 0x103e00260)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd0d9a244)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x137e684ce)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1a433847) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd5da4346)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xde19c17827)) (.fork (leaf 0x1ea1d432855) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10960b264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xee5d53a8)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xb6d66234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1398c2)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d21a433849) (leaf 0x144858))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xe2dbe24e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11361f26a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc31853) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfcdf23e2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc758723e)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(inc h 1 7 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdcdb2362)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xea1942a845)) (.fork (leaf 0x1021e43b839) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10de14426)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x87)) (.fork (leaf 0x1de1bc2782f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12d82a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbfd782ee)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x128649276)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d61bc35863) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe75c738c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc6b8d3)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x118e2a26c)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xba1540e815)) (.fork (leaf 0xf21d439835) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x102dfe260)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xced96242)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xda19431825) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce19c31847) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd9dac248)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ee1dc39837) (leaf 0x151872))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x133836)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023e47a8d9)) (.fork (leaf 0xde1ac3382f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf25dd256)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xbbd702de)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x124e42274)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d21a432849) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x128820)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c678c7)) (.fork (leaf 0x14624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x115623444)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19222424809)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xffdf825e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xcad8e240)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x133e604be)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 7 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3ac7386f)) (.fork (leaf 0xd219c32829) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdfdb836e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023c440871)) (.fork (leaf 0xf61cc3583b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x72064)) (.fork (leaf 0xea1cc31853) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x12e8ac)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0xc357f2fc)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c651278)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1b435865) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeadce252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb2d5e2ba)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x138840)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea1d439835) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd212423809) (leaf 0x105603262)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd259d338)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1408d0)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd55a3246)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xea1941a825)) (.fork (leaf 0xfa1d42a835) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1328b4)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xda1942682d) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xeddd4254)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb5d64234)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11fe38270)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21a433829) (leaf 0x146685286))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12789e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x13583a)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61dc39863) (leaf 0x14b866))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfc5f13e0)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc658523e)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdc5b1360)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xba15426845)) (.fork (leaf 0x10a177) (leaf 0x152874))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x10d613424)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x85)) (.fork (leaf 0x1de1bc3382f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf55e3258)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11d88a)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13b846)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61bc35863) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xe6dc638a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x15226444809) (leaf 0x2bf))) (.fork (.fork (leaf 0xc214426849) (leaf 0x117e2826c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d439865) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1025fd260)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xcdd94242)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13666527e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd8daa248)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1622b41882d)) (.fork (leaf 0xfe1dc39837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x112a23)) (.fork (leaf 0xe21bc2782f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf15db256)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a844)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21a432829) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe45c124e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x14622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x114e22442)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1322240c809)) (.fork (leaf 0x1e61cc29833) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca13422843) (leaf 0xff5f725e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc9d8c240)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13365f4bc)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf21a433865) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xea1cc32863)) (.fork (leaf 0xfe1ec3983b) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110619268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x6a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf95eb25a)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xc2d7e23c)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13c8c8)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe9dcc252)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb1d5c2b6)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11be3026e)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea1d439865) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa212423809) (leaf 0x131832)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd1d9c244)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1386694d0)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 20 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x141852))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x124818)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x620bc1682b)) (.fork (leaf 0xf21dc39867) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x109e0c264)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12b826)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xb7d68236)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121e3c272)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xe21a432849) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe35bf24e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2022043e879) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x113e2043e)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12620c09803)) (.fork (leaf 0x1e61ec39853) (leaf 0x160eba572))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12f8ae)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc7d8830e)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13165b27a)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394668ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdd5b3364)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xa213c2684b)) (.fork (leaf 0x1021e42c839) (leaf 0x153876))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x10e615428)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5602c)) (.fork (leaf 0x1021c43786d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf75e725a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc0d7a2f2)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12964b276)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d61bc3582b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc728e3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1378be)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xea1541a815)) (.fork (leaf 0xfa1d439855) (leaf 0x14d86a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1035ff260)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x122814)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1376674cc)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ce1bc33847) (leaf 0x142854))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdb5af24a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee1dc33837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10c611266)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xde1ac2782f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12c8a8)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbcd722e2)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x125643484)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe5dc4250)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x18628c41803) (leaf 0x2b7))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1368bc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1005f93f0)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xcbd9031e)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1346614c0)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xe21a433849) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe05b9370)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023f44087d)) (.fork (leaf 0x104a07) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x79072)) (.fork (leaf 0x1e61d439853) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfb5ef25c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc4581300)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12d653278)) (leaf 0x1ea39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1141f5)) (.fork (leaf 0xda1ac2682d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12a824)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11a804)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11de34270)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x14227c1081f)) (.fork (leaf 0xf21d432835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb212422809) (leaf 0x105e04406)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x123816)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13a66d280)) (leaf 0x3d03e0780e91cc32054068))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b7c5c94f259dbe2e42791cedf171d3c8676f8b8c9d573aac5544f1f9d562a9a78eceab15493c6e7558aa29e333aac5504ea79d4e2a6a78bcea715313c567538a969e273a9c54a4f119d4e2a4a756cead14f93c3e7568a7a9e1b3ab453c4f0b9d5a29da784cead14e93c1e7658a6c9e0b3ad450c4f039d6a285a780ceb514293bfe75a8a129dfb3b044fb4ebb9d76279a77dcebb13c93af675e89d89d633af44eb4ec593923b1475889ba9df33b144db4ef7914e1ada77ac8a70c093bce45482f09de3229409d4eef9152024a776c8a501093bae17286b511753ba645e88831dcf1b1c3f04ee581e222b2771cba717523b8636488b89dbf2e247488b8a9dbb06f44584edb915a010c1aa8d9501e13b6602688b09daf01d40364ed58f5e1ec47424ed3866e364419f4ed1915e18d44a186329d9f27bc4f88ecd8b1a020c45b4e358b3222e2756ca711d1e29ca753ca8f15223aa6458815302aa22cc30788bc9d6f29fc4828a809d672aac5568eaf830222c2755ca9d1d2e2a7a75cc5bb018222d2764ca5d14b623f45184e33948a038c5234ecb9d96295c5228a471d7e3b2c7618eb514ae38cc5048a1914523b2c75a8ec114ae38cc52c8a3d147e28c45128a171d92281a75fc8fb143938ce5238a4513fe23cc5004ecb9d9638cc75a8a1b1d86283475f89fd1d7627b475c8eab1d5e3acc75b8ea91d4e359c6b2897c9d4f3a9c4c54ea99d52266275bceb713453ace75989b09d5f3abc4e04eab9d56274275cceb913bd38ce75a8ec31d823aec75e8a2d145e287450c8a09141627fc50089f913ce27647198eb11d5a26e44dd89b5135238d44d34e339392270c4e280eb1c653b2e75a8ec31d8229045218a311d8e28a450c8a0b1d9327dc4f788ed13e13b1e51888f714393b1676289a51d16269a762cead135138ce2ed88ac9d6b283c74a8a109d873b0475f89fa9d833b047618eb51d623ab44e589cd138a26e44dd89b5135238cc4d34ec39d7a276a760cebb13d13afe75f8ebd1d72277275fcebb13d53af64e98e9313a93aee4f08e8d13c53ae67558eb5139d3aae7578eab137d3abe7598eaf135d3ace75b8eb313413ade75b8eb91aca358c4bd4eb99d4e262275bcea9132d3ad67558eb113793aae7578eab13593abe7598eaf133d3ace7598eb51ac635844bc4eb59d4e261a759cea913293ac67558ead13553aae7578eab13393abe7578eb11ac2357c4bb4eb19d4e2612757cea913253ab6755899b1d5a3abc6ae8d5b12e53abe75389809d5b3aa44c74eab9d563ab46af8d5d12e93ab675389829d572644754c8a913193a9e452897e9d4b00244a0800a9d47002449f800a9d43002449e800a9d3f002449d800a9d3b0024499800a9d370024492800a9d33001446d80069d2f001446c80069d2b001446b80069d27001446a80069d23000446980029d1f000446880029d1b000446780029d17000446680029d1322ac45388c69d0f22a445288c49d0b229c45588c29d07229445488c09d03002c45180089cff22840054e7d9136002a73dc899001539e6424800a9cef211c0054e75908a002a739c78f001539c636a80069cdf1b4c0034e6d8da2001a735c6cf000d39a636680069ccf1b2c0034e658d46000a731c6a10005398634f800a9cbf18640034e5d8c2e001a72dc615000d396630980069caf18440034e558be2000a729c5ef000539462f680029c9f17ac0014e4d8bd2000a725c5e7000539262d280069c8f168c0034e458b42001a721c59f000d39062ce80069c7f16040014e3d8afe000a71dc57d000538e62bd80069c6f15c40014e358ade000a719c56d000538c6003856b000938be0038569000938b60038567000938ae0038565000938a600385630009389e003856100093896001855f0001388e001855d00013886001855b0001387e00185590001387600185570001386e00185550001386600485530015385e004855100153856004854f0015384e004854d001538462a480089c1f15140044e0d8a860022705c52f0011382629680089c0f14ac0044e058a520022701c4b50011380625980089bff12c40044dfd895e00226fdc3c7001137e618380049bef0c140024df5860600126f9c301000937c617f80049bdf0bf40024ded85f600126f5c2f9000937a617b80049bcf0bd40024de5859600026f1c2c90001378616380009bbf0b140004ddd858600026edc2c10001376615e80089baf0aec0044dd5857200226e9c2b70011374615a80089b9f0acc0044dcd82d200126e5c167000937260b280049b8f058c0024dc582c200126e1c15f000937060ae80049b7f056c0024dbd82b200126ddc157000936e609180009b6f04840004db5823e00026d9c11d000136c605580049b5f02a40024dad814e00126d5c0a5000936a605180049b4f02840024da5813e00126d1c09d0009368604d80049b3f02640024d9d80d600026cdc0690001366603380009b2f018c0024d9580c200126c9c05f0009364602e80049b1f016c0024d8d80b200126c5c0570009362602a80049b0f014c0024d8580a200126c1c025000136060028023000d35fe0028021000d35f6002801f000d35ee002801d000d35e6002801b000d35de0028019000d35d60008017000535ce0008015000535c60008013000535be0008011000535b6000800f000535ae000800d0005) (ReplayFast.packedGroup 6 0x22ec1e8847d07f93a9e21588bc9ef704dc7bd88ae9d571c243828e849d6f2fe41b28bfaa113422475b8eab1d4e3c3c5468ead1e0a3c0c7658ec11d863ad45368a5b14de28747638e3314ba17344f84e3393ee282c7198a1d14ba296c4ff8a0101ba17644564e339432281c50b8a2b147a38cc5294f039e0628947838ec914713c167838ec91e0a28f452a8ecb14dd3ade7598ab6a1132b2c564908915723adc55d50899e1e2a2478b8f1f1d7b3acc55a4f0f9e1e3af475d8a5521123c1451f4ebd94d63aec5278a45148e29a452e88ff14b53aee8448a3b14723b1c845cf01144142267808f03144d3c06780908921163aec75e90871d89422e76789f4a11341cc50250879162271402789c2a10b2dec74d8b7ca1072ed474c8bb6a09b2f0c3778bc49ff7321c7fd8c84a103420482688bb19fa20c467f5081915e33f42468cfea09b33f42448cfe9f573eac694903f1a4d3eae45d8fab1a5241346934fab9f5622fa77ecd491d46352a83fcd511d4a354a782cf0314563c148398ec314113c0e781907f1d9e3bf283fd073140d3ace5558eb3116a18a45564ee397522e9c77182ef117941f611988b2a0f722ec1e48f6aa0f322c40e780411e9d41de598825f166541d645f8fa31f0a213a839c9ff1ef22802838ca5b14ba41be2f085df1d1141b645f885510ae1c747d1506b916206f46de81c0a0d33a547434e67917e219c32588549cd722ec7358e670f81419e4148814a0cb20d44108818a0c7206c4b18814a0c3161c330505f99ba114c66f505d9d523de43348232a0b722ec3e389590f91416639a88b6a0af0dd41b58e86a0ab22cc0a4901ca0a722fc427896710a9414611e88b2a09f367c6d1821aa09b13dc825d03f1175412626f88be9f033cac74380431f01411e45f88830f46213a822c79b0f3a3a12821c631115d3abe7578621116940fe43484fb117d40ce1208243048e3a1c1b39033119137de0f581ed1d053b4e19f8ed3117610141fe8df7207d4106432879310ad40fe6e38e86a07b1b1c3a8503b91de087a81cc243025e088281bcf391d0e00c406d50358a02091c10e503388f20da419f503183da01b2817c43908763a1a816c0b701723a0a815c35306ae23947db88aca05322dc35987710e0e219481050279d32382c7048308a04b22dc39d89590e79408e7958338a0431cdc45b501f8f8622ea7c8c8b90ea23e443a3501d848608ea80dc233047236fc80cc2451d0d405e66e87f319bd39ce79583549cc3398473988caa02b209436e8814a027086c474821ea02304c47ca500f917610ec0988402a01b22d4150900b82de3d4a804c431121610aa803c0f71d123a6479c50058bc6179446550038c7e190c465500191623eec24f8faf069a06f46f48dbd1d0d3e1638f8f849fff220c44388bd1ed222ca7fec6db1d093eae6938d291f5621b445b4ffb8f1222e27fcc71111713fde3b287611d113fd6284838e9fe724240e14ff18e9622e27f7c7a70f4a3a127f6cae715f93fae598824916653fa607a88ac9fcf0efc4644fe58e7e22da7f1c751128e1d3a7f0c27111693f7e22c88c89fbb22c47cc890b1e9d3f6e3f2895d0fd13f6645682a101ed3f5e2fc85f29fab22f44418f4b0fc93f4e6888e9f1a253f4648e82709f9f22b414d80f69f23390c7c84fcd916a0a647ce4fcb99ba337c3fa87f71d113e5e34688b505323e5a7e4c8ad1f8f0aa407b4fc581ee22b27e1c8b90f0e3d4271ac8ad11e203c27bccf791c6a22b27e0cc1d18613a766498e9d19293ee66998fb89f7f22b415080f09f7b12b41794fbb893e0d427d4cfa91a793ee67d48d3a9f6f1e3445c4f8b87963e2a727c7e7117939967328e4e9f6b22d4139891b1f113ece45786311cb618ba7d8c49f06a53e2e45f85191f153ebe458849f1e9d3eb666e843d19bd3eae693850b1a513ea669b8ea11a713e9e32f865d1d093e967a5884e9f371c647cd4fa38cb619647424fa1917a1e8c3f0888311713e7e36b8f869f3b22d41018f889f371c5c7424f99838e22c2779cef31dc33b8445e4f97916a1a647ab4e4f9c9e3a127cac4011256100a7c5c8bf03de3e2a7c9c8b90e9e25ac3a44f919ce23a227c7c8b50c3e1a2a7c6c27311693d0e7a188b69f1713d42704f8984de22d27c3c7110f061db27c2c71d1d093e0e36c88169f030d5449683509eff1b7c40b4f7d9d4214c27bdc1390c0622ea7bcc08f1166166c45c4f77916a0a8413c4f7584f222d2774cee9117d3dce26e88be9ee33a841d385309ddf22cc45c859b1ddd3dbe4578577105618ba7b6c30f06163a0a7b5c8bb07fa10146e384391d0d3da6458815109363b7279fc3131e7d39a63a38e690e993d9e747864f0bee17ca7b2c151084d3d8e45f864f1ec321ac4284f5f9166051411e4f5d8c7218f47a04f5b916a0a040fb82749eb33a3c2fb861d0be53d5e0f482789eab22e436287469ea709e449082729ea31d3c4af874c9e9f07044584f4d90d621bc1c74f4b8f561eb47424f49910622fa7a3c7810f0a232a7a0c7571e813d163b9876f11953d0e797873b1e831d6c7444f3f86223a0a79ec8b30a323cee04682329e7303ec07e8e869e6f220c45c4f358dfe1c0c7424f33916608f448682389e630234459888711713cbe45b87371cda1cea796c37906ee3a0a795c35906be3a1a794cd591ad13b7e76f8b949e4f)) (q (ReplayFast.packedGroup 6 0x3c6c56151b9a3723af478f8f171e1a3c3c54551b99e362b1a8dbcf1b15893ca66a18f289f5334d47d44fab9a4a3eaa8dacd231f5542ee69090baa367347c85d4fd399f63f4a8d8ccf91fa5421e67b9086a35f33d48434ef999e63be28d6ccf11df146ae65a8ffba3523292758cc831d613bee6408efa9d3b31fc74e8ffb19193a7674e8c9aa353469c8d48c791ff632228d4ce9d192d469e63191a5989e468e61c91a19846467e609919d97fa42765f38ee3a09a2f4a785cba51e153c4e5d18f129e2b2e8478a5083973a3c72826cf21209a420c5cd8ee31755420e8418bb8a09b41345e34edf96d63b7a793cb691e4d3c965b38f24a10b2d8c7914f21a3363c848428b61213a2dc2842d08516fd466e5a59199966a465e58f91959612464e57d919195ca3c265688f119d662af278cca6120e53ace8408eb31e323c445418a5f1e113ace7598aaea103292477eca1f14653bfe4da8efea0ff26cc77f4f299e5241fc77e8d4ea0ff41fc6ab4f299e52420477e8d4ca10341fc6aa4fd39fa6343c8408d049fa73f4c68c5087a10e34348408d02a10f3f4c68b4ef99df2342c8408d009df33f4c68a4eb19d623fec6484eb19d3a327a77dcefb1ff6323a77dce9d19393b3e7678ffb19153b3e74e8c989e173c2c7678ee317653b3e8418bc09e1741345e74f139e263c2c7718bb09e17420c5df4f13a09a2f3278acf151e263b8c5d74f13a1062ef278ad04d17953c7678e8f151dc62eb278ad08317753c768268bc89dbf3b7c78e909d16f13c768428b869e4f3c9c78e909d16ed3c768428b849e4b3c9478e909d16e93c768428b829e473c8c78e909d16e53c768428b809e373c6c78e8f0d150e3c5278dceb3156541ce8398f1b1e263c2c54250739d662ac277fceff20e63b3c77d8eb11df2421a8c7cc7718ea463c63a83b918ed463e3bb88b69f6f3edc1e188aca00f165c4568f790b26401a8c6c18d031e3724811518b8a32146c81e88bca037406c45950319d1a0234818518984fe04d410f51879d221b9436186a4a30b3a34039806c9f0720ac7c151839d1e0f3c0958124a3033a34057808d00d940ee121812f207640e27ebce8f1fad45fe7469030a02322ec21d9010a083410445f501d9166051480e517d9d220b5c1e682cca2f73a3c0bc814d024945e644188bd110e22247b288b2a2ef22d41408f56a2eb22b46c98d8901ed45ce4a5876ca2e322d47f0891304e945be45781a3120206928b6c8bf09c6248426e4e359c6a3fa2734ce6911713e567ca88baa2d73a54056516989c222fa8b3c4d9117d459627188bea2c7109c45e51618cda22ca8afc66f1165457633588b2a2b70e3c45b51599d221a928abc7c5117545563f188bca2a71fac45e51518fca22f28a7c7e1117945363f488bc9d473a8c2a3514b9d2a169a8a4c73d116d451e3a788b8a28b1d2445c51438ea222e28a0c739116d44fe7bc88a9012144f674882cca2771cec45b513987fa22ea89bce8f024944d61c688b6a2670e4445b5131872622da897c397116d44b61ca88b6a2573a3403651299d16009a893c1c31161449674c8308a247101445d512187f622ea88fc401117544761ff88baa237100c45d5119885222f288bc4311179445621788bca22710b445e51119d2e05aa74fce9f096d443e0df88b0a21b06a4457510b834622ba884ce9300c9441e0cf88aea20b069c45751039d1e17ca880c237116543fe11c88b2a1fb08d445950fb9d360afa87cc23b116543de3e388baa1eb1f2445d50f38c6622ba878c62d115d43be31a88aea1db18bc45750eb8f9622ea874cea3113d439e3a688b8a1cb1d1c45c50e390aa22fa870c84f117d437e34588b4a1bb1f0445d50db90ae22fa86cc853117d435e42888bea1ab03bc45650d381da22b2868c4db117d3afe13a88b4a11709dc45a4f539ea622d27a8cf5111713a96752854aa17310fc22288c89e1b3c3485c8a651d92296c52e8a670bba22b45238a4b146a422c75c8a1c9d77171c50e50b9a1723aec5238a451d7e3aec52290b921a2422c51b8a1f1dfe41cc7678efb1d62421c77c89b311be26d275fca31146a3afc84550d1816a2872867cc4b1fee3132866c1a1115d432e18a83171d0543263208f40a18f22c40a281d7037d4316458814503963e62776cecd1dd9430e1ea8e82a18303cc45650bf9b2a3a1a85ec81b12c2204a843d087138d3aee75d8a4e9f573eac69650bb9f5634aa85ccebb14a13b3e76789f2a0e741cc50150b79066206a819c24504863a1c16e9033067d42c66838d092162129445e50b585de128c81550b3843a241c11050b19a0e20ec68450ad826642b2857c8bb064e3cac191813307f642b66e6821ea1572fe41b08bfaa1532cc433c8b32a14f312c3ae8c4ca14b2cc433d8b32a147023445c90a18f0e22b284fce991d0d42765b78ec316d9426e59f8b4116622ccc5928923163942664448883117a0bac218509782a210ba84ac33f11ba0cea6dacdb51b663b72849c8b3047641f42178da3205d42464139062a11f0714458508d91760b8428483fc9d8b1d643aa88ca9e0f22ec16e8439080138ce45d82e109e60ff2763c8b3048208ea75ac61d0c463a12761cec31d6a0abc4584eb58d3622b2761c8b5053e0a9c459869d11593b06106820b1d053b2e7bd90129e070e8c3ae88b69e0b18943138e849d5b) (ReplayFast.packedGroup 6 0x164c7f8531b916a0a048b8531994ba177452d53179ef618041105315916a05fc989c29921154c4634990eca61f337496f8cdea61b22d414d80b31d7d4c2e9748eff159e3c22984c79921b54c1e1ad835d11914c1679582e906ad3bae775838b1d9a4082981c07f01024082980c079048a0882952c50925494bfe325864d1166081497ec2991ee94bee8558c06a5f32b8494a863f115d4bde8558c02a5cf3ea48d98fb925cd4bd627a81f720254bce4159262a5e31fcc22688bca5df127c25586df2113209440e50b5a05642d477052e591762194976c6ad203d46ee77f91bb25da2b3497592e521114bb675e9088a5d74a5455c507f994248d46514eff94fe3dec54052e9a5d23bfc2bc907ea5d322bc83f80391dfd4b9e6a38f28a5cb3c6c8dc5249a49222da971c49908ed4b8601f802922514b7e3fe87fb1d114b761d883bb11914b6e0bf818110294b669029172a4af22d40599256a5af22143d18858a5ab129c24d881ca5a722b4968c5bf0b823a12967ce851fde18347ac52cd8f322162965c8af1d0a3ad42fb8e38a59322fc44390d8a58f162c81052c5928a3f92961c029007a44a2960c49b08ed383e45d911d2272383c92c52bf901e438295ec8b502fe4aee1508fb4a573122445d52b785b24aca95ac8b1009622c4251815102fa3b72959c2eb22794ac615088aca55f0d8c74352ad8a3213928f9c08d23e549a645a829924d14aae45c88872553165c87252a799ce33a47d68cc719a14a9603f9284a547334467152a195c20784571529f966219f45995073959e46a2764c4850a063a8a787cf0f1d9241ca94ecc0325372f645f6529995c218ec571529799ba1ff466f529595c2074c5715293917a3a9c4969114a52322bc2fe863b21dd4a3e65d8cd0a51b19fc744528b8d7e3a22944cf1f1e194a1e5838b0ea50b04d410c52759d6a49d2941cb310cfe2cca722ce491c8a44ea940c1191d0d49fe41588149c8f3f947239020a4fb07fc1008e82a4f707cc0fa8e82a4f3308461452779106147c45e5259886e4962721d1431c86439293ac5f5220549c693888aca4e7077c74f52718542434a937cc4318b149b662c8c6ca4d72e5c91f8b98a4d305fc7c4526785da44f27cec29b1f39493e45c89470b26493a71cd0ed1c7243ba932c8211052232a931ceb51029498666a8ce6a4bf3c0c743525da3ce46bc7d491b31e3e3ee4786525ba1723a1a92bd2571169496621a88c8a4af0a1480652558cea3a22929c29b115949465878b24a317390c2c9918b1165493e45c8f411d121af48a1524da03e3974875524b916a3e244888ebea4933d0474486af2291491e45f81f7248b13e48685243916e1acc43d9020a4830b5c741504b8a1a412a91fceeb05c622da91ed101121243fa912c4f3244948ee457910b120644327edcfdb117948e614c827aa46f0f3c1e68e82a46b1ecc45f83e10f5222f2919c129029a44da918c33912520cf2917c61b1fad39be87a8e6f203d48b63ca87971d09461e3ca9186a07f40fc27990d8a4571fbc3f88e88a453219c86b4ff391623fcc7a7522789f2489681f90d6a30f1ab48c350c387a6430a911c8bb026a121c170908d126a4482910c2d52279487e45b84f900ee456a90ec2d92279486e0a59136a4330f7c1ee8e82a42f22bc2438135242b441c48790cca427072c0e78e86a42301fc8ad520f85c2121c19b5009a01222f28bfc07322fd40fe81f850b1175424630f9090a41b22bc14681292199482e45f88650f32435a904c02b030644a2903c79f0f423a12902c777077222da901ccb719a5480665b8ccc9d9f329c63d8ecea3ff314463251fda33a31028fdcc25188147e66128c3aa3ef2ffc60a504da09a2fa28c9cbd517d1420e5ea8beea10b4214841519b966e2d32791cb3716a53c868c88b209e3b2c2c590519996162c9a784cf0915f93ace7598ad8a33f2afc56c51a79d662b4a8d4cabf15a546ae8d28ce12356332a8d2cffb2356333a7fdcffb234a46a46544ffb9ff632e28d2d1a51d9e469c63e51a5a346469463351a3a342468c62951a1a33a468461e519da33a467c613519da13a467460b509d9dc642746004ee3a09a3b8c5f5504da09a466478e8f21173d41368268bd6a3334664791919b16c946668cb9199169d465e8ca9197167146568c89195164546468c8919316194646784919115fd3c267888f0915d13c467598f1115a93b5e7468d711e5a3b5a759cf191d662b028facd6d1ad63a2c0248f6d004d47ce74680b700ea080403651f190861ae28f7c897100547b644e8800a3d70ac404b51e9878a02527d5c3c5010d3bf62568490a10314fc2914f018a7e098a787cf0f1e0141ce7878a4b20e642045314f199e1e3c6477e8a4c9fa73f4c7d551b1a3623eaa8dacfd32369479e8d891b4a3cb336c67651e399b233b28f0ccdb19d5477e66c8ceaa3bb32bc66251db995e330a8eccc711d61475e6248c5ea3ab311c62f51d3989231728e8cc4718b9473e60e8c32a39b2fd460551cb97ee302a8e4cbf71819471e7858be09dbf2d6476f51c596b63b7a8e1cb2f168547065968b42a37f2cbc5a251bd960a2c5a844d08915e946ee8448af29e03292c78c4f0f9e1e3c045114f0f943e28da794cd411e513c3669f8f289e2f35046a24f1f9a7e35128dcd1b915b93af68dc8adaa11346e48448ade9e37))) (q (q (ReplayFast.packedGroup 6 0x165c456941f009a22c2a0fd44d1172513c2cb88ad1d723f64458543f917e221ca1f8fa30b2a512aa27c8b90dfa50fc7a890e7117a22548b6944f225648642d6941f1161513e75c85c71159513645c81f903ee22fc3808887287e1654a25c8bf0dda512676a90e0a56748649595447886a448aa21d443117d487690e8e82a88b1e6443290daa8871c0443594418c964b22a1fc8b90e02221c87354338e0250caa1ec8af0ae64d42a1dc7a3117d50e6459829902964142a1bc8bd0fde1afc8a85431a86222e2a1ac87921d150864479421117950ce76a942aa8631bf49e2542fa23a448c7bd848921d950b60fb9428a85721aca13542985020872a13c64b272150969678e84a8470f5c1ec8e82a7ab4f5445d5421912a221c8b683cb117d507e45680471fb150760f181dd11914b3e7108e1d0c8e4b3aa0dc0bd017e3a0aa0cd1d923b5505e1d788c8a82b40648805413a02e22f27e7c47f260e3df29fcd3f91172429c45b53d9a7b223947e750c1915a43044728fc4a823367c6d1821ca81f3154a06d34918d23a7291ecd7f1aee22cc80c808b2479400e570900315c5502e57081e315c5502608485dd11593efe456804d1f7d501e91e88b2a80b36ac6d8821ca807369c6d6821ca80335fc6bb88b30536406a9ffc6ef260e0cfa864cae115c64a6486453fd8e5e1cc480f53fb9cbe3a229fccc4b075231329fbca5d14b6042498c88aca7bf369c9ef53f590ea43a2936cc4324da3bea9f9c6e727894fc65fc837317f548b691686a722b14fbe82286ad22b14fb6754922ea7d72fec1b78bf8a7d32fe44988bfaa3ff47fc76753e78e2a22e29f2c8c9092e07447a74ffd8dc23ff29f1d01719a232cc65d53e1809a43529efcdad04354e8e458817f27454f76457910d11c2441295dc8b52676030495d53db917a10ec0a49292a7b322b414d90c09dcf20e477353d782ea05dc74153d58c02209c80f53d3915e15dc34c90ec9beb37d474353d1843236a410f53cf91662c6c85493cd964a2cea988c8af0aee4c429e5cce7235d4f264a48f86a78f073c0d553c592921db2963c86b258d4f0e96388b6a7833b543759158a033090c80c53bfa2c637b488a53bd8e1e1c4c74253bb96622ccc852868111954ee61bb93b785aa0c2c95953b581fe040485c8f38a1372d0484d8b1b16494ece84588f51f114ec60f49034a083220c82053af817e44a29d6d29f25063a227efccdd19be417c7ef510b915e0a148854ee185de3b827bec33b124e0ce29bfd37f1ef9408e23e9022a06711f481953ab83ca079c46453a9815e02c4741537b887a116c45e8e870fea4dea9d3c3b311914e969a38cbea747127c76e502980fe40a29d0c0d901aa08629cfc92722614e762c48e88a737112c3f988bca733172c2e48e84a72f3de487253959ef643729c9c78321c94e464438858a71f16143568e84a71b22dc89788eb22654e2e0a5907c9f5f01347dd5383a70622ea9b6c8b126da365e4588045093e0d446cb8faea713010c71a5387917621943c99382a70b3cac19d5033a46200c48195383a2ae25348755381806a43329bfc75d1171408e1869022a6fb04b410c537b9d263a229bccdf11bea4252769c8bb05c23b4a9bbc6c522b1440645990f911e244029bac04d11594dce458912711c6423a9b8c12926df0a3410c536d809a40029b5c12d22714d6e01883b726b54da60188338a07b1e0c81e53678db645629b2c2a91db94d8e3c9888310b136867728da121a54d8601a8483066d4d7e45f933711721c4486c535d910a43827a6c8671e9a0b8445d535b85c211f419b5359a19a370c8854dc58432371410e535785b60cfa9aac0ff020223229a9cdf91d0d4d464578601104e43b29a7c2dd22414506457813524b700b40bb90cc9f4b22fc4428fa49d5b17e42fd88bb09ea3ab2956c4f52559373e27c915a9bab37546e78f4e9b7b22f48b191171b7a496a962c8b7258a450278dceff159e22c44578abb252a3c6c56b8aeaa4bb42c492e51b1a16246c28d2d18f20fe4ba49358eff234947668c791d89d9f41fc8c78ecea35b42c48d64ffb9dfe41fc8c792e924d63fec6694e9da31e3a728dbceff236d421693590849e2b49ac78a51979dfe4ba48cb8b529e2749ac78951c7a4d6471a75eceff1d794d3677f8f1a9d674ba477f8eb2a3733bfc8dc519da5d249ac77f919d18753b8e77f926b25d23b8a826d2e91dfe49ac8264f219dfe4ba479051959dfe4ba48ca51a1a5d249ac77f91a0a13b4ba477f926b213a30528d3d2e91dfe469a9a5d2e91dfe465c5a64f099dfe4ba47844f119dfe4ba47884f199dfe4ba478c4f0f9dfe4ba478751919dfe4ba48c88b26a37b46ec8de51fd9dfe49ac97491fca3cf42c48f34fd3a1623f4a8dad0b12369421e8589086a35f42c48d751dda0fe47728edd07f23b53bee8c78efa9d63463c6398eb0a69341fc6555347a0fe32b29a2c5b10b6a3a129a1c14f226d4d0645a829b22ed4cfe2328489102d4cf68668d8f22094cee0bc817d1d054ce645d8e87205e0b7488e5337a4ee22e299ac8bd2667054487c5331830a061c741532f9fd62cfa996c70b0e1a3a1290bc8af006a0a3490b52c78eea4b1a995c02b24614ca6598825d16653e3e32a8f8ea64f0bbc8a1532586be00c419e5323916e01fc2849134a64322fc32a888721c14c7e45c8887263b) (ReplayFast.packedGroup 6 0x448aa2dc5b728b5543e45d8e8705be3daa82bcbf920ae2feaa86cf2516762d429a7cdc91d0d3d5e45a827f1ead5416a8290e0aa131dd4a845105915e09fc45d813523124cf488293d11b9240bc9a78e86a58f4b1c45b550b825644e26d5d15b1b5644baa84c58b0e81460e0a791829d3b52bc74e8eff24d64ba48d18c6a9e4b52bc7925085a95e4212793d4af1e4d4716a5791c49dbf52bc76f4ee3a95e3b8a826d4af20994276a57909caa0f22ec27983cb224554164a990daaa07412c86d5501876e22daa7fc839103953f6861847d08ed53ee45a82991f1152fe2d994bea8f322d40fb828128f153e62778ea2a7231c449c854f7845e08ac76e54f58aee22ba7b0c8bf0e0e3d82a79c8ad009a49c2a78c13504fe49ec03b8218a9df22fca76c71121c153ae45d81330876446aa74d0a7186d4a1e59f909b21524a1aa73c79d212153962848218a5e34e6c9788e86a9c71c1c45b549f9172223c2ca949ea9c32b843208ae2a9bf3fac59d53fb9c724fec8774e4191721d6c7209146a9bb22e43ad8e4121cd536e6718ce5202e32cc90054ad99ba337c3fb94ac9d6f2fe45fd8eb7255d53664329362a49338ac7179248a9af093c87c4ecb9f563b2a9ced39d116d535674c8e88a9a722cc14d90ff1b7e41f2a68c8b91e8252142c98f50a99f090c10f54cd9b8e448aa65cfa726c54e769ce8f42a90f22dc3ab9486a99336b487f54c78f423f5aa00c08b28013ec67958fb09f57091c12088c89e0b22e478286e72791531645a81811f9939ce04590c09e0b16b445685b9099e135c2648de31bc23c1445a88b3053622c491e901d1ce63cac1e083bf1d5a3ae424b8f9d1d7e06eca1f8247220139ce026923d203a39ca776c8b3048605248804ead86ae23941a954c38c9e19447424f87894601341a64f058b6e3a4445c8715110e3c147d188590b663b526eed2cd117552fe2db8ed49e0b16b445685b9099e135c7829469263622c2782c8b528d212fc1bb88b710ca212c4358e911172133c26b884d1e0a52fc45788bb099237746f08de31bca1dd42d985ad0b6e3e1ca618e8529723dec756913909121214a5d8eed04fa22c4150804d069a0d4c1e093071c12115c10d8f2b1b4e5312776cd751ade35cca3c917104324f440c48eed1f56062aa62cd9f2181530e45d9123223a3deca6153a7877a4e9aa5cd4b92205530e24483f108fa52eca3a91171d0a53063069102a97f22ec6ee8de5026a121c89c4f05a8d216cc75a8f05115e22d4458827f22e1494e929924aa5af192c96b4f659eca22f27c3c6e71f0d52f606280c3067952eea37845f103552e6754860d116222f425191629ecb128c7b254b7848a01e4a1654b5917e522487054b38912123445d8827115d52c6458829902fe3da2a40c8bf0f325202a57cb5f28ce2d728dcd1b9159e2b5aa56ccdd26f6337a6e9c2191ba6086aa55c2df224138f671e8e531d0952a603f828d0432246410b5227a44e14243cc88baa94f1e8c99a512d9bce37ac89654a59bf237cc89654a388fa0b5c19b4f65917a14647b25245917e3cb49224ed7a7523b5aa50c1d1039a2322a4fc8b921ca25948a24ea79ae235b445e92190a32053c753549d9d0e406403e949ba8065014a08916aa93320744a88812a92f361c6c9910e9f1b3b04a1191369fa322d47e88f8c9f3b3e7445a523983d248e28afcec30532457aa4acc5518ae429c61b91f8a92722d4140902d1fc1524610f93d1291f3724795548d9db23b72a45c07f0431522638d88b8a90f1ac4962548591723d0474486bf22854cb699693eea907087c4778220a9031c1c8df547f96620964599547d8a0e3a8aa3dc6eb0dda3e8aa3cc8b51fc223e484551bf90ca3c52931c82724c5470e8e191bf16622ccc5948b1d12462c6aa3bd42309e645b2a3ac6ed1029477614081f704f53c5645f90d712ae436a97ec8b502fe4bf29a3c12d22f550bea1788baa7ff1b7c9ff5093a12622f28ecd1d9268d3ac67589346a3b73ac48ed4f259e4a3c5275ecebd15dd46e68dc8af0a68f4d1c8ee5473a68e3302785ce9d18a231aa789cf1324d63c2c5f154719e262f7a9a4cf1317b93a7674e93489df731bc77d546f895622c2a36ceb90b5e22b2a35c8b9112a147c45954699d72171c4565467851e1a6445750019d72171445652d3a73222d405d8f8d05424b4a6cbcd9720014ace6b992b2a45b1aec91653ef9c464fba99ac8bf03f24d72a15c70128553b9e77388bca42322dc2849210a6bf14649af5277910e22cc441927726693e3e7c788b4a6134c2445f523382da48ca904c3132411425e45e8519212d3b5e6b58ed6a8cb412c43e52cf9c4a4b3a9dcc3dd27714dee22e937aa7674ecc45a4ec9876a3b228c3c705230d3bde91f8ef6a5f34be4571519fa36e467aa23c8bb0912511aa31c6df28b24ffaa18c8b9286236943c38daf1f6e4f8445854618ca2193ca2fc6ed0dd63a12a2ec88321b53fa64568fe911f243529f0c8ad05424f82a2dc5b31da9516624284811191515e44390d8a8ab02f48955453917e14ec868545190ca22fa7f1cfe31171507e6368efaa89f147c86d4f63917e1ec47b153d9a46a1e8c86854319b5e3694a1888b30b5a4f62a26c04b225150fe141827d11914f664568eb927b150c6a1888b9070e0ea46d58da51b5e0dfc37e86ed0dd650fc45c944d289e)) (q (ReplayFast.packedGroup 6 0x43c52d50898dbe1e6484450bb9fa646b47d490bb1e2e3ee479456159e564252b09c8bb2246240c88e5583817e560aad1ca5b0222568ab08d0a91639583e41290698f22206ab02d60521093f2e66e8cdf1f96117422d9068a47748ec8868f7b203d583605e80bf283604ac7c6560ba62622c2aa7c16d2a9d582615490d2ac0f51cc66a5605ab9a466ab01c5b30b6e3fba88fd11f126e4482b00cbd117ca42acac9537b8fee4deaaf0cabb115e22c456792952bc157fe5f695e8abfb0a6c7ab55fb820e2322afcd5791fd62ceaafbc4d109720862866c8af006a4332afad4b32a9157ce14c8f56abe32d5479355ef99ba4bc466f55ed95d6562aaf5c81712da204a9abc35926ad46fe45f8799237d4d0e0949342abd3300cac755e7917e21ac32890d6a21700d488555e580f23caaaf1c3671f5557868d48fecabbf07ec0fe8e82abbb0a5487d55db8ee245ca9a0c8b501664d02aecd3251d0d575e1ac9124abab246487e55d3ab2a337aae8cded2425573e7f68b10ab9b3fb478e55cba35a572685d8fb8ab8f2f6c5f655c5a81a2f6462a8bed187e570e60195c1ab1e30a297bd2f72b1d547e359951ea7bb22bc13f816f27b956feaa98e99275956f68b988ad28da4032addd141284555e65889578a28322bc13f9140ab733a6483855aba74a3474ad5525ba4b622baabccb1b279e2c94abc55b7987e503aadac88528f656ce4328858ab632d4479255af80de44aaad6c03306be0ceaad5ccd519ce4b9e8d792e6ab5345cca3695a79eee22b2ad2c8bf0f462214a3d90529ec322fca618f60ab47044c46455a18f224222acfd29d2b1d567619f88e10679566e45d84f5026a121ca119138ab3348d43c895579176121cabf5261a3be4e949309556ab2f4534acac45b08ba3a1a904c04701624822940c1152501553e103954ea5af21ac96b51f5805647d29b5c8bb09ea4daa8fbc87910e6232a826d04d215647daabfd57f1175564e8c991f6ab231aa49bb4ef98c8e192474251ab9c4e22e47a0918f8b223f0a83fc08b1d0d4cd60fb81e9266a22ca89bc12d226d49767bd90ec9f6722bc2bb882b1f655526aa488baa63b22e43ad931c9caf22f445787f10bfe545472b8ed09f3b16e42d68f9d11594a765f28bd121564a728d1d08725cd490e2c59242a5133f4c85d9288a9b31c04a6c52f797ca2f6c5f692f69dff521c9ce52e98d5a4082935d3370a32436aaa9cb312aa62cca7edc60b1fb5391674a8e88a22305248884f2f9e5e39147445129805244a2ac2c8bd2b0a3a12767cc2b187d4f0e35693c29d3b0a4c4644ebb94b64fdca888e86a5133ea47dc9288a9b722f46638cd129b546ce8d98fb8aa97139c27688c8aaab5554aa58ebb1d3952beaaa8ebb2a9652bc767926b25d23bfc8d18c64a617552c75d930aaaaf555c92e51a5aa963aecaaa94af234942c6aaa954b1d7652bc8588eff20fe463c93592e923563be27fdd5552a963aeca578ffaa3ef55548fb51979d76552c8cb51cfaaaa473a7e0d5551f813ace75d8eb2a33b555475d954b295e4672826cebb2a964132790cebb2a963c828cacebb2a9646528d0d5552a963aeca5791a0a34f3aec8d3534b9d76552c9a54f099d76552c7844f119d763c42787cebb1e1d3fb6aa58feca323552c75d9190a37b552c8de51bbaa9646ec5828b18a3fb5554aa58ebb295e47f27d4d5571f513ee6aab8fb8ab1f555460c558daa962c0aac5d54b16015626aaa8c1aa4871df49215587826a13d420355859fde18348a75129807644a28b2c8bf22ca247c86852558ce64952ac1c02d23e9560604590d4aaff04d427a9138a13b050c89b4ee3aa96555475d8ee323ee556484e52e7aaae46d4973557d9fd62c6a96fd2f11d2a4b7a72ace4d1caa407aabdce9b11914e567bd915712da4e52abccb3d160e3c72abbc8270c3e20529c0d4b3104e4e04457557590ca01fc45b5573a5e24462905c8bf0e0e482aab8c255119155bea5983349e473c8c7925569915e00d4ab4556d925e0cd2ab5ce871e560b3c19e5569915e04ac866c4872199559e09694e4aacb209c40d5563904a1e6440a55619b9a3a1a6c3cd871b263f726facdaf1b2a37d2aafc7992111545e3599516aabb121c19a555b826a5392aacd3e917c9555e45c9557117a34bc4488d30aaaf34bca358d30aaab303c9f38c10a1372cac84d555384ba0964743555182e622c2aa7c12b2435553645b86fd0eea44eaaa5caf722ce2be2997c8b3163a2ca4997516783f222d432b81f11165547645f951d22cd55268918907223d551e80c90b2aa8b364c743554380660d7c7be5541a74a3352a9fc6e50dd23a12a9ed19b2109408e7438031204554e645d82e12a7154ee2bc8039115d54e62799122aa6f0b8419f553591761fbc9c15533851a4c02a98c701117154be14c88b4a28b22e47f88969228954b674293bd22b154ae80c90509e333c6475dca1d1d763ae445654df96222c94a6f55298ee2549e7559172aa4b4d245f85059916e1df42c59058a6cf1c3c9b34e3f9c7e38ec7f855238dba1b8c7425521826a52a2a8fc8bb104a43aaa8ec9372091546e7958253260d5466099821a9e333c647879319148d545e45b87711fc94e3e2cb8752a58b22dc962938f204945ee90c917aaa2b393c4af914caa273dec09a901eaa2336346ca833a9e0f22ec16e8f07120e) (q (ReplayFast.packedGroup 6 0x4cc21d911ca40f22fc4329206ae0b53847e55703ad2e526ab5fc8bd048a406481782e92d7d589e099970122414dbe09a936ea40f481c86b52af86ca4aba79acf352c4d44e64568f391d0e022486054cda99a44e2b7dd6fb1d055c066e58dc103915bfe7a594c0adfb3aa47ea56fbabbe4ea4ad750dfa4e2437ab7cc3511bd20d32b7bc2e908655bd67bc9144ade749dc45c56f19dc21be41a655e582665792b77c8bf21ae436c8b39276aa6b22ec3589534addb3cc483e56eb8e4a3e4ab74c2eb22f15b6e45d88270f225b6ab73cfc123a14fd641693f4adcb407479556e3998e108c66456e186ba425287fc8b303de144412390fead6b0d641af96b4adbf528484756dda532538474456db917617fc3f8905aaa3706b487d56b5ad6a546ab6ccee120555b5e1748f389e1b1e5478656d59172223c98e568f85d23a1aa4dd01929363a1aac0c8ad2b025a3aa2bc8bf0caa515ab69c1d91d0d3cee1548f3aada302347e45485a5325384a4256cf808a0d4ab66c04506a15b2e45d96c9904e1e6480f56c7822e046c74356c58892110c46456c383aa2322820c8bf0e024102a22d445117d5b066e38216ad7f22f40a89112a1bf437c86956bd819e3712b5dc12702823e32b5cc24b260d3da61548f68a54722f46648fad25455ade6ce90d2ad6b096c12b8e86ad67114474f523383f648cab58c1d71d3d5abe83996ada5d657b2b55c147039145768ae916112aa22cab54c1fd23095a9e45d85ff0fe243daa4dc07929355a9677086c706a55a8e459851902a241f2999c8b30a324cca9e6cb0f279a56c2839d19f20e6562ab50c5f9203d5a7e7a59376ad2b14ec0599694ad3b05ec0fd814d226d5a6e77090e49ce722b407d8e72ad3322f40a3843b25255a5e12196969bcf379c6f78eacad2f04cc809569582fe0a848ee569396763c9aabfd57f117558ee52e8a5b021e58eab48d235102555e67879579148d58ee9fb963b2b45393e8a9894f1c9d59a69a49668ad1f043c743568da80a3a1a82cc96520b15a2e6039588ad1354f48549650ad0f52cc80f5685aca23c84854953caa271c8c3909512a217442c45756838d661bc2b40c8b5041a02f4925567f9af257bab3ec59721cd57fe5f290ab2bfd59ee93d94929e2f3c5c7945679a1ce256c7f855a3ab462972b3bcc551df54a7e94f9070aceb51c45f8567398ae3beab38c3b31f5546061049180a00b29748028a5a9e1b1ab49bb4f1f9e3e3c329e7d3cf2b6159be49c90d0acdb560c9dc8ec09bf737ec464566b9e1e46a2b34cbf12ccf301cac65665986a47e2b31c7f11f21598643d8efea62722d40b79312acbf16b4523565d89f201fc10e565babd254f48414ec785223b1ab14c16f2c51596665e8cd119d246bc7e98f171e5257248d68ce319ca3eb46589200a25344a47415657a6060862b2ac043221157e65838b0f233257e2b29cc4518b142ee67190baaca32c1c8ca953d2afa4d2a79ec2091e79593e3ad9146abc73eac1b695e2aa37546c1289306aae335fc045901a9e7b22cc1548f3ca73b38b4713939ca0ef2cc459990772ae14d0e0ba9342a857221c966545ba8b650aab26d47b2721592ea0d85ad11593c4e614964519753e366ba8d711f1945ee1058d7122f553c66b98d6b29e13b5e6b88d731dad4cb670f8e2526594f0670f8e23278148b670f8e2324594d1e1e781f3268d47168e28f129dbf3b7c78951c7a38a471a8e7cedf238d3c5e7d48f169e3f3ea478f5589ab12473ab24d589185d5636ac48c2c9d7b3af4ac651b9a3725632793cb571e4d562e576958aa9971c44a65542fac2650ba842d085117d51dea3b88bea68707ac9a14f9da8d23e729bac7831f6e1e1c9ba8350a7df387c9f752b39ade4acaabcc5ab1169553e1ec954ea3eb02c48fa5243a48622da9cad39511755456a8a88bca97752cca5d522f8ca61e5c306922e9de33dec7784ef59ef63bd2b08d6112af138f671b8e3cab0705dcac1508589f23cb48b6519ba3364212b23c45508ae3ce2b22d40d23f63152b13cfef2c4d58b6a11962ca23f447c45d5389915a03f49c4564383fa59060398218ac7f01cc8c0506f9ef658ba924c5d7249241bab1ecc59186a310a89ec2e7227958ae2dc962aa06301dc81855af811256ba9fac77f27e94d2e9a59084ac77115c22a8e86aba7574c66e5581915a5024ac052e799ce347497356398dce204ab1bd07d1b4643e2a6fcb3b1e455846b0894deabc7578c80c5635986a30fab19cf791ea13c967d394d8a32f465c79256319b423caab17c8bb104a1acc80f562d89e63cb48b255a9a456454aadac4f528464342b15c8b5116258ac14c88af02de51a47ab55bd8b6616dc74254a79e563a1c1738354ac5722c445e88af116658ac45a827f02de16b43ba88ad2b06529c3ba88b504fe1e8cade900d2b6a02f4acd54a7ab4a529cad453f38f064fcab15c8b1116a16b445688bf115e09fca34900cac5322d413f81f721153b3eb008ecea50b13d49425627aa465644742557fa84655fab12cfed233146ae71691aaaa1321eca8456238b66517a8cdcf211fd6466ab10c7710dbe1db2944d1af235a4a22b0fd1af217558760399422ac371e4445d4f1b9e36562aac7cc052b1d437e76190deaad322bc14281752ad158662e4945eac23584459d55c1987e4a7694e95c0ac2f3cacace4fb994ba) (ReplayFast.packedGroup 6 0x438a895c071011244aa808d0112f095f2e76a88bea40f22fc3839206ab032974ac08a5aaf93331c3ea8cc8af8f5544a378ff29e070b7c7819134af8b22fc27983cb2e1d5f0e45e851907964f6a982d3051d0d5f0645a933b1f99586ea59972b103e11f4b0d57bf917249dc87257bd9072204aaead5d520f947c68b391f0af77220ca2e895321c15ee6a3390ecaf6f22d4140927b1ee95ed68b382812f615ecea069665acca315a8f8c4d521c151968b3864d25493bde77b946523e221fabd8d4690d0e3dd2bd7c8b5261a24549a04e67917e1e6473355b3910e56cab37c8bf2cde4122ad9c7010f3256cabd6cec52ea24e7abd5c8bb07965e1645d8e87205e5e126eed04b09e63772b41c77d0aee20bcb415409a81245aabd4c2a9009a072299bc519266d4a9614692a4a5874b0c74157a783d20a0498057a5917653ac4949706ac7351bc24c9498a8d751ac45e889111714a0e7f592831165462627a81f7231149a693496389d7b3af457091b9269a2aec55c891715c55e8e45b88b90eba0eaabd0c8bd1166224c2905191915e4ae42475337a66e22faa55d4ab117556062ee9580a55b07bc95652759c4249d2784cf09232151366b7944cadff3874b7f57459e125d129a2d345116956d6ada88bead3f388cb4f542b8e2250aabbdce252ef55d8ebb188ba9ed33da44584ff39fe622c2b69c1fd2da55d3e3ca974eae5f20e4b975707ae0e22eab5dc5b9116935b66b696baad3b0f7cb4e5659acb2536a9cece2f2739564637f9590aa2f545c45b4f8d9ada3e3286bd46f107d438e45f90e312d6435a8c0c37923015d7e377975ea2fb0c2c8be56f19f6e5bc29fac69727e958fe0f6963ea2f735b48bd53c18e3a4f0292fd25f18955176a2e88beaf3f35ec6bb92a0af3b36046be92a0a41b00d49065639a98a58e2abad04b10ce55d49b8508d917604d4243908ca42b48544574efb9df6315462b979ba14e30848fc577faefe22dabccc79328b95c6eb8d88bea55322e444792a8a92b525477d57979d2e433abcad46f10354cde99b935f2f2725bc8705791a8de0d429a7d08f1b124d3a9c5c8b305324e2abc7c35511ce0d5a79bcf3722855e3645b82e11fe95e2e45b807f22b644c46e28df129355e26a33868d1d7d468e6718d1b23455e1e45e9117121a444abbdc8af1d6a20acbbd50438c82410a87ecdb11b4a43f2bc2c2df2c2552aeaca94ab1d0d497e62693f924bd497692e821aaf0722dc1709210af03501481b577f85aa456a83cc8b1054241e2bbec8af0d264d42bbdc5f7262149d63049274aef307340ee8ed0aeef0b6488e57758b5622d2badd75b11795dce41c879129315dc645e9293125a3624817576f8f465d5a6c4d08f1b123b72bb6cf39049a4d52b95d72b102d5dae487910ea8af515c45f5039a2ce1954326903911655da64138035115d5cb6251804d2e5a3e1abb3c7992aed54aea9588b2a64322fc3889457a8ae25bc990518180ea4602bb2c8b90f06220c36387111c855d8e300886721e95d86741933b00960722bafcee10de60d32a9bc47d2a6d45f6175917caebb22f490c975b85d23d9293fc61f24fd5d6638993f2aeaf20e43739498a07707a413f903aa0573edc81588e706a94ae641892b8aeab07a40bc812d24353fe67db8ff927895afe45e84a3246e5afa7e2cfc51dca22e47bc8fb7110e1c44872548b850213e40fb948aaea707dc27c8dc49cbb397c72e8ed0adb3439cb6c8ff0aea31d7c3b188caae9f1aac9bb529fad0a4a7ca9e574d8d8e22e2ba5d0a711715c2e79c93b52e15379e6f38359212952be8ce91ff295e5d268538c20ae1b22f4b868e86ae8f22ec74382dd1ed55d168c895b0ae8722e43c18fe2ae8314ec2dc88b4a72f4e5c7e2573f98ae5032b9ecead06a2010c0248e8705ce3a0ab9dcf2b2d4a454281ed03d11713d563c38f54abc7090c12295e306d20dc474357399dda5cde7438f2b05d23ab27f4c151055208fa6d4cda91fd14b1e45b8707258d542ea8588baae6b3cc48955733a19e47fab98c86726c71c449b1561f916205c424f8ff2a9b7331c65e8cd129b633a4b0f570fae1e22fab97d46f1db20d34b96c92f069d3dfe7bf972b92e22052b50c8bb0dda517c82296a0ae5301f4a028398aa4f517ca93500b916a0a148054da79d063db4a26d33b28995b7e458816f2dbd4e7e45b939f22653fa645b8db1273e5c9ab57d1b711622b3c56b96aea50f2c3c9978b2b250d367e6cf8fe91b5e369c8994d9f9b3e369489957279b6236a489955659d5e5592b92c1d911615c8e1708398a2233a1c80c9110aa3f547c45d561195c24a840d78da0a3233c648db8ad72bda2c448c896111fd95c862bb882f0c6d5c7e4138814a1a322fc27a83cb21a15c767bc90e6a47722bc0e7802f24754d2e58e934aac1322b40469608a6df01cc9b756d39ad63cb403b912aacfb22e43c3967ca5432b8457188b125425b4a9aec8bf0caa4d72b8dc65521c15c6645f8711208d53be45f888329dd5c5e8b3931a9fe7073c0228ff2ae2b22f491b9008ae2722b4817925900820a5c0858ee4a32f22fc29d9246a61b22d414081e9261957e658388b3163a3fac8ce4fed9e3246dc56b95ed23523fb4afc8b07232a465cabe8f22ae23548c9f78e84a55f4abc174834eae1f14647b9570da05e5c2e1749116ae131df42bb85d6ae0f))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc60fd9370a6d70f649b55689ad124d2ab5ecf3901965af29eac8ad009a58229b7ce2d1c4e5342aefcd731ad6577c9b74f4d916e0edc7a6915b247e0b849ea50b7904242dabedc0e701ca5f6c79c58b180fe4dc284fd3f71f72427c83851a59b9a404a7fdcffb234a3392bbbd777117562be1d49134b15b35fc6bb8281203201e40f490b2b15722b4059829b1ce5491e45f8f2d248d62a645680b327115dae45884a302a26264154804d2ed55a7e7128f9b2d3d629e01b803521d962962cb878721c9599661091fb2cc9397e45a80b325794e6e66e8cdf0ff64e6c72288af27d34a5445855ffabfe4fa4af452c9a2ce07a496488b29cb7396c72f905ab14701fca724d8b9b16365471a5489a91222fac50c8bf09ea0f2c0f7970ea32751a42dc8f88ab1f57a4ac7955923253a961e084a11d4961dec3b88b6b13f54f4bbfd79f29c256fa6facdf526555e0e45b83b72f055406a80977eb13b16e40fb88b4b1374cec7549836b13322c402684a326c9625e45e82eb1ec96256741802d1b4d624e45d8d7305ae566ac1cc8b1116a0a84c1c8fb4a71f223c9c74ff5916e01dc7fa589190ce59bac47cff7117162361d0839b2941622e186817f2ff962262dc88b4a30749f48c18e82b10f01fc81a5885910e3e8c8705031817a40c2c41c67d049222ca9d1c8b1009a4e8ac40c8af104e3b42c3fd76b1db961f620e907cb0f72f9485591ccb0f30b747435107a8de3d3aa7fc6e729fd46368c69106afcf04bcbf35877876e606a8c2d27b23095bb6a3588872dd961d60b78f76b0e71e8c99a5871a50e57c2c07c8b102de603ac37d46b098a4382c36c6dd2e9d53ee99d94fab0d735dc6bf949cb0d30e141c18218b07322c4c1c941ab0cf1b14a965797af2e497ac06d80d18954e4e45c86c72725472e45e82e908725e1aa7cc2870a66122ca7c521f916e0de490f523387be48ca8e4d1c9239655645f85865809a127c1a651a99e3246a29b2c8b102a24d92c31d46f1db23d3ac30cad72bd9617e78785ad148d54c6a98926aaa0701fc10e965d2a05617628496969bdf37d479c8def22695eae6bf8d811af622ec27997aaa627080c98950299d9a40a2c2dc8830e022162c2cc291053a2322c2bc1e905023afa8aac8bd22a225c48aa5855a8be3a3c9dc8e82a5c70c3497158538e8a5422c28cb29167d613e7dc95bead375a6c756584da08a5c7abf5c4a32fd5612e94b97d6b0931bbcaa1556d904a55b2c23c32917a13916a708e44a6d34da480c547d876a51f2ad0c6df2b416116909908eaa3f22ec432951ea03f48fc80f583fb07e22f2c07c1450396423a8d6c39b05b644d2ab6d769296655b28ebc045039e0722b51c8b302a2362499996a31b465f52bddd7bb117d4bee5f2947117e2472497d8fc12b1a310c8eb941923be3164a0f93a519aa339c8d78fd31e3e57248d68ce319a232eca068c55301e30fa9cad395270643aca599214aea301f4111557b989631341cf957b2ea15006a0088b2b0870bac7c35837b06e22c2c20c5970f0e39a2954c787255160fe305983d917a1fc43c89150b07722c4c1cc04d11620534c1bc4a31db955b6ab6981cb06b22bc2bb90f0b067429c93c5831a0965242c17c2d122795f3e0e9863b115d3ff67428ffd2f9d60b6625839f18994c1679584a32d9a4c12bb0d2132ec160ae79582e906a54f86a08940327c14f766c08d7d115e04bc90993dcb0534f740e788aea0df0874110904b20dd609ea918814b04b145cc11c4a91d49585e0979616b04322dca02807d1b5245aabbcd779294223240f18ed0b03f51bcb5254ed86b253b2c0ed4b32ed20cdac0dc8b700fe13e4bbf4eb797ca3adc8e654ef917e1974a775819917e197cb8c580f97b2603ac0bc6010c6d605636f88252e55604e9de93f29e473c847f58f22b02351bcbf15785af0a22faa46d46f2919603eaff8c289ebf090c7af580daea23132c05c35906be527299ec1352679533e09994ceab7722bc243893729e256eac04d46f29314336457813521994c46417860126215fa641597e8a5c711f49715807a7ee4a64adc92a0b00b4f9c9f988b8b007076c4644db19b6244d2c00d4b308fa206abffd7191179483e1db8035241d5ff623e849f08ed5fee45b84fd074a44d26e0cdc31b76423a6e5cdcb1b82423aa60cfef29815fe6169913ca78f00cc9e357f7917e1e8ca2e509391660544849509d824e4272bfac4f31c660b843f98406a76b4ed4220844726a95fce0bf85b911695fc636f9562a3cb4794b2c5579aaf25782a76c2db0679445645f9115117251aca76520da41a22babf7cd7f1b020c3479582e909323ab2bf6ccc7084a3322a8ed46b11065472bf5c151223156463d29590afd31b7cbf255459b965512beec8b1055a5f72a26c0b900565132847c8b1211e239c7cc57e783de404abf2c61f2e553d5645c8597111e3d52bf1d7e11d6a5f7c376972aafc31e94375881cafbf3ad47f7881a9c8b4a6472292a0afbb22c4254804d07820d447958dcb2fb7370488757d99d8213926fdc71d0e3e3e1475a94749ec31bac3768f60aa5f3abc30f88b12a5e3dd2727ce4f1179591eb2393549c0338046fd4ea385123a8abc2c7992f0959e6b3c88b8afaf433c749925eafab4d3c0a38e86afa71bf4b1057d191723d0435e86fd2e855f3e9de974eaf9b01fcba9578590ce) (ReplayFast.packedGroup 6 0x2b5cabc5915963a64544594ee7917a1b1c41c91531cb23b9acadd19f25d6573acacd54f2c123a0a830d25520c1400614c900104f5655e7548f3ab2ab2c94c8959538b264572ca8cc212ccd41868308e88b29f57a4b245011904a411440a4dab9b564042ca6d6992e19652ec509904b293219ca155947a2aa3aa4c5a594585c213cc6d559438326441ac9dd93b273d6506b3a9918b27f312c1d38c4cb27b4a648385705af3e5c12ac6cbd92b19601eae79807233d600e6258c4d2f2e0e9c1cf9802b22b573cc8a593b8ec24512c9cd5cf2c4964de1d192a0b26b1f3c7c855a9917a390cad45933961e490aac6d7d12b1964c68358f2ab25f20d44108816acd342acb3458f3a83e5f44c79550b87b2542a897c8b705c213cc897592d916e0b84279915ab0ff107c212987eb257080ca6959299176508c8915927a40a1db2b79c8b320325bcaab8c8b31aee55c29d5c4eb275564962849722b247034c06b90b2b24322ec817912cb23f62e442c4d8b9b42362ab02c8b3163a3facb02591d889e5522c8dd8d1197564668559666b22f3fac9e65915964a644e7f5950cb2232c1cc6a54c9915a22cc04594c8b21f145428788c8b21b060c458590ba14e30dc61f550fa9d6543a6e7c07f1b9d3cee79d88b2b2134fdc9505907839e01148845905b1862c1c94356d997b25b62c81c22d0462434aa64d4c92181535e459851129ad6406074901aa58305fc96058ff97b6420a8f2d47319aa4792becc4f32fb15b0645e91191272444a6e6cdcd2d8163f625196aeb123412cc485229a45222fac7dc0bd03ea56bac7cc8b51eea245475f507f916641fca9558f7ad165564ac458f5acd65732a8ccc4b24be0df41219518b1e73164621958dacce5634aacd55917d963c6c2f97029b0b3c74a9e4d8f9b1e361488758efa03254ac7bc97beb1db1d1499658ebae3e22eac74c28d050222bc93f88b4b1cf307c3988c20b1cb22d414c80b722ed3f1e456808d009a3ce40578fc6b1c75134741533d915e09fc99e585f86b2617ac70c35905ba0cea9a2c53b07a211daa60c6ed2982517aa0ac2e908321054a0a4e239c42388c9a25033abc640caab9c7d72ae544b645d83c92a913c6678c958b159e46a2807d00f2e8d61fec3f88b0a94b52948969118b1bf51ac28c9152b1bb187c90b88b0b1b7144428b9306b1b300c491858d79462631ac6ad6252a1a56c4c69cfeb22396346a0697d718a95abe458804d054241aa7c2d34d319246dc55c8a4514620a34c3a58c7916a46a455c827f30ea22b45229319234d55e6af692eb1e1d3b7eae692eb1e3962fea37849f1035593e45c85912c9d57868cd9592a74722c415093a29e3722e47a09144a65f3c8c997539391721c4c9c9511d9636573288dd11b125244729a9d539299a4d4ac38c8b3163a3fac921cb252d25445645e8151212e4452b10c7072c413c3e787958b159e59aa82cd059116d4fa68cf95cf27d22ae282cc6b310f6416492151bda37a61c2c66d1991e46470cc6198cca383466479191c3265e6332b85d70b1179424e84988bc9d676324759558d98125632b24cc092c9156266049588a393301cb245471a8e24722be8d47117e54d269a491c8adb34d245f94f27967a3c9aad8cb3d2b613af675e8b12a3773af48dd51b9a3722c4a791d1b9162946668dc91baa6174c2c8cc4f1da6163c728cfd30b16213c6678c919ea36f3c648db4f0f9e1e467a837d0b320dd5a8eb5188b09e133c2479157d5afaa22c2a7dd4fb11696216c4288bea3074f5c8c157fd861a5ff2781cf03116d59e6b3c96d8b14b629445c52c983ee4b2296bc70725ad61d6c3a88b4a0d320e48345799af3222fac2bd857116961ae6be986aa6274c4c45a581d904a60727afcf5f11656106c2088b8a5534aa445c4e319c625f42bd8d1672f615136187944ca4eb389493a52ad87964ab2b7fc6592dfd4d769ae88bead3f387cb4f5505aa0a22fac49cd6f312553e61da94f8a3e348d48f855918dba5642bbdce212ef53c3637f8f0c9adb05e46b6541d95c25074571574f8db61c3cba758cfb19e22c42dc88b502fe16b48e058cfb19e22c44578f1b02de16e4af04f1b959e3af478d98bf168e3b7caf89579318d57865678ebd1e362c54c5f8b491dbe57c4c6398c32bc23c3c9a08a44b19f62ec5e898cf0c461874757861f23821b7c3bc8f8522e547065a488b5159e3af44568a4723823c3c76f96af2be22c549a098c2b19f62ec5e894bf319561c68e198709d3f370c74f58cdabe23b7ac38d8711dbd632e41586df1029632678791b6b18f2c54c63577581163fa2c63cb11213542463cc9090b17762ec5a391cf318e62fcbba8a471e1e5abac63cacf1d7963164598b1d1fd66142c61c8b3163642a4c2858c181f601ec06d507385d60d4ac5dc5b93175617e16e9094b17762ec9a691b91692473cc5f985f20e562fe8dd8b1523854d763d1935cb17716e4c5d91b7237246ec5a491cf23865abc58a58bd9e72036ac5dd8bb1e1e29145238acf1d7a16ac5a491cf238302cc8e0829b22ed62ee55c816f1161470658d88b3237647048e190a9160e2c4ac5cc7011171362e6c58e86ad134654b4456d39ae25b4ac5bd12b1d0d53d6b0994f5285d62d676c946f1162443c487948ca9bb53748a458b383de5a5a9a5d81b1d054e5e7728fb7272d608e15683c13045)) (q (ReplayFast.packedGroup 6 0x14dcb4a8cef18c2291cc64925715723c3c7918b4907965f0c27a88b331866334af8917d0b7222d445682a1016622f41408f5302fa05e4be188b309ea0f2ccdc88b90dfa06047ad85330a6e07dcb4a84a32696013492b9949336244e4b5886ef276a4304a6d8f731b3a638c175971506a6458c92c96b52a3545f6659917d0dfa4fca8becbe530f644e47db96b1276a5f4c37786ed2182536c5e895252d164744a0c917d1d1a3674a19916ca2fb5574c718c1f22fa599c267926ca9b713d40be81790a6614dc0fb8281094622b402682a1016651ac261939722fa3b84b7d933b06a601ccb5a94db1e554ed645e83cb0a6614dc05980e9276a130c8be96a926755ac67db93c4a27322f41e584a3269622b402682a101663efcb968da12e2603f407f93b505d60ba4c87933b22720d7424096b0b36322bc413860111721bf43c186e70eda57acc978773107a1becba190ef9d8a1a3c7ae90eeaf8722f41e584a323965f0ccd859c18b6616dca125561917a054428c9097277e5582cdfcc2b333d66ce6639540b31f663ca078cb12c0e3eb4cd9534b915a02cc1df81011f7d66e6cdc85b9115a5a5445a59b98b7266e44569341115a22dccdc91810b7222d40bc817d269566d6a2f9262b37322b42dc88b5054202cccdc82811ea566e62dc88ad24ae22bc45999b9259e66d445d8827116a06040bc817d2e56517c746934ab123331cbe4989121e966e62dc88b53372248445688bd336a22ec45b82a1016666fc7a9817902fa3cb49dc933b225622dc2dc88b5054202cc7a993b9267601d41db817d02f23cb40c084a3009a495c45788270c02373c16d9037028e3b440ec910eb37f16e414088b4b37b3edc7df59bbb36e575acdcc5b9115a22d405982a11eb5663e61a88b9199230fc7d4941f2a82478cc8d998eb36f0e6c1d088c8b357450c8a28fb7335566d645b85b9115a22d415080b32f060ddc1bc933b05023d4acd9d1df3329646e66488bd19ce33a466e8cdf252e3344226991ab32f32ccccb598b9966662c45d52e7aba64b9acd8cfc732e149b69369991996622ec45e8cc91f5a6642b91c4f32e45403e45d8487201d5b0eacf96c2b35f30a4cb0d99f19ba337c22e9987a3aa506461f8fa9283e55048f1999f1e52337c78b87f7281a5f5ccc356aba4265aac7434e739ce622f425188ad009a6534817946b0a261474cb09786b35b22dc1db915b276e01d499d59ab9ef253cacb0cee132c166a661a9980b2ff479ccbf59a7aaaa3c5acc5cff3254e46bca06998b1e2d669672194d4b3474bacc30598d996622ec61f8fa9283e6634aa08cbb23c6503c7948c4d1e3e1d949e5d40d295a4f2acd0d40d1e2d5b0e614999eb007600c74996c2b31f3ca4cc752b7862a4adaccfd1d5187e50647d495aab33b00c41af83349d673c3c9758eb2b33749bcad5d1df283e56aacccc76529a9665e65d998ca4c34744937941924c166567948ce7331f663c78f599382a2443acc8d3a52b55663e8d7940cb31b32cc45d8ff3254e46bca068f1f33173f4ccc4d1e3274a3eb46635987a81e46bc65d92a6b30b32ec7f956c39896313492f83a7073e5b0acc1c6c1255566068ea8c3f2832470c8ef941f23ce5504cbfcf1719ce55528f0d419283e477caa091e719ce3c7caaad1af236546868d08c572aa93c2e62a8f0aab172b5cac55201a4023392a39d47323c165f6a398cd6a74b4e948f04ff3a74a335a7d4cc4518b5475662191d4a387310c62d5199a332470a8ddd1bb2385479e68d91e6a36b346c8da51b39a3646ca794cd1d23cd572668e91b4a81b34748d950b1a1623af49a68ad72352562c587909b2be25494b338c4318b2507c9d28cd5164a54345ec8bed2bd230a461f8c55281a32ec6688ce9210e57248dd91c3238e4d247e091d12832478c7e98f291f52351ac5bc0bd316d36ae6d588b6a7cb4f94458561fac3e3fcac33d8671d0955cea359572a23722ec21d911b1b764a4aa0ad415116564d63e89934b0435044a019820b28b651445b58079e1e601ac12c2ab304965263259948b25764ac4594dcf9b9e22dacbdc5b9116963f6c7e88b0a5c70f24971595b8a6a656aaead5d511654dae9b588bab2f3446c45d530ba33e4c2a718ce2b1c6151366b5944cadff3884b7f519f9e32467ab85c8ad01fa01049cb55ed80e640daa6dc1330445653645e84a3329959960fb90d09dc73084771966523f25034a6d91ff295e5f5c7738be49d673accaf653b5917a4ed4251970b028e4a4acbbcfc123a5625e45e83dd312d65d628a82ad1d4965cec4c88ac9e7b22cc0a88f3cb2e322f490c98971d054d2e45b83b71e5a4d2ab76c3cd246e49f4b76550baa1622ea921c8b3163642a492159558a2e608acadc47b0a060eec75156ada36e2b5cb5691a732b66552b5cd6b91e55535694c94e129a940563cd9014aab34724aac9648b09329742f08a5ab2db22ec27a996d2e8d42f60208fdc9fe73fcca3794bb102642f4c24596f89ea5e92cb6c8bb09ea53aacb5cb3331062cc2cb4cd811afe415a7c7cd771af2415a761cec305423e3ab56d6ad1e315356a6a92a0b2cf51ac8045261a83e3474930555da772638a907c035076e0b84907892f2ab96596cad8b24b2c714442725961a6aa4e5a9c9c88f0b2a4e4acafcee12e5963d64578ab9253263d2c5bd6af316d6576ac78c28aaf3) (q (ReplayFast.packedGroup 6 0x4d7c2db94c2ad33418445c944311665eec45e84a3239616e445a817d117e21ac38096e902a23d8c4898f612bce541493591792d3241f477082eb1ef24cec8518fc70eda3e4c2e091809c073d049935461917216e445a818102fe22bc83088bf28c2418445c97bb199222f445f8711184222dc61a8e03319e2f442dc88b502fe33bc55c934d115e2d2417090ab1f5a31847a687990f5e1ec465999ad336266745f291cd1f823dac825837b2882312c8e8941923be479c78b91b3235e339caa0941f24de599ca9295f1265e3c3c52385a933713dae83088bf0f3222e4bdd88b705c21c441db85b9116a244c0bc8f6b0b7e66e27b5c8bd0946472c45698ab01663dac24284811ce635e49928fc71ed966c683088bf115e380c45c87112f763d343cc87b10f5e22f445b88b30c96221c81f99b12dae16cca2f59ad916e418445f85b9116a4edccd6933b20963a34a2099b9116647cc456546191761e64bc294612e3d667683097bb117a054425191cb05c222fc38883b70b7222d448981810dce51a496898ab333a22f42518485267e120437d8e732e164c949c4834722f16676cce8f6b1d0e40bc28191131f2a39cc1a28e9e9ed766747b556d7a0c222fc2dc88b525a222b405997a51ff23efcb6b972cb36322fc45c871127e53d3645e84a3116e0b841db85b9116a05f44899061117e5414a35888722f222cc175815124fa4cec949907d212601d46ce999d07de3d32bddc8bf0e221e8cbdd57db985242acaf44e03a0c222fc45785b9116a06040bf94bf31955106a2088beb34f479ccd35647a3663c5ab74c8bf22ce49f4b7490d8a2932b84571940b25420774cdb5995aa8233bccca555d987e5572ce0c4ed1d4539761fc8e5cb367594caaed6772177550467391af23a6503ca0c8cbb28e6334485d50b1a16218747bf592ba8465d52b59c48106ba5aca858cf7f0c4654a28acc7910c0221ec41392630d5a1f34a4c87050fa245627fdcffb21615d7e0598f76b347668c78c58bf99de46ba8c0c7252a595ef637397bcad730934b5c56b383ae5aca9e6d86127995b0e5e8958d2d853d5645c870f1ea955360bf81812e5545f62df917ca273525c06d50efa5be5b02bb6c71127ce5f1276fd17b32e141862d69060a5db22ec3cd92ecb2135734c848edea20332c4947504d959e41329a5d2751d11663e66488bd186a6504937941f1d6230a461f998ea2fb3ad4c2659b98b823b52c75d235079663aa830c5b9116a22b415080b320c20a047a94e5d87ea4252830c5b9115a495c45790611cba22d429d81811efe05f40bc99b911721bf415080b322fa22cc9a586ef0dce1bac37697c322025db445c888b28d622bc456860110f6209c3c89435103642dc3e790ef20b644e4aa6576daeda3efc8608fb71ef246047a85101b372418445c8e5d0b7222d49a586eb0dda5f0c37386ef22fa22b492b88af0a7606047bf81790dfa02cc88086ef0b7222d445998ab337222e472e86fd0a6614ec83088ad009a495c45780b30c02209c3c8881b216e62fc41b943521de66acb8e975f2d4a03fc074992aa2035db48c0971caa9b162caa6576d8b7222b445a88bb116662ac2998537124203fc06880cd24620d641ae8f2b31b65db40a29100a30366e445c90a7186a42ac5e898bb0b722d2452388ad24ae2ae478798c9265e57c49a48be52a4a5a2c8e888b518c232cca0c88bb116662ac83088af0eb64324a569181322a2b3cb35518199662f44630853b19de2f64acf955924de507ccc593a519763ca4a078f17187e503461491af183e339c8c0955d336564ae79598db325550d63b9869528694d2e2dc88ad24ae22bc8308e5d116a14ec0c0917d116605f40bc99b911721bf4299853701665cac41392b911764d2ca3588832272670445c86fd27e56706ce0858b0eea4f142db85b32a9a45247db8fef209648fca798fbf27aa204cc94946f2e5e37b4b238e032fb54d2e2dc88ad24ae22bc45a8e5d0a760604830972b104e22ec95c917d116662ac0be8179337222e437e85372696013405999b1338266acb8e80fd01fe5ac47db93d51eda638ca1196f105ae529c24b954b29995ac6cdc88b90dfa4f1289ccf2d230251dace0c5b9115a495c45788b51cba14ec0c090612e56209ccdc88b91efe45f445d882110524ae445998ab02fa05e437e85330a6e01340598759278a3edc7a393d527123a6cce059b1a7e622e2ce0cf6d31c6508c16b94a7212a533427393069eff20ac36f8f7ea2fb41842dc88ad24ae22bc967917d0b66517a8bec5b9115a495c457917d257220ac83092cf116a0604cdc88b91cba1bf429d80b30b664f14ce085b71f6e1e94c338fbf102648fc06880cd2e5e0cdc1a18334a2fb16e44569257116a397483088af259e060429d972b0b66517a72ec5b9116a22b415080b31eb55f0e43587a32986616ab8ec8ad05423efc8608fb72e3943be87788aea0c322b42dc88b5054202cc1408f5302f205f483085b9115a22d40599257115e5f0c45d8827337221ec30082a105023d4c0c096951cba5f0c45d85b9116a22b415080b305023d4c0c09257115e1a4ca1e917c9cbb2054a3a8e6f20b61bac77c8e5ca0c322f44598f3d32e1397645786931cba38e4830517d8b664112be1d0ab337216e445688b5016622f445c86fd214e30d415082811ea605f40bc8f5b0a66) (ReplayFast.packedGroup 6 0x3cb4a0d8e8d1b3a30d445b8c1f2f123afca2f94c121be3f64853828304fa49d47bd8fb7077e4f7ca68936f1fbe5354c2497dcb36322b44588f4d1e0a62241508fb528363a3c2d9945eb35b0a0c0fb88b72da601dc7bc821b273e4394b5a8e0b2d4a125ca1f57dd9e22635497d4f4d916222bc45698891e9a3abcbee81f7117613d427288bd28f61bbc1508885009a0f041df85b328d2517ca608ebf0c1a3dec141827d32f2381498388c9092e114cb529154afbb22bc7a68eaf117622c4456988903ee13d4272871128f61bbc15088bd110a01342d994690ed653048698da11d7e3dec7bc828304fa65e48728e052fba3b84983978e9e9b22c4456988903ee0a848c958cfa0d63cac1a8518187a2622aabfc8b1115a0a8441585bd0f461b7c96d8fb4a9e353c4abf52e79f724b9a7f6ca47115a28c4a6f984f1fd93e4e2db8ed4a6bf46e48cc583388fa0c3416e8359067d66be66388bd196622ecca099aea887308465988bb3352337c3fb845d2fae474ca0c8cb31176594c8fd941f281e550465d91e3254e669abd4d119126a458a944c40f1991424e523909311593e9671086591f494eb65a4953caf373324659941f2a824a8ca07979b2e7d4d3e58d88b3253e32cc583934f185630fc7d4941f2a82478c58d88b3196622ec51893ad233a32ec9538cd12512338c90097a91f954676518940f2e7e5bb48ce4dd399ba3f7c1f38dd2a4f3331c659955923aa4984a0c9278a3c347548f09443306649ba849d29f269d41ce2d985b71da95b5ec6a959ea69f42acac9598d9f7241c474c907eb32f30d4acf9996a4f3331c45e8c4b27f2429c93c998ca5ab0a0c9834f8b9f1622fa807c8bb079607dc27a813504fe403a914c10d1191575665988bb23aa47e4a0c973f23c632ecb2c92a719a247fc9448c4b189a4fe4671876529595f568e9940f28325f52b4cc8b3053607a46be8d7f2802243483f55bb915e56ec45d53cbac0a5802911c8bb0a12488accbccb3117622dc60f99411852475461f94191f52507cccb9541281e478c6258c4d27f23ca43b393cb1e3d54b6855968aa53f2c1c51891a92b9a4a7a807d3d1201d518637e93f2b1a75a4cc698f269d8f22cc0f48ec6afab32ecbea5105b0de22e2afed5fd1169496e92d927b2209613ec24984e9c573184a0756899f725a2294fd29f1c565182951c8bb19663eb4951533186ee0de499856eb9daa62128d1cce72345579e65e997caddb3ee4c249796b237339c80b991aafab65f4cbfd47332fd55ce9d291e3202e3322bb0d0711e39504e7d69412a22b47fc90055bbab7642329f5c1e927d63e3ca1f949cb0df1c449f951d79f72554ab2cd1e32cb15ea67dc94aea8c32c1ca9e984f2d115416aa09504a88730d48ea8c3f1f52478297fc8bf0e22221c86c4f61917e221c7b05061a0c222e27e7c0351f9d418683088bf25fe22ec3cc88670b7222d4a21829928c20a140b797b121c54bfea2185b9116a4bfc2d698aaa5ff5184a2185b9116a05bc83088bf25fe48d43d187af0f6222f40a884a323964b4490997a911594bfea3494610b7222d4a218299050a05bc83088bf25fe3f447ba81ff0402475cbdd88b8a3af0a640b788bd02a2128c45c91d70e2240bcc37911522320f341749760aa0b339c65d8cd123453d8638090d8aaab334478b8ce92aa9510e83088bf297e418445997711171468e9d291a2a4fb073c85ec2a1217961f620b987ca8c3518483097bb11715186a309061117e22ec433927d246a510c83088bf1ec21944327945ea887438c45c4f619ec222e445794611176209c93e92350b7222d496d88bd02a20a6483088bf10ce180487a84a321c6459c32594430e2e5414b77926b1b1258dcab982e92fa9510e91a91670ca24ecc23892629ec3518483088bf1176219c93e92351166192c87188b8a8c3418493e923528c23d84830927d246a518445f9443116622e438095050b7222d414c88bd02a25134b7688ad079a0f3cc718935094621aca9891191dc23d8caf390e322ce41f47bc85c122e6428cb75952ca8874184a3094431171518645e927d28c20544830923511725a64a3597710b7222d41e783cd205a5752a30d27d246a418445997711171575645a829922ee5e0caea8d9d267549f6830927d2f7622e293ed061117e49f438888b8a4fb22f493e9061117e22ec43388af0f32209ca3085b9116a54149148f1528d6459c328864f11660a640a890f92c6e517c96a93bf269d40fe3cc971ea54732ec67392a3236a421c8d98f16aee322fc44396989ccf18746fd5699ad3222fa93ed061117e49f43d887af1cce16e4a3092d1268222b293ec5b9116a513483088bf11725eec45e8e6702a20a64251871128c25414a35888722f20bac93e96372ee1399e83088b91166510c45f8e6720c222fc45c871127e5399e45b8711110e54143d887af1cce192c81f97bb117a5b5c2d9945eb36f3a1c24099b6add30a84c1d56998e225412b64d23f05c222ec30088672d9151862dc88b502fe22bc83088bf1172518443587012d3222ec300882725da22fc3cc8f632bce66d2b4cd06111725184a2188b3117e1c042dc88b502f25eec7b188bd0946472cb4c87af27e65ba46bc804506be4b447e3933b1eda41cab74d061117e22e4a2187012d321ebc45997bb117a128c2dc88b502fa21acb7489132126)))) (q (q (ReplayFast.packedGroup 6 0x5c6438897f71cfa19642db8ef6b01322c445688b505420134a368da12c224db445d957f117a22bcc04826504d222e43d194e32e3251eca4c946f06a23cac0999491043d602645888ad116a0a84026946d1b4258449b688bd2afe22bc45c87a32e3251ecc0498ceadaf3fe4a3d971911713fee77088bd28de1bbc7bc88bb0f46538c442948d2d5e3d3c7548d9322aa3a1caca8deb11724514b8c87112fee196c32c8db91eda36746cc939f0b6e1c9cc334db9917604b46dc9978a92352446df910ea6db0c3423a936cac2322c445a946d29e63de4abf88bd0f4622b415088af110a3ed495e81791d5e632cb0886ef1eda52648338e8d2e5e22e477097190e225fdc8a286590b6e39f477b5611915e22c445688b5054251b47da92bd14622ae45a4957f18c222b415088b921562f948db8b072372291c78791bd239a4a1caf888bd0f463abcc658bd12a4a5a2c67788ad009a36845878cc7196622ecb8c947b159e52648d4946f2df20d44b08835f186a6354ae9959f2392478277bd8671cda1c9c77b573ba8de633abfec17f21865ff2a71d04b0a12538c78a50bfa6ea5be485f557f8b7222e4abf88b5116222b445d84f509a20134a34973b04ca3824457973b1d5e22d4abf8265117a22b445884cd09a25d043d188bb0e223fec7fc947b28d242ac5f28a31236e2c1c8dc8a4715723c3c5a491bd239a4a1caf886df17a25494b458c35077e3edc63085330a6e33bc5878885198e32cca6088b7183e429c2d9936f290a599c937945f295a507c93a90bb29a230fcc248c291e225b5a704d41128063f62a60c8bb09ea42b4795947b0dde22b415087a3009a16cca608f7b32f2087c7198e09090252ec46496a51bb23f12b9dc8bd115a22c4026957f09a25d043d188af117613d445a82a10e223fec7fc947b28d242ac5f28a31236e2c1c8dc8a4715723c3c5a491bd239a4a1caf886df17a25494b458c352c9a1bac1df8fb718c214cc29b8cef110a331c6598f7704fa3f7cb9d93f927ee4ca4985950d2b3e4724937941f217630fc6148c1f18421cac2d9971d1d6a53047bd93deae771baca3d86ef0e2222f43d184cd117613d4442973b0b664dbca2f8eb5298218347bd997926f654548a8946f32625a92b9dc27d0dd61bbc29b88bb09ea22f445b85b328be3ad4a60860d1ef665e471994592976372c22c973a9ff755fc45a8711116222bc45d84f5099a1344267974121562f9451891b7160e46e45238ab91e1e2d248de91cd18c24a1caf888ad054222f43d18cef161e22140268cc7196651a48698da11ef23fec13281791d5e42b47bf90b71e562f44a92968b1e9a52649e2906728de5cbc41b878106a22b3c77093bb1eda3fc461a96091b322c6cbd68b251d024be48ce4ffb916222b445a82a1009a51a48698f791f7e3684abf871118c214cc29b8b49115e22ec27a84cd09a2133cba090ab117a1e8c2628b07148e2ae47878b0f110a331c5f28cb314623ddc7fd88ad054201348698f791b421c4445d84f5099a22f43d188850dde1bac2d9876b28be3ad487296ff0c1a3b847bd8edb2e5e565ccbc4ffba93251bcb97948d20d63d3ca7b8acf319e3b847548d9316363fc48aa8c351d0e497c592959505ba37accbc91230422083c18f848106324e7c598937f17a25c8c864950d2b46424c60f8ffa9e9b3de438888bd110a1bbc1aa8ee10ed64392abfc5b92afd42b645d8133215a65e2abfc8bb116222b44579889230233bc1508c61117a1e8c85584f5146246dc58391b9148e2ae47879287161e22140268cc717ca32cc5a4957f237a57c45e891cd2a4a5a2c7a68ff929325cbc41b8833159e3b8478984d307ae0f64a0d8fb521a63abc99d8f79011a419c6cc9145163622e461a97ad164a3a0497c90a523393c4e45888ad1e9a3fe4c44804d1e265adc45c8711115e22c445688bb117a1e8c7a698891e264b6c95c8179157228c48c09499159e46a47fc972f1dc251bc8558be5236e2c1c8dc8a471e1e2d248de91cd250e57c4abf8bd12a4a5a2c67782a103ee318427a8b0f110a01346638cb309ca30d49a790a7263a51a4c818da1163652b4a6a929f212663545ed908325ee30acb24955ca69f22ec27a8c35146246a477090ab17ca46dc58391b9148e3c3c8de91cd250e57c45e895252d1622c48c08cef161e22b40268cc7117a32cc45b8c2105c254e4b3394cd1b3e37b48ea8f2b25423a1ca0c835131aa3a4c1858f6d2b3e506cb0496d300ee4d3c7bc993aa33b543480290932b3e52bc61591c9187e47547d4919d2832507c8f256b782f222b41508f0528365adc99d555daca65572789c8b1115a622415081f723253fee7fd959f1e253d3645c88bb116251ec37788bd115e22b4c44957f17a228c48db8b072372291c55c8f0f250e2d24af891bd230233bc15081f718c21e8c27a8b0f110a01346638cb30e224e447a684d3098e0f5c1ec982328363afc7da828304fa3abc99d8e8d28be530430692751ef63e847db83bf1fbe30d4cd690a729a26124a708f1131aa4bec60f872b2c665b4a7d0c8ad009a434c6cc821b2d6a5e3c1a88ee128de3e827a6c711117622c4a3d88bd115e22b4c44957f17a228c48db8b072372291c55c8f0f250e2d24af891bd230233bc15081f718c21e8c27a8b0f110a01346638cb31e9a3c142649823336205f40bc8eaf2676) (ReplayFast.packedGroup 6 0x5aca7e9ccb318c242ac51891b7160e46e4b0898c526be2d24af891c530f62f94bf988ad1b163fe436f8bd12a4a5a2c61a88b31fd62c745238ab91e1e2c3c592950d17b2567caac91d5283222e41df83c1116a07a467788b10552331c45d8fd30dbe2d245238ab91e1e2c3c592950d2b3e318465988bb146235ec6bf8e9924be574c937941f217630fc61596012a7a3c748d190709fa74a9c8538eb9232649bc7bb941f050609f4aa08fdf23c642ec6738c3f235e30ac7e996011e2e54f48d98f1d098a296c7dc9900aabb22dc60f90a71d7230a49378f77187e507caae52a79966318485591b7160e46e4c62935f169257c48e2987b17ca2f44a92968b11663fac58e8a4715723c3c5878b252a1a2f64acf955923aa506445a8cef115a331c6108c29187e3ea4a0f8e592f3e3ee478896052c0247e495390ab157233bc4568fb9159e575272cc8bb0a1207a4659925f293a557685d828304fa3f7a8d1cacf31e9362eb0888b3115a362ca3695fc9b175fcc45a88bd0f4622c4456961111660aa402688af1b161bbc1859499291a052c9ef4d8bac2222cc45888ad05520134a2183512df241ac6c553dfa7be3db26c5c8b3116222b4154804d28d2362a97dc8b3116222b4154804d28da362aa21ca31236e2c1c8dc9611318a4d7c5a495f1238a61ec5f288b31fd62c745238ab91e1e2c3c592950d2cea54b445797f318c222d40f488bd0f4633bc45888ad0552331c65988bb28de12a424b94990dbe2f44acf8bd92ab2510c6bc8d7d0266090c80e95d3117230d477188b7183e429c61492fb098a6602a21d44317ca28c48db8b0723725844c628b492be222cc7f58b1d148e2ae47878b0f164a5434b3a97f3117a1e8c457946f29321b7c5e88bd92b3e5564458935f238a61eca968c6119de42ac45682a9009a331c65988b9186a429c8ea926f2832507caa091a3117a22c4b0888b51172220c5f28a31236e2c1c8dc98c5169257c44598feb163a291c7878b0f164a5434b3a8bd117b2567caac935f238a61eca9697f318c207a43d18cef115a0aa40268cc706b255741aa8c2b1dc258048a791532a7a3aa472c998d1e39468eac08f1d2a7a58046158c3f281e42ecb2c8cdd19be1fd47228acf295d3b8ec3d8be51fd62c1c5238f0f161e2c94a8696752a5a2f445ec959f2ab24754a0c91df03d222b4a4182831dc63084853926f283e550485d8ce7187e46bc6158fd32c023c5ca9e91b31e3a1444ad14ee397ca59d45ec955930f654b461499a9098a144497d982d287d510e5f28a31236e2c1c8dc9611318a2d24af888b31fd62c745238ab91e1e2c3c592950d2cea5fcc45e87a3115e51bca4c86df17a22f64acf955926be4714c3d952d18c233bc45888ad055201346638cb3117630846149443169258444598feb163a2c1c5238ab91e1e2c3c592950d2fe622f43d188af28de526436f959f184230a45f28a31236e46e4c6295f12cea2f445ec955911624d7c8e2987b2a5a318467790ab115a0aa40268cc72aba560445c8c35159e5752a21d9a919ba337c3fa845b1c8a560478896052c02510c45c55d5996631848db8b07237263149af8b492be24714c3d8be511663fac58e8a471e1e2c3c592950d2cea54b45e88bd92b3e55648ea9419117a220c6108c29116a07a43d188ad198e46a4c84953d2c0247ec7d4941f2a82575426291e3247a4a84771555d996622ec6bd8d7f1172574c61a925f2ab95fceb0888b12fe616e48d157f391625fcc55c85b918c228c48db8b0723725844c62935f148e3c3c5879871238a61ec58e8b25117a1e8c458849f117611f418688ad11660aa47f5804d198e2f9465988b5169207a49a2950d2cea54b47dd83c1077e3fe445c8c350dbe5c64388945d17a2567c8258bd92ab24754a0c950505c2589c6598c61146246dc58391b92c2263149af8a471e1e2c3cc3891c530f62f9458e8b2511663fac5a4950d2cea54b445688b1117a1e8c45a8fbb186a3fe436f8bd117b2567caac91d5283222e438888bb08fa127c186934528ba412cb8c888307823edc0f482a9009a0b84b8e88bb05c211f41868d7f1f6237b48c9847122455c7675d8f1d2a7a58046158c3f1f52507c95391f918423ae439591932f625c748a184710a6a09f407495112d4a55247008e05203554166308cb3117622dc60f90a71852464cbd8926f187e14d413e941f281e3f7ca8251a382e222cc456946d2bf94a9e6638cb32a82478c45e88bb2e7e32ec66892a7234646d466e8cdf1e2e1fdc8d997d7222a421a7ddc8bb08fa127c1869345116607a445682a9009a3eecb7c835f2de643540f488bb08fa22b415482e10a12589ca4e8d8b04ce02f405f94fca1ab22dc38390db2096435409997012c4e3d7ccbc8325011a11c49d797fca1ab07a445682a9009a3cac6c593e1017a02fc13397fcac4f589c45d53dfa8365822b08c5b92c21413e82793df21a9584645e88bb116222b4b0887a3026a121c45a816f04fe4f1cac182a1009a51b4806987529c65b5c0fa81f324f636847b682d7294e372c890559b84fe22ec09a84f503ee508cacd93d130f342b4c3c5611ac221954abf88bd2e3222e2b08d57f117a5b5cabf88b1117a1e8c45688b5054222bc442804d28da3efca798da11ef258449b698090dde0c2ca4c972f1dc23fec757933b3196419c74688b9228a)) (q (ReplayFast.packedGroup 6 0x22ecb088cc7117a32cc61a9961185658045679650adf342ac5f28a31236e2c1c8dc8b49148e2ae478791bd239a4a1caf888af2c2222fc45a81f7116222b41508c61117613d40268cc7117a32ccae996f90a7633bc71b8bd12a4a5a2c85686ef061651b48698c35335e04cc6b68fbd1eda5b0c7468d99183e5d4c10d85b704ca36fc7f7948d293166be45682a1009a434c5f28a31236e46e45238f0f237a473494395f117a25494b458cef18c2331c45e8e8724be3a648e8941923be3ca478b940d235e339caa0941f24de4724acf85b70b664f647f78b1d163652649ea822f26765232856d0ab17ca28c48db8b0723722d245238ab91e1e46f48e692872be222c445e88ad009a584445f88b5054222bcb7c8e3717a25494b45853b19de22ecae98c61198e32cc8568fbd2b3e2f64aac8c35335e47546109419214e666a856c8b1115a22d4150804d2c2222fcb7c90ad21a63de48558be5146246dc58391b91692291c55c8f0f237a473494395f1117a22bc71b8bd12a4a5a2c29d8cef0a6e14cc45d95d318c213d46638cb31e563a1c92f97f306a25e3c74c84971dc230d48e8941923be3ca478b940d235e339caa0941f24de599c8e48c212b3e1bf49ec8b1d1636223c7f5990304523fc4a86937f2b464c2a856c1f7117613d402680bd017e099ca1190ad294e5fcc6dc4e378a761b7c415946d1efe553471b861d0b663fbc79a8e8530ce5f8c748923f2e760c7c190831b26d6487c6d356f99176574c8558be5146246dc58391b91692291c55c8f0f237a473494395f1115e22c445688b505423184b0888bf117a46046778c351de649e47de8e872df23a64187830b27b22c6cc9593d525753ef65838f0f161e28c4bce98d5159e46a2779c8b50dbe20aca36954d1f69580e1af8d7b117622f461a88b5117e460467781f7115a0a84630804d06a25e3ca3784a92c0622fc0fb88bb09ea02f405f95b5284637848b4992b1de636e47de8e050a4a5e82b01cee51d7e3ed4085810d050606047ef92791056580c40d527997a22f94b3a952d2b3e2f6493c592b817a64aca0d53d99e1e2c3c5188b252a1a56c4cb59760adf33a1c45d88b1117a58444578c35116a22fc8c08cef21562f9451891b7160e46e45a48a4715723c3c8de91cd250e57c458788ad054231840268cc7294e5fccb7c93d91b7220ac7da8bd1267606c4a92960915c22b3cb4588b3163646a494f93df31aa4bdc8e453d99e5622ec45a918103ee22b415084f5009a529cbf9835128de36e48698fb503024cec40d8d9d27b136e60fb88bb09ea02f405f941b2676508c6dc9136a7bf32cc45d95d324be49826c5c8b50a764af2823d16703de411ab08c5b92c215fce7958e871bda5e3ab39ca31236e2c1c8dc98c526be57c48e2987b17ca22cc7f58b1d148e3c3c5878b252a1a59d4a968bd117b2567caac91d5115a30a461f8fa923b6477c8f38f17236646bc67395412cee59ccb7691f91e224f2ab08ca31236e2c1c8dc9611318a4d7c5a495f1238a61ec45a88bd2fe61e8c67790ab11663fac58e8a47198e2f944588cb318c2362c0b78181115e2ae4c658f0f17a22c3ca928b252d165434acf8bd92ab24f7c45b8c1f185222e461a90a723aa30fc93794192cee503caa090bb2cb2337466f91ff0fee1fd48fc90711b0a58029efc8b1116a362c0b788af117a5fcc3d1818131962ae46308a31236e2c1c8dc9611318a4d7c5a495f1238a22cc0f48cef115a0aa458e804d198e32cc45d93df1f6e0f047fc88b9186a1bbc4418711254e35e46be8133048640747af95d31dc63de424b835d28854a9e6598c61215628c48db8b0723725844c62935f169257c48e2987b17ca22c445a8d8b02de22bc45e97f30f460604c658bd12a4a5a2c4598feb163a291c55c8f0f161e2c94a868bd92b3e556445693df186a4754a0c88b9077e0f046778cc7254e429c937941f2a823964937941f15723c3c5878b252a1a567c65988bb146235ec6bf8e992ba642ec61f8c2b2c0254f478e91a320e1396672c979f1f723c44b029601185630fca079659159e52ba72cc8b502de2ae445981e9169222b41548feb163a291c5f28b071cb241fc7438c3f035a4fdc6158ae120994a9e5f291b7160e46e4c628b492be22f44a9288b31fd62c745238ab91e1e2c3c592950d17b2567caac90ab26be4714c3d968b18c233bc6638cb3117630849538c291af635fc61f925f2ba666caa21d6a521c94f7e45888b51b1605e4b0888b3115a01349ef88bb0a122f9451891b7160e46e4b0898c5169257c445888b51b1605bc45788bd2fe61e8c0c098cb17a254944598feb163a291c55c8f0f161e2c94a868bd92b3e5564855935f238a61ecb458c6103d233bc45682a9009a331c659944306a25be41af835d25f640646be8133203a533cae988b9186a3b8c132982523c14f7e18593de9b17584445988ad1b1651b4afe4d8ba15628c48db8b0723725844c62935f169257c48e2987b17ca5fcc4568d8b1ff21b7c5e895252d1630d445c83bf0782318445988b503d233bc7f58b1d148e331c4588cb311762ae47878b0f164a5434acf8bd92ab2557455c97f3115a362c7fc86df186a22e41e08c61146246dc58391b92c2263149af8b492be2471445988b503d233bc45882a9163a331c65988bb1fa635e46be813304864074ae98ee3092e) (q (ReplayFast.packedGroup 6 0x5eac45c8c35115e2ae46308f19250e46f4af8987b1f8242ac9dc97a52836497c6c591d11f6e5064a608cb318c2308451891b7160e46e478c91bd250e57c4c3d8fc123a2506467788b72df22f9445d86df1d7e4f14cc8976d283e2c6c93793d9328153065e895252cce49bca0f998b1976503c61f8c292b3e4f648278b1b27ee14640a8902f2dee3a1a957cda1255d66deb7c88b10b7266dabd5c2a12f5566de45d83cb115a013445b8509094622d49a381f705425eac45793b92f4a22e4a0d99b7098a133c29985371b163edc7fc83bf0dde530437586ed0e2222dc45d82e103ee0f2c284827d24b216cc76a8eb51d0a541ccbc94591ef6083c7b8933324ee51ec99394b8a9833ddcc108181329a5304b9c59b7917622d49a388b72772506c1e585092f4a0a840fb99751d9245c47da827d02fa4cec796807731f64e7ccdb996c9b1722b4026972d1b425a3abd5c1f71176142409a97ab04fe05bc9e896aaa55f4abc743569d916e5be445d88ad116216e4b4e83cb116a362c05f92b72835584645a93470542584492352b79e5a4ada704ce2f1c895be62d696f8a89751eca25504f960e2ae478c8b0f115e4c2c78895ba9d930a0c76455ab986a22e465988bb24be56aaa0bc8b715c22b8ca05914903ba505c8975165916a13d48b2903107ae64acbe055bbaa1a4ca458398d52a1a53c694194d49ccf20ac73398caadf35be445c4dd3a452574c1af99078066641a8ebd1b7160e46e4943985123ae3aca7f6d5cd1fd9613e0b7827f117604d424393c72b353c9e5838a471e1e2c3c58d8b25116628c48db91b9250e22b4b498f27309e3c72914ccdd19be417cae98459021648a29eccb07148e3c3c5878b25115a28c49ec950d2b623a64aa98fb91e3964ae05f992aac2302fc0be8fb4ae4b5c9488756f98b725be47db9611117e22d46e986ef278a1bf445b94f12b75374e45a9611117e22b44588dd32c2222fc45a81f7115a22c475c95af115a22d475c9611117e07dc45d84f5116201348278e09117622c4b0888bf116a53c437e96f91f6e16cc9e2945f1d1e3bcc29988bd23023afc55c9961183e22b475c81f7209e3ddc0be8f2d21562f9451891b7160e4d7c5a48bd1239e47348dc8a471e1e4a1caf895252d16429c67782a1186a0efc1e08c611fbe4724acf8fbd2b6a296c7dc80e91d0e5b4c99d9423305d3f7e65991d12832331c45d8b0724de507caa091e31e523c5ca0691af19ce417cae98fdf20ee042c0ed90fb24f24b9a6e9c8af04fe3ae480655af84fe61d293cc2411635413e6598c6129e2429c45696f9186a42ac5f28a31236e2c1c9af8b49117a584445f8fb7117622c445a91811de63afc5e891cf239a46e45238ab91e1e4a1caf895252d164744a0c8b0f0a6633bc1df83c1198e09f47ef91df1e523c5ca0691af19ce5504a0f926f2392567cada8a5d14b64fdc2ef94d531aa2b3c8d454f1917a584445f96f91f6e22ec45888b523023bcc75f8533115a22dc61094f11572658275fc6df1efe4f142d9870f1d6953c645d82e109ea121cac194f0b2c342ac5f28a31236e2c1c9af8b4917a2473c8e68fc1116222ecb0888bf116a460467788ad2df230d41df83c118c2291c66388bd196646e478792872be25494b3391d532c25064614959f2b6a4fdcb768fb92b5749bcae995aaab6b2c1c7878b0f1e224c2cc6a950d281641da779c8b11176584445f88b5230233bc0fb88ad05422d2485596f9186a0efc1e08fb718c2291c66388bd17ca32cc51891b7160e4d7c8dc8ef32c522f4455c91cf1e1e473494395f12a4a5a2cada86fd214e3ae48c98ebf02f205f4141827d1fbe413c93c55b59162584445f88b503ee22b41509193117622dc1708c211162584445f88ad116a0a84b148ab903ee5be41df83c109ea05e40be8f2d248e56d405e95af00ee3fd481883b51636374c9ef5629ac5222d2827d2612cce307c796904f2a3a56d47bc90311cd22c6c9ec504f917e3cb4b6995b4a7bf2c1c5238f0f161e2c948558be5146246dc8dc8b49237a473494395f1116222ecb0888bf116a460467788ad186a31849ef8fb91e3a56c493c56f98b725be2973ccb323a650647878b0f164a5434acf8cc7117a22eccb0926f1856507cb0095412a7a478c9738f1ca7bf42ac5f28bd1146246dc583935f2372291c7879287238e47347e088bb2ba6584466395f12a4a49e4b338fbd27bd460629d9180adf3584445f88ad116222ec45a96f9026a121cac1827f02de40349e380bd2b355be68559611117e22d40fb88b1115a0a845a48c61117613d40268a47198e22f45f28a31236e2c1c8dc88af15723c3c94391bd2be24734b7c93f72652368482793e1261602f405f812d04ce5434a1197fd1de64914b3a952d19de665ab7cd0ab17ca28c48db8b0723722d245238ab91e1e46f48e692872be22c3c45788b1115a22d41508c611176584445f804d198e22f465996f92f3e3ee478898d52cea54b4b01830d19de30d47d788b51c6e3bca7d7cbd12b3e2f64aac9961185658045679650ac0742ac5f28a31236e2c1c8dc8b49148e2ae478791bd239a4a1caf896f92f3e2c3c4568fb91e226354b3a952d06be22bc45888b50542584445f804d117a580c7d78e3719de2f945a48a31236e2c1c8dc8a4715723c3c94395f1161e3c44c6a967517a22f64acf955918c2) (ReplayFast.packedGroup 6 0x33bc1e6941b148e3eb4b9694f31dc2106c7bc8cc923be479c78b91b3235e339caa0941f24de4724acf93d9209e2c74c2488871e3558862dc88b4a5ab09f496a5103a20616e45a45103a87e22ecb7c88b1268e58442d688ad186a013452390a70e0e318451891b7160e46e455c8f19250e22bc85584a31f5a2f9465991bd2be247348818d792f3e3ee41af9621209e3c447da8bd117b259d4acf941b31ee55648e8926f2832507c9d28ff31ff216dc2d986ef0dd63b541a99885116658140a881e92c0230ac61f97d519de05fcbcd912908463cea881c8bb2df222c4b0887071c0635f4bd2904b2fee6534a3590db0b663e4a7f9c5ad115a128c026835f1f6a506c4578d792c4235dc8538c61146253cc982830d1eda3cc47f94e038b5a22b41508707094616dca3485b31b163fe437786eb2e6e5bacb4c543fa87e16e45a4543f91625be4b0888af117616b427a83cb2f4a58845e89181268e22b40268a47146246dc58391b915723c6494384a31f5a2f9465995f12a4a50fc7dc835f209e3ed45ec959f28365564961835f1d2622bc2d69621115a0134853870718c2128c5188e8d1e7a3e4c4438ff31f6e3fe4377945f28f60d4c93a8e02a87f42ac5f28a31236e2c1c8dc8ab91e3246f48e692872be222c4b7c9611115e22ec2d684f507965e94b108bd12a4a5a2c8c08cef03ee22b41509347186a013452390a718c2128c7d68cb30b6e51a42d98ed51b160efc1e08ff90dde1baca2f97371d6a4fdcb4c904f1f462f64acf955924de507ca1f8f7b2dfe440c6648ea9217660dc61f8c29183e05f4796912b30a94b0e99d92c29fe722b461a926f283e3ee474990ab17ca46dc8dc8ab91e3246f48e692872be22f44a92968b19de0a840268a4709465cb47df94f32c123b846c98f7916363c6c78e996b2a7a58046158c3f21765fb4887543f83ee22ec1e584f532f24f4421a8437287d588645682a128d258848658fb71b155c960a39724ac2358447f98c61117622c4b7c84a3336e0d7c9399735117e0f2c0228fb5146246dc58391b9116e488c55c8f19250e2c3c1708f8f18422f949a3817f02fa4cec61a8cef248e421490f85330a6e09b428c83af20ee2d2458d91bd2be22c948e6950d1f8222ec45f83cb1f5a32cc94488bf11760b847d68cb32dc6102cb6183312a0d4a261a9831b06325b0c9449538ac2316e445a5273886a12049394ff3b2f616e445d88b12df25cd425199b7008a0d7c7da8ff3268e22fc1e5835f116e0b8425196110542506c29985371ea644a413e8d6b243e42141d7850f321e4964a2c92729fe716b445652c39eda4b0ab9ad7350b7222d2b9ac5ad2e6a16e45a45735984266dc7c78be5146246dc58391b92df222dc9118ab91e3246f48e68fc1250e57c4b9a88b102fe33bc251804506be3ed445d9347115e3184bcf8fad196622b45238fb92836413c61a90cb3282567c8ea8c29283230fc7d4941f274a3fcc251804506be3ed499d88b90e2222ec9a388ad28363a340be88b705c214241e596d306f2487c7bc8f31075e0ed42db8ed51fea1bbc3b5969a9feb3fe496d8fbf288e042cc878ff50a6e5f627f9d1e71e2e46cc8d78ce71fe632ecb9f91f92c022b3cb285735ae6a16e42d68c21336e3e3c5f28a31236e2c1c8dc96f9116e488c55c8f19169246f48e68fc1250e57c4458912111764d1c251804506be3ed44578fad196622b45238fb9209e650445688b90e220a8463080450946506c8948e8d2196567c61499811ff21bb437596eb116605440469175039166064568c35054201146bc8d7709464c14b968fbf061a364c67781c92fda6602b9ac5b911693ed6175830b06a5448689088b503ee22dc9dc88bb268e0d7c25182a1283622e47da8f750e22133c299853704fa44a403b97351fe944862d688aca2533db48944ff583ee22dc45d82e10a1201dca2a8ff5273e3de41d792592a0e516418c83a72cf1432e45682a10dbe52fc7fc8fbf0dbe20ac96d8d86ab5f56bc45a59b78b5a66dac15d82b1d0d59f638888872cf966de2dc99b6b24322ec23e9920b36f30848558be5146246dc58391b92df222dc9118ab91e322d248de91cd1f824a1caf888bb116222b461a88b9336e22fc52384a31f5a32cc6308711219633bc8908ff90dde1b7c37686eb17a25494b3395c1169222d4b7c88b724462ae44568c35117222ec2848c211f5a32ccbce97a5246a6214459967303d2332420b8eecab83497cb9b926f27ee507c82795c12fa9448645896f9116e22b4cdb88b528da432c67788bf11721c4445d82a11692488c55c8c3505c201342848c2109463eb4659972d1b163684174979d087604ccbd29121246a106ca598cc9257a59cc44390e128f64b6c83552bd8dbe4b6c95e50cb98c230848558be5146246dc58391b92df222dc9118ab91e322d248de91cd1f824a1caf888bb116a22c44568c3511720b84cdb88bf148e14247d68cb30792432c186847d2fde5c1c5e8912d20f63aec92f95252d32413c8e896672b3e50649378c29283e30fc9d2940f197665f495196d708225cb295ed8fd1d0d432e45688b5054222ec9a3804d0a120f2436f8ff921964af46d084632a1d432e05e941b2196610acdbc5b9336e5a7467788b72df222ec1e588b1115a013452385091842128c5f28cb3146246dc58391b9116a2d249a381f70542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cecc4c591b987e4a34b1a9419283e55048f1991b334d58e6a0f8eb12c0e65fa76ac8b1009a22fc36f97bb1daa20ac45e963925b64d92cd4c8bf1daa5dc2b44ca47115a5e7cb445751826a09fcba857db98422f64ac68bed2fb666a2868d9152535464e950919aa54722f46648fad23be4a8ac36c71730d9494e45a946d0b5a494a958c5ad2562464a988c18102de4c428fbd295115d5d26a0797492f653b1645b8ec523ed5d36ba688b4a4fb05bc93e574da8360a849254d9baef63cd289dceaf313147de8fb913ab2c713a4cb1525b915e3ad49885107a20e5262c13c8af2ef620acc135311a62222ba942d26f187e507cacdceb1235d60a60a5948ca35f503cb0391e31e523c5ca0691af19ce646c9c9d41319615ece8fd97b2ac6b58d47d4528d986a4752c41d88325193f6e45e87f11fb54faeb3e88b8b13f17e482d54f1916a22c499d9838a6534ca4a784f1d960e2ae458d8f1d116622bcc4f9650a7e34fc4cb493eaac4317e4b1056f991625be4b0888bf272616e445798931176121c09a84f5116a07dc8a093dd04fe05bcc14959b27a24a1492d98791b363a1c45e92351eea0b7441c8299223e5d34459845b1c9d61e645d813509ea4f44c3c9556a727584445f939303ee16e445a5393917216b49c985b916914e4eb7c9611117e4e4c45888bb115a1b9c8689461116e13d41e5988927e64f9c8b697590e1e3ad4b0d8cc931422c6c8eb8a31236e2c1c9af922315723c9c8e2853b19de308461a8a4718c25e947d68cb327b251c47e0999f2df222c4b0893931176419445f90d128c23084c5088b724462ae47938b1b23ae28c48db8b0726be47149ec94711f821b9c27a83cb31124fcc9f3916d2eb21c3c75a961b0a7664bc2878cef0a6e14cc61a8a4718c263d46598f83105616dc41e8acf1cca3dbc9e986970d221744c10980d14ba505c8e8968528322f6cc799990b33f2f445ec958d23aa667ca0c8c293322507c93793f92dda5f5c82b8f1d32d6596ab0dc8bb079620e4207961b2a714346b7c9611272622ec86893e727e5419645988b9314362849f393f2b1eb16b445c96f928c25be4458961127261b9c6308c35117e22ec1e584f5196628c48db8b0726be46e445b8c2105c2488c55c8f19250e63d4c0293f32eb26224c50916d0e1e14ec299853716363c9c2878eb525e633bc832881529324714bde8bd1257220a4a23883d159e4d24a83957b1f8210e48e894193322507c937958d1fda3824adf58f5b00a4342c84d53d32123a64c7a5393adf24e4ca3088b8a72716e42d68a31236e2c1c8dc9393318a4d7c5a495f1238a22d445e96f910721b9c45d88b705c2308458e88b318c2331cb0888bf09ea22c465988ad300a40c48b2853b19de526491a87a72b322ae445c8c3527b21e0cbac8ebf302651c4bf18bd11d163f0495c958d325253348ea9987283230a44598feb163a2c1c78c8b0f164a54345ec88ad148e57fc841953d1e3a4fdc7dc95aaa72722f4b7c883911724e4c363888f27e61c3c2db95849ebb3d7476255fbab2a116422995faa78f5164aa45611adf261bc45c56218c3a5bfacc1c8b90f161c5ccc15909960e22cc58e8feb3211635651898d4b27b196493a58d5a09e4fdc5838a3115723c6458788af31aa64f471794d4aec3525c9cb58f5957228c4c7a9760b27b2c1c5188ab91e322c3c457904f327a6352c84d9092a7956fe55c8a3123522c1c78c8b0f164a22bc5238fed2f3e5384a6a95bf1afe6424a6f4fed946246a45838f19161e2c947f655b990565f8a8ebca47115a28c48db8b0723724a1cc2891d71d6665acadc56f98b5a5be42dc88b4adf35be445d9621117e22c4b088135090e09fc0b793c7201d5846b7c88b1115a22e445d9621117e13d41e597a52c221bf46c68fb7077e0f049e28eb90dde556445f81f7268e01342518f8b0a3214cccc58f2b2bc65dd2cc5cead1f6a0ba4cc592731f563fa404692c2b3170134251982b20325dd2aacc8b3163632cc63096112df222c445c90a7186a42ac5f28a31236e2c1c9af88bb2c4222fc27a83cb2f4a36342dc8b491f6e5f4c5e891cf239a46e455c8f19250e57c4a92968b23a2506437e88af230233bc9ec959f17b25564937941f3322662c447936f19765214a078c3f18562b3c8494d8d915a0a849a388bf079613d4251972d05d6592ca798fbf1b163634086810b06be49cc6d38d9d2cca45b4299990eac4358842dc88b4ac4322c4b7c96212c2216b445d813502de121c13f93c7201e128c456804d054222e47018d7d1b025aaac77d8ef116558de459815105321464b1b5621ac4222e488185b91691440eb7c88bb22060f246779611116216b44569347079a506c91a943f186a291c853870718c228c48db8b0723722ae478c9287115e42ac7d68be5196646f4af891cd2f365e7c7dc90cb209e3c445e88bd92cea567cc7b955924de3fcca0f8ff92faa16dc3758c3f310a4f2c615579badf222ec8818935246a50fc45896110b5a22b415087070946380c6be8d8102665e6c1e08ff90b6e1bbc3759885116607a412191112e725054b7785131d5a4b54c18579b99663184b0890a72df222c445d85ad115a30d48558be5146246dc58391b915723c648de91cd250e57c44579103246a0f249a3943f1c0635f46c0979b10564af2bcdcbd12a4a5a2c8e894191d2e) (ReplayFast.packedGroup 6 0x22f4bb593b9116248cc49082a104fe05bca0d85b91ee9663e2dc88b4ab373184b7c90a70b5a49bc849941f185630fcacd5571917255c445b998f28b622c4bb888af2aaa22e461a9683331e55c455c8c610b5a291c2dc8b4925d222ec6598ed52ed622f41e5988b19de2b3c45e8fad146246dc78c8f23233222dc8538be5183e3324880909b2be24714c3d8fc124c265047c593cea5d316cc45b86fd0eea22bc349858b10f650f441392e9290e41149ce8ef91d0a4b2c9a5577191625dacb4185b9116a0a84b1452e9916e21ec974598f946246dc58391b92df25a0c45b88b9214e30d4aaa90ab17ca55c460f976b117a22c456799a3250e62240fb92af115e2ae48d48c610b5a50ac52385b9169246f4af898d5239a6504b448fc123aa663c677817f25615a0e45b95712d065dacbb888b90dfa16cca13858b0b5a291c3ba8c610a7633bc8538c352aaa42ac5f28c1f117a28c48db88b1159e128c02699a31e4646647978cb31f66646cbb84fb3915e2ae43499101213616e45a495f1238a61ec7e091d128326644a0f926f3282599c9e79525312e4d945e899a704d606042bb8fb324925b42797c8b72ae25a0cbb888b90dfa16cc2c5877510f64f0cc8d88af287a1a4c41386011df2411474292cb0cc249d4797542b916e1bf43ba879910ca16cca15964d0cb24f142db8e8531da4b12957c27f209d5a0e51891b7160e46e4b7c88b9116e5dacbb885ad148e318429d8cef214e30d4aaa90ab17ca55c460f8cc9117a22c456799a3250e646c4578ab9235216e45a491bd2be263548e699411f82474c937941f1d625a246148c3f235e2194869942aad135be441388b1054201342518acf160e16b4518959f25ee1b7ca3697d32d1216ccb4185b71f6e4abc82292db31f9646e458976b04fe413a76ac5b911695dc62dc88b4a84f21ac7c99426ac231b9c413853b0b66584475a87050f364f149f786f71039584637385b30b6e6132880ca3122014f0e45b887b0e0a4f0aaaad55511714b0624a927386e249ca79fc47d1e7e4b02793cbd12b895556a3088b69ec70f2cca655718b725dac45a997191660a6c45e88b131324ad479e817932e15dae2dc976aa4d722fc42d888121b5468661a91a09b1322c4251835f008a36247da933ab21328c455c91a9163a2c1cc8452c998425eca821c8af0aea410aa95c8b303d20a640a88e992a565bcc7bc8e689dff44646fc9134ad3335dcb4c59bb85b666ea948c8af104e5df434992910aea3bfa7b0c4a322f15dae45c976b0b5a22b445f8701116a22f4c378f612df221948df8799259222cc935829b1dda55c47958f3b91660a6c4589899256a128c026815102f23ed479d8e829ec322e445f986f2ed616b445688b5117a3d844598f632f09460eac191829ec722fc3808f630dd656f27b0c8bf10d6192c7b0543d915e1a4ca1e576b984222e445f986f17ca42ac5a48a31236e5dac55c8f191e46466445a95551e4e5844bb88ed517a2473c8e68fc1323633bc65988bd32fe3eb46308cc911622b3c25191a92f0a1bbc37699a9265e57c4bed99152f3e5e74b4c9736b35316cccd45785916262640bc829b256a1c449e28ff90f0e5cb4175941b27aa3a0a76ac8af0b6e16cc76a576b9e4e22dc91188bcb2375dc445e95551f4622d2bb8c5ad11593c9e45c88bf30de2f94cbf955518c230845a488b5199222f451891b71e4e2c74bb8991b19de5dacbb888bf0f3222d445c986f32fe3c9caaa8711117a219cbc2926b22ce1944327945f1ff222c4c4c81511e76667cb96576b960e3fac8dc935f30a257c48e2987b1f825dac4578ab91e322c3c592950d32824a34b1c913b2fe158e6acf8c292c6a58e4bd99601186a30fca078c4b189a4fe43b294d52c0a2b3c8d4599f85d64ceac8dd555116a5dc445e8fa3916205449d157718b5a22b2a00d4012e7165fe65888bb2aaa22e445f871118c230845a488b5199222f451891b711622b3c0a899a31e464664cbf8be52156128cbb898992ed601349d18181115e2ae461a8cef2fe2209c8d4879917a24b6ca3a91cf0dde1bac8e68fa31f824cbcaf895252cce646c614959f322a5e7cbce969930555dc62d688acb2ff22e4c3788be9f473e8c45f5555aaaa22fc45c88b3116a65fc79397712c213c9e45e88b9117e221c388961b0f324c2432c865b28f61eec9e28fb70f0e4bfc4565555917261bc45f597f917e22e445988870e2222ecb0d88bd21a616b445650d39162196432d953f22ce221c38888b50f3251ec9e28ff90f0e5cb417592ff104e22bcc4a80bd2b5d4bfe458972d05d63b8402682a125b65ba4a0d92ff1b0f361c772553faa7e4f22cd3d9a7116165f645881e121794bfe45882a128be629496d98fd1b153ace75988b0a1af1bbc7565895916205bcb74941b31294b8e0bf92e2a87b188ca1e4e7f9cfe39d486b4fdb911e3f6a94cd79d2532427a880d1a9300d413ea3685b920195dc645f94bf2ee16446c889295209d504ea099100a50b56349468c292509586e45f961b21c15e4e45f8711110e5e4c97f4e4f917e1e648705947b28e393ab1cd41f2c723ac4a098cb132f93c2655c88af1462337466f845b0fee1fd48388e451e1153de45882a929ee434acbeccbb32fa65fcab9901723ce3324aaa51d78fba4392c50ce8f2b793e8e44398851f46586e4b790d8b34f)) (q (ReplayFast.packedGroup 6 0x5dec2d6946d0b6e4ef49e28fb72e5a3efc2109496ab3f2f44a92968b0b7216b45a48a472a1a5a14acf99bead8742ac5f28a31236e22c456799a31e46652c8cc869312423dccb6188bd2ed655c449085330a6e62dc45882a111760f2c17084f30dbe5dec2d6946d0b6e4ef49e28fb72e5a362c20598fd030253d2b61cbd1238e4734be285330a6e62dc55c8c3518c214ec67795252d165b0c56785b90b5a2d245239101279d5b0e5f28bd12a4a22f445d8fad19663324acf96c323923084946926cb37f5804cdf5759946246dc4588acf33463c8c8cc95712cfe22f4c2988bb186a22e4bb583cb05c213cc659998f18c214ec67785370a662484aaa980528c25d649f997c532963dcc610870f1d6a584c55c8dab24864714c098bd126923f04a1788b12ed65554b3f9571117a614c45d88b90a6614dc27983cb300a51844908f732c26604c5e8804d0946308451891b7159e668c791994b23325f14cc78ab91b56490c8e293491f822c6c59288b321525d649f9870f1d6a0a8461a82e119661a4c630853b19de5e7c7dc835f24e6664445888bb079613ccc169803321e443c085840d25964422cc8d1d128326644a0f926f27da5632a17d42f23a25064cc8941f24de46bcac6542f91761a4c9fc9797205e15d4a1752cbaa7650bac09d77b0b6e604a8d7c5b916924f3a9f6d3cf29be2d247908ed18b86291a6d5cacf146246a4c0385ad148d584e45d82e12c2610342048daab0a755c445e976b30a64ee4cc7967f0a6e14cc4908a31159e62dc55c91a91da20de4cd393ed300e16b45234ed1aaaa22f4bb595712cfe2484299853730a662dca1e85b3208a2b3c5188ab9235222c402684a305424ee4cc78601104e3b4455c8a31300e16b45234ed1a7da62640a899a7030209ac96d910f22563b4437781e12e4a5cda9f6c8bd2ed65554b3f853b331e614ccb888b1054201342d99571124214cc29b98b7287a41149f68b49279e614c8558be5117a5dacaaa967f0a76663ccb888b10542013445c85b32ae224842998537316e50f482293ed169228c48db8acf334663348e691af287a16cc8228601104e1a4c29d93f50b1621ec37e8e851c4a191c30e8f5925961984768881b0cca19dc338866324aa39dc7a38e68a35f30847e08f23320a57c48d788bd2ed655c449085330a6e62dca1e88b1009a0a8498886df2ef651b4c7e8d87277a4f128d7cbd1186a1804413869318c233bc66491af30a642ac5f288bd2ed65554b3f853b331e65c445882a1009a22e42d99571124214cc29b98b7287a41149f68b49146246dc56799a3319a473479199052be259d4b458b1b186a180441386932f3e3ee4c25976b0b662ae4855853b19de33248538e8523a25decacf91c91d9d612e610984b262265f4c1a584bb0a60d7c6bb88bd116230d402684a32ed655c4b3f89210a6614dcc5b88b918c214ec677955519922f44acf984b250a32c4c16993f24e62324c01810b217a44240c0953b2ef946beacf92851162497cbcb98fd030238e29f6c26d0c8a55dcc1b93ed28bd614eb3f976b331e14ec37388b92eb24fcc3878eb50b6e6132cdfd1c9337d3a16a2f86fd278a16dc74286ad30a64fba767cc611462429c2d6926f148e507cb428eb11d9e46bac5bd3b9116249f4c4a82a102de128c0268379017a44acc7e98b71e9e3cac16d82e9311a0734892972d077e42e26d5c8bb05c2584c21b8487116249f41508dab075e5b7acc7c8af116216e4b3f976b124251a4ad7526da832429c936567f8b7222d2c25d84b2cfe5b0ac25cbd12b3e5b0cc259284aaab5dacaaa9571117a5dac9dc98892ee222c4cc788af2ed662241509571117248cc02688bd27725be44139683160e22c451891b7159e668c5878b1b164a5daccc788af311214ec67782a1117a55c445c9233186a01349dc90ab17ca318455c91a923724a1cb7c8cc91d5e187c311861d2dd263f45a493bd283646f4af895bb239a59d4b45912921562f944588a31236e2b3ccd18b07237222bc30f8b49237a473494395f1161e2c6c5928ab9235256ecb3a968b311222f4311861d277a30d4b7c8cc9214e5a248e891c92b365f4c2d98fb732be5c42894cc211b0e4f1436f945f17a2567c74692852252497ab41d68306f24f9c99d96e931fa506c6c38da7278a54ec37585b92b7a3d4c2fc97b8ad072c1c4588a31236e2b3ccd18b0f16362c94cc788af2ed6622415085370a6614ec49088bd2ae222e491984a3277242ac5f28ab923525be441391b9250e13e42dc8b49237a57c4add91cd2cea5a2cb4190ab17ca22c451891b7159e668c58391b9237a473494395f1161e2c6c5928ab9235222bcadd96752d1633bcc4488bd186a5be466490a72d1247448e4959b0b661b7c2db9010ad075a0c746933b2dd263f4a0d8f6d2252369c7a997372a76519c03e8da924b95a0e6108cef11620a8445e8c35009a128c63088af104e5dacab884f919925a0c37786df28be2f44acf85f9250a62049fc982d327e5c94bbc8f2b221e435c756842122d95a0e2db984caaab65c42dc88b4aee3669ca2dc3792061361e4588fb70f0e361c6c5559b98c25be4853926f283e3ac48d78c3f185616b45238b1b17ca2ae44578a3117a25804acd92991e39435e20c90d731d548ceb7c88af2ed65d649f986e70e1e3ad4c44853b0b6e6132cc7d98f2ae2) (q (ReplayFast.packedGroup 6 0x53a4ac45705916222d445788b72ed616b4cac97bb117165664569583009a5dac96b88b30e0e21ac3d188b930b6193c3288e852c4622ec7db946d2b7a3a44cac4f1faed628c4659989b2a82503ccc48c3f1e52570c78f98ff281a466cb82909aa4e722ec6589017223755049d29646a6875dac96795bcac47588c9e255c59ece5434ae24f67b30a66247948f671e2d3e96a568fa4b13722ec659989aac8f479c84d96469bbb331c6ee589bb30a66247948f1f1ecf503484d98bf1f5a331c94755c9a74a6614ae45995917632c480b9994a61754ec19d5023aa4a4a6cca7968b2046506461091df214e4c2aca5d41f2f665504911d28f19c653c2811d5c32ae258d481154c7a5366682a13d1d5284d53c68f198bf29e16686ca795c32ae258d4cd058fb9842570ac1cd94f2bd258d4a0f95412136562461f941923be46c478f95cb19c65d2494756a385d2409ac4bc8b311620a6410188bd0946625cbad933b2d4543a643b90e8aed75dac2d688acb2cb3acccb24e0fa362338cae58f16a9e3572c8d88f169bbb4754c5f91b11e3e572c67193932401509e67195caaaab0604b8f88aeaae330d4ac458b7a36e3acc791919f2be256349379635189631349fc95c30eca5354b2898fea04750648115995a3be6652811d1df20456686a0c941f33415b0ea0f97b32825641e9fc97971e56641aa09d60723c63ca478b940d2136504cc5f5911a4de3ca4a0f99111e2d6686aa093a52b93572484d99a0a61749bc811cf29283e3c7cc88d5411f4b426ca0650bf9f6e1e0c85f50b18dbe42c270ec8bf1c3a3e92b74c8b102f25ba2cd1d1b7334622c2abcc8b1319255e28dacce9236962fe67498bea10f33a484355c999ce572284dcce7317d475665e8cd0a40732ec90157d197b65f42ae5ccef2b953ca66778f28a3cf33bc8f351b199de46c2b45d68b23a95626ac491d49f833f048ea51d1ad1647428e9d58923a5467e8cf909aab9f573c84d558fab1e30aaaf4d5e9185554aea9588b0a9ef53dc45656ebadd622fa9f4d3e932214a8e95188baae4b5c94458562dac5a22fac19d83320453f6e7ed88bca4a716e492958eb87b663aa73fc7cf1cfd50d64149434a7d33acc9f456259d662b3c8d393e911625894975930aaed75dacb6199710b7222d2b61d76b2d8662dcab888b102fe07dc95857599176560c243950b1d0555c6bb588bd2ae25b0cbac95551172652445d83cb05c262dc38885b3284e192c4438ddd116265d49dc81f7268e506c2dc94f122e2487c109827d1c1d5d66aaa96f90f325dacab896c3316e22f49dc88b1009a128c15088b930de5d6445788270b7253c4c1c90d31d1a3abc96d945f0bf262041bc98fb2e4a531ac5bc5b9116949f693e88b0ad875dacb6199712aaa62dc3d787b12b7962deb6188b105420134c5b976b2aaa22e42d98711284e55c491188af2d9222f49dc84d1099e12e4ca585ad1b3e3fe4375945f28d23ad47b3912b3135652eb6188b1054222f4ca584a3009a5dacc5b88b90b6655544438711097213142669343223622ec91188af2ae24ee4795994d24e61bbc375945f06a63ad47478f671dc2506c75498a52ec149ce51891b724462ae478c8f23159e46a4bcf95cf213622f4ca588b109464d0c45d92731f7262dcaaa864b2ed622e4b61939110c630d4ba085b30e22509c610888721523eb425c84c5099a446c6599199115e318429b853317ca33bcab88cc91ff25e149e28b1b24861e1c3c28b25238a61ec5238fc11e42537cb3a9919217664fcbeb957b24ea208497f50bba4de507c85d8c3f18524bdc2dc93aca68762dcbb596c32aaa22e4ca49970a4475554bb588bd2ae25b0c91184cf099a4ee49a188b2a95f28c48fc91ff2dda497cbcf94aea68740c49a15223917a55c4aaa88b9316e65249115343ab064d0c74158b7adf25dacb6185370a6655c445e994b27725554ba084d1099e12e445888b932e262dc15088af0b72434cad98ed1298e01f4c10939f04ce0ea46d78da52cfa4302a63c71111620a8402694c71d5e1874c1d941b1b0e4f1437595bca98f3cac44387111162128c02687992e3e1bbc375982b06a651a42d695bd1dc24e5ca638ea9292d3b4645898fd04ca4cec03b8dc4ad8716e445a4ef98df657aa707c3af1c1d652eaaa986f117159fea59833aaaab5dacaaa81f7117a5dacab8967f277213e4b3783790b7253c2bacd66d29f222c4cba98b6b31f22c415093b926763e24b74941ab12b4ee4c4a50e98ef6208c87455558b7222d2c29c8bb05c213cc243950b2b063cb2b3fd5712cfe22f4c2988bb11725dac1e584f32aaa663c34985370a66248445882a12eb262dc9dc9971009a16ccca584c306f24f9c88d933b2dd260dc796941b1eda3aa474593af1b0e54ec9e286eb28be3ad477c85f71eb22014876594b959e28c445e976b2ae259fc49085330a6e5d64c5b8ab9235246dc45899a31e46614c45d998f2aaa5f14ca596c32be2490c5a48ed1300d5b0e45e95552cfe663cc2995712ed622ec27983cb11725d64b61976b2cfe248445e957130a622ecbe28b1b09e60f2c7b98a31236e22c456799a31e46652c29985372eb262dc55c91a92aaa65c485490ab17ca466461a88b91f5a32cc630853b19de3324bcf8fb92b9e490c59291c530f6567c45e88b109465dacab889210a6614dcc5b82a10dbe) (ReplayFast.packedGroup 6 0x5e7492f99772832591ca0f8c3524dd38a62d688acb27f4ee4cd3582d809a5dac45d8791104e53fc5f28bd1169228c48db8acf33464cbcaf89525215647048e68cb1116622d414c816f301e30d4b4594192c8e507c937982d327e5f5c92f93e51c52042cc8356c9ac525dac45d8791196222d445c8c6111662f4445882992e0a2d2451891b7115e2aec94a8f19265e4704af893492d925d8c6638f2717ca4fcca308acf301e30848d499152b1a30d4c9b94192c8e507c9378c4d2fae1d0c7734f27916a22c445c976b117622bcb649763198e2d2451891b715763c648e08bd1265e57c49a492952c52405c6588c612156549461a99112536645456791a8aec705bcc4c88b2ad9316b44565629aed622ec3c888b511725eec7ce88b311620a64b8288830e22133c25c97310c9e1944a2f8e85278a3edc3c388ad009a58a441396c9336a5264bb1954d1b3e3a44362946f291a1f4cb57814b1e4e3cac9ea8f6d26e958a645a88b311620a64457816f28da3d5a7cec8b3116a22c445c976b2f7651b47ce96291f9a05e4b82817d1e5a58b481885ad115966665e8976b1462209c56794ff17ca4a6cae19635187e507c758941333325b0ab14cf9d2c5242ac45a88b311725dacbdd820317a222c414c9705169228c48db88bb1962405c3c888270c022b3ccd1932f238257c49a4946d1f9a5314925817902fa55948348ab91e5a2f948d498911e6a31842d68a472532408a79ac5ad1159408e61a9022b123624445d58298dde3db4a4c954d30513e76b1488b92ed65eec45988b511620a64b8287a30e225b247ce84f31e6a0134a368fcd298a05e40be93c3116622e4bb597bb2e0a3e7445a88b128da3f340be81791e5a3cd4b1496c90e22220c3d186ef0dda1baca6197310b5a1dacade8f591d5240c445a88b31f9a05f40bc8f2d040645c4caa804d09e60a64a7d942324ce48841739963272e43946eb8f7924e241441df83491b5a5164887954532514f0ea4c93c51ff25534b8f946f0f0e4f5471a8da12966508c7b694cd217d3e3614c8179029636d47c64f358b5a22b27ced62911725dacbdd88b3116a22c445d88272e62193c328945f2a9a3e72b14c8b111725dacbdd88b3115e22d414c9628b333503cb008c4b189a4fe4ccc919aa6875064a0f911aac8f22ec6589017274a5504901cf292136503478b5223917632c480b9222aae7579c45d8cb1202e55cc9015989a7c6661466399891f5a591a96bd5e9187d42a658e88b31462570cb1a8c3f283e3ac4a0996c3281e58046258c4d27f25bb48545911b29e5a2ccd094191842477c8539910a307080cbe293b906f2460aae4d635283e5a2c61f94192e925722c9bcfc12dce56346258c4d27f264dcc8a50a9b26e466a707c8bb1962405c9d299852c8d366ea079413a826366c45d5203a136480c7075253a336503cb00958f187d3fbeb0095e8a86b503c75893e3ac0e478c8f38f172366426c9f198beae0b2d24bb58a31236e22dc60f858b11622b3ccd18f2323321dd4b829435117230d485386fd0b5a16cc2db8a471fde494c85492d7259e4d0ca2f8f3527862f4445d8cb3239e4abc58d99052be24d24b7390ab18c25064a30962329322f943c287811066549476296671d0249bc802941f234e6594ae258ffb1fe6572957c8b92ed622dcb8285b324a64d0c74885b71fde4b3ca2f85ad28da1bf445888b5255e0134b1194991f6e51bc9ea933b29ed494e2db976b0b663fbc2d6946d11725eec45b90a7186a22c445a92af05425c145188acf3346307c5a491b711662c7499791c1040657c402692530a6e14cca308c6117ca61ecb73970911620134bb597bb1166080c45b86fd05424b1cbe18883098a398c7128e910dd64e5ca6496231ff252649ea946f26765abc76e90bf02963db2b84d709198e128c28c81512c6e4ccc79d948f221d5c2645b90a7183e42acbb585b30b6e3fbcac88bd12a4a599c937941f1d6216b452386fd0eea5c242e78dd3116e1bf4a1a86930eea162cbb5882727864094bef8eb50eb220cc41b8e61302d374e45d8cb321565dac51895252cce49bca0f8f672a82503c8f18c3f1e52570c78b929b281a5ab484d93f71ba63c22b84c8b7214e1a4c2c58c1f14622974b8485d72d5a2f442ba958d2536598493795c3283e30fc758940f20b2366aac8c6df2b224bca6cdccb31ecd669e45988b11e7a669a929c8b71172429c61a8c1f169228c456799a3236e4cbcaf8976b0b6616dc45a97bb1166080c9298d9b17a222c4b8292af0b5a291c55c91a92532563493791c126925b9ca3694c521563fbcbde97c1332a2f942e7929b2efa570c6598c3f23b659dc715989ab32b22dc45892af117251b42d685b711665f048538c35183e42acbb585b3116a5eec10192531b362f445a48a31159e668c8db932f2be23fbca6297bd17ca5494b33926f23824d24b738ab9009a2c7452386fd05425c143ba8a5d2d5a4a6cae18c3f2cee3ac4630940f332a626c663887b2522128ccc95299963a22cc51899a3322a4a64b565995aed6665445b90a7183e28c4b568f1eaf835dacbdd97c31d221bacbe08ff927a93c9e45882a1017a506c99d99a7029652348a74f1fa0b23c7ab30c8b72ed622ecb6d9660a55f16b44565705916222d4b8288bf0b5a22b495788aea0b322dc8538c1f20b23c9ca0951d3a3a6)))) (q (q (ReplayFast.packedGroup 6 0xebc55c91a9283a6452a0bcb49146246dc56799a3265e57c45e896d91d2a5c9c65991c1269222d4b8288b92ed65eecc95993f198e54e4b148c61215650c494d9762ae4f2d2451891b7159e668c8e08bd1265e57c49a488b52e0a22e4bb597bb325664fc663953911625b24b1484f31f3a31842998537215622cc1018b1d0f225d5c5f295252e4e505cb938b49146246dc56799a3265e57c45e8976b1f3a5b243c8975717ca54948e09349116a5c1445c97bb325664fc66395392c5213cc1708c610a6614dc85588b3040622c458e90a70dfa16b45238c3523a24564243848107da0fcc55c8f732352144494c95a32536653c937941f1d62504ca078c3f2bd2564c8cd8ae115c65e7486492a12292077479595092bae51643dc8ee128b65d541df98df1eda41428accb49146246dc56799a3265e57c45e8976b2d921e44bab8be52a4a22e485390ab23824d2445a88b12f7658a4c9585ad186a47445238693104e5c14c9f8cc72a72318458e88b322b2013414c976b02de16cc82799432fc5456655c91a925324a6cca7926f283e3ac4a09940f187e57a4ac985b31d0a456430e86ef26a254ec2e798e114ba464aa0bcc212cce5ae4243848107da2ae47b991a9186a1444b4594172b466454ccc85ad148d5ae645888b3116a0a6445c976b2f76080c7ce85370a665b24c95804d0f225ae4b1497512d92209cbb58791116264ac02697052c5222d445988b92f76080c14c816f2a9e603caa186ef06165c7ca4c941b328654baaa1d5431d0e5dacc7081950b6660447a75751a87a5d44377830b2e3e526430e946f277a3e349e28f6d2836636aba8d43d2d92209c349970511725dac4588f7d2a764d442d9861d2fc6517c9de946f26ea4f12c6dcfb70f0e4f52b5cc8b31e565ae40a298db03aa423c887946f2ac94146a37973cae4f2d2451891b7159e668c99795f117a25dacb6487912eae2f94a9291c1269222d4b8288b92f7664acc9f8cc72a7258a427982e118c242ac459820311620a646bf93f9011650c461094072e4e599ca35905132ee30d4754926f286e507c7228eb12826503c61f95c3253664548d49751157150c6459992b011635fc6bb88b52e0a22e4bb597bb2d921a4cb1482e11f3a14cc29b820311620a642c587752862516c122807d203643fcc92943922d650241d78f6d020a175cc6d945926155ae64598f2b028a5ae487c5759916a22cc1019759201a02340ce94d32709533627982e1116a080c243954f299a38cc7958197033261d419d830b283558cea5692290eb658cc8605539916264ac02696c911725dacbdd97052c5213cc17088b51f3a31842998537215622cc1018bd105322c745a48a31236e133c26684c530de16b45f28a47159e64fccd18cc7265e4704af891cd2a4a54e43d19731104e193c32897e328be66d4a37954d1c3e1b149e08edd0f725bf2a9cd539099a121c7198197209d54e655c91a92a725c1445a88b111725dac2d6871111061e8cc95804d10d6616c327865128da16dcade962328be619c3628fb70e525bd49385539a80e30d4a9c9299253554e66108cb317ca2f44bb58a31329e570cab896352832507caa08c3f2a721204ae58cdd19be52b4ae9963b0fee389cbcf90cf2336503cb009114ab97507caa091e31462652c84d959323623c5cae58ce3251e503c62596ed2292466aa9cccb3283e55046108be509e60b845e8976b146254e4a6695e11d265e7c7dc919b2c025ecc8fc994b251e337ca7887f72e664802af0cc2114623a1cae98455089e652cad194172bc1445694791f9222a53c27e5ca31236e3acc99795f12db247049a48c21163a22ccbb5929b2b8655c4bb199a12c6a5064713941f1f963d9cbcf95e12f655d8e6108c352ec564ae2d688acaec7599cb4594192b866684b1a8c3f2ec652b2b64d62911725dacbdd88b3116222bcb64992b169228c48db8abb1e324cbcaf88bd1116222bc94a8acf23526454b6c88b511660a64c07970511725dacbdd96292d9265648c18cc72a9e560c79691c12692121c0b782e118c242ac61a951517ca4a6cca7968b267a308437e962aa67b4a6cae19635187e507c7589413281e4cf492f55158f2222cc10188390d8e53fc3da98df2a2a655ca3b592b916a05bc14c8f57312664aaaabd4070982555abb1d41f27f2366acacc8b92ed65eecb1488af2e0a0b847ce84cd32b2555aa03c8b301165c9ca035959916a22c445c976b2f7658a445988af2d925c147ce82e1090e16b461a8b49146246dc55d8f19265e57c45e8986f17ca549485599591842599c52384cd0e2201348e0934902de4a5463085330a6e0a6458e90172e625d8c3278651159e603c663945f23524f147fc99152536570cab89635283e3ac48ef8c3f2b02220c3d18c4d2fae497c3a287f12c3e5f1c8a95581a81e581c84d91b11e2e572c67191d523fe47e4ac9919b14ba296cac0811302224f9422a9586ad9316b44565629916a22e4bb597bb1f3a31842998537215622cc5e888b1163a5c145a48a31236e22ec65890170f2258a4b648827159e53fccd18be5265e47048e695f12a4a38a4c9f8cc7305a30842d696db10f654d452390712d5a4a6c61a9910b05b5dac45d8791104e53fc5f28bd1169228c48db8acf33464cbcaf895252156599c8e091cd202e32c4cd0929b305a2ae48d499152f3e) (ReplayFast.packedGroup 6 0x4a6cac995c32c6a5724ca584cd288e331a6ead76b0e1e1bac45a93c51f6e5cbc3c385330a6e25c49bb86c51db251bc45d84f305c222c4150948d20d63d3c754842522aa51b47a98da11dca53cc6ea8d93217e3de4afd8e87061e3fc46f58729225e4e7c18c8d9932513e26b8292eb11723e74bb5888f2f766524ac296811d221c3c37594f9115e2ae44b893770d8a22d441c8c6121562f9441b8833117613cc1708cb3146246dc56799a31e4622c42d98b49278a3edc3c38a471f1206040bc817d2a9a4cecc13941b1d8252cc414912b27aa2f44cd594f3186a2c6cc6198cd1ef23664af891cd1fe264b489995250eca1d8c1cf83b529aa52b480297452d0a4a6cb009839198e65d4b8995069f135dac38786eb278a3edc3c386c51db251bc45a88b105425eec8358f8928da4ac49cb8da124b7082c92d54f9916a3b64a3788bb05c222c4150816f29f241e48358f4f278a5744bb588b5054262d475488bb05c213cc243950b30a63b647db87872e5e367c770921322aa0b9ca55941b03224032b40d76b1f3a5a0496795bcad035dac45c97bb116a5c149759585329222c47ce88af2d022484a3695aead0322c4457976b2f7653e4a3788b502de0a8476c8f4f117625c444796812845574645d84872ed63b643ba86fd0b5a1db4a36904f1f6e0644b978da12ba2447aac2d76b2b0a1e943759425293222bacd5c8b50b5a1ca4cd55425916a4bac458976b11725eecac28e91329222ec0b78f9d111e1e94a1286c5229e3aa4b06827f20195616bb58f9d2b0a22bc96795bc9f1322d410680bd1f115616b8299492ed622e4bdd942525d63e742d99585117622c445a82e109e6121ca8595831dc2487410680bd2b5d5616bb5888f0b6e5612a12d2eb2ed622e4bdd8f9d0b665c14a7c88af259e517ca1287a5293150967ce88b90b665dacb8292eb2f7653e445785b72849652697588b511620a84567976b11723e742d9888f16921e44ca4966d115e2ae4a1e8693259e4c44a1290e928be4ef45e886c51e1a4ddc9168c212fc2466445a976b107222bca1e9425104e4b3c3c88f5525fd4666c1f9071198e3184bb58839215628c48db99a31e4646648e78be5239a20dc8d488270f22405c150954d278a52343c387811d52291c8a88eb30fda1ee4af8900319625494ba294c6afc33e742d9976b2cda22bca1e9425104e5f8297fd45f278a3edc97f5423ab06508c243816f05425dac958904f0416064490e97f5328d62567589412a43b508c7b68f2d243959b645888b92ed64bac45a97bb04fe413aa7cc8b1009a22d4ac1816f29f20a84bb5966d27725ba4c4a98fd24fa61fcc1b8fdd2e9a506c796912b1d0e104c0e681d10a6e66ea8cfcc3f2a82503c91159479dc2651a975c5ad11593ace8db8eb31e46573c975919ea4074e94cc292029f3b22d4bb588b311620a6445c8f9d2f761b7cb148f57105616cc98888bb0b5a3afca3695b92a9a3edca378ed920d6368471a96091f195c8636f976b2a9a4ac27c6cf8d24b73db485f53118b661a4cbb5974f2622180492d8eb52e42583c0e998629eaf22cc45788b5116205bc14c946d1ead58a62d688ac9f3b22e445888b32e0a2d2445a976b146246dc5e897bb040642ac7ce8c612c525b24c959539159e64fccd18cc7265e4704af893492e4e0ddc2619805186a2f94a9294c92d7232ccc298ab9235264dc5678a312e4e5c1445a992b11725dacbdd96b930a62ae48d48cb3116222cc1018f9d2c524f9c1bb84c329922d248db99a3265e57c45e8980517ca549461a91c1269264fc66395392d923184299853721560a642d68a4728da4a6494d9911245266f4b195937984264dcb3394191c4e4a642d68a46ad7322d445888b911665dacbdd82031f3a58a4b8284f332565c9c1bb84c3299260145f283792676132c5188acf33460134b64869305c214cc29b8bd105322d24b5c848707ea2ae490d91a91e5a506c7b693af1ea654ec19793510c3a3a14854929b322a452410a9134a1532d2451891b7159e668c99795f117a222e4bb597bb2e0a3e74b93980517ca549485588b52d921a4c1bb88b106f24cecc95804d1166080c265962909865324b5c83f524363db479693af2a76121c9a8861d1d0a3084b338c3523824d2455c91a9326e64fc663953918c242a42d68a469d0b16cc74254c991660a64045938b283616b4a645727aed65c9c3d387a52b795c9ebb596c92eae5c9c2d68a46ae4f5dac5a4970511622f4445c97bb116a42ac7ce8c612c525b24a9c8a31159e668cc95993f198e46dc8e0932f2be24d24b938cb32862553c55c91a917ca549482f90d11c5a38bc8388c212cce4a647e54e2798424a6c86895c31c5a389cb1a8c3f219e507c6cd50d1a9aa4344bb1505f969228c48db8acf33464cbcaf88bd117ca5494b8288b111725dacbdd8f9d2c525b24c9597272862553c55c91a9196647049a488b5327e331ca9c8c610a6614dc8558b1d1166429c2d68a47253230d494d91d1329e6444a0c926f19ba417cae9941f2c765e7c9299412aa9f013427982e1116622d414c816f090e553ca66923507ae1304a0d900d2eb2064c3779106a8635c9c5188acf334664acb6488b92ed65eecb82962909e60b8445a8f9d0a6614dc459820311622d24a18976b27e65d5c38787a72b7950c65f29431282e501cca295570a22)) (q (ReplayFast.packedGroup 6 0x6264b9695651f6e475a939d76b208e584445f976f17ca5c144598feb146246dc58391b9318a2c74b7c8acf33464944b4988b930322d24a86967521564104610966730da2f4494d95c32c6a4d7c8e2987b2ae222c461a99b5157246a4bce96052c023bec75891f9187e05146bc87910e225174825971922ce209c6ee82a924e64f8ca6787bf1e16519cbcb85751c7243c47578641211d53bea7786ef293231849e29785106620dca0f91d90f0e1e046639005148e400c9f191fd234153bec368ddd11625dac8239611117e5dbcb8296f91172606445a971922ce53bcbb584a32d323cac9798f3aa9df331c61a976b208e584445f976f17ca5c144598feb146246dc58391b9318a2c74b7c8acf33464944b4988b930322d24a86967521564104610966726be4714c3d8fc1336a2ae48d488b117a24a6cc7d95c3187e3184a0f91d927c653bcc8452f388463ab2c36d76b2e0a5be482388b92c2222fc3c8986d0dbe16cc97956118b725844a2d8b491bba4ab445a993f198e42acb8288b31fd628c48db8b072372631458e96f92ed6411c56799a324a25a4ca8699b5157246a4bce96052fa222c461a814526be4714a388c61104e22e46ee82a90f225d5c5f295c7329e55c4c7d941f23b2504cc8486df2b425534a46590991663fac5838b1d1462668c928950d17ca571c6309601321257a49645611a8b65c14b7c976b208e377495688b5327e331c5a490ab11721e4461a96110dbe5d3c2d99262ac235c144598feb160e2c7451896f92ed6411c56799a324a254348db91b9318a5a4c3c8975717ca59d49af91c528e23184cda8ab9235222e44588bd12536653cab898fb283e4764a0999091842570cbd98c3f2c2153bea77940eb2132f944598feb160e2c7451899a324a254345e8929b18c2429c2d6940f148e30fcc848feea8b722ccb828ddd255a22d4a2d96f9208e209c45882a92ed61e44c14970511663fac5838b1d14625be4bb59047159e668c9288b492a1a46dc8dc98c52d265dbc5f2967526be4714a388ddd255a22d4c9f8cc718c222c402690ab09f207bccda8ab92352209c45c82a9202e48f4bce901d2c0a30d42888517098a571cb909601307232c4a678ec904fa4b54b72946f218e3f9c1a8523dae0a22cc7f58b07163a28c4b7c976b208e2b3ccd19251169254348db91b9318a5a4cbb78be52cea22e4441871126be4714a3892ad1bba22d4630993f1162013485584f903de66d455c91a9104e0aa491e85110a2e13242628c352e422f4494d994f2ae263eca0f91d9238e51bc419883720ba0d44b5293751ff23cdc72188092ae6390c27c88b303de35dc6bf807d048a61ac1d498ef0436519c9cf8ea91ef61d5c9fd9154aae75354b0296012bd230fcba49573295e5dac823976f17ca3184cda8ab92e0a5be456788b91462429c9fa85ad0eb247fc52390052bf152be61094af0b5a291a82ed2d5301548f645a91c72ed65c14b7c88b11bba22e445981ef1106411cbb7923d1e561c44956993f28b60134cda8827055251bc1a896a51d5a4dd47fc90e510123de482e938b22aa60f4c9a8e931d0e0b9ca0d933b1f2e410c7a751c7aed65c14b7c9047104e16ccbf156e5aed65c14b7c9047104e16ccbf15611a81e564ca77d25f2f3e5812cdad7052df25dac82388b91bba22c4cda85b929dd66d6b8c981922ce51b4ad754ef9bba22cc45881ef28da56ba823c5b9208e22fc45981ef115e3774458946d2b5d411e2dc8ddd116222bc459976b11721c44823946d2b5d606641387912fca6064a7786eb336937762d688acb1f749bcb1a90a731f53beeaf49635187e3bea956d76b2e0a5be445b92ad208222e2956c5b9255a22c4459970503de3774b7c88b72ed61e442d9946d2b5e22bcac888b89bbb16b445652ad916e5c14b7c976b255a410445c52ad8b724ab2c4ad41f31294ab6b8288b1116a5be4bb592ad115e377445b96112dca331c60f90ab17a222cc7f58b49160e2c745188ab91e324944a868be52536570c8db91b9318a57c4ac6935f238e4d24b6c91d3159e405c63088b9186a16b48538c3f2386291cb3b940f32123ac4b03960128e6426c8fc91b123fe509c78b56e591660a640f785192d325b9479d5611ae0a5be445988b1116a07bcbb5879110725844a3692689bbb16b445652ad916622c445a829903de09fc0b7946d1ee955ce80b94732ae6579c9568ddca5af4b5ca0757058b725c12ae4d94f17a25804ac795c89f3b49bc9a15705aed622d4b828f9d25d622e444797bb11620a84ca488bb09e65614a378ed92d023a4438786eb0d8a53e41bc8f55267652348358f4f1d524f1492d8fb709965cbc212915528da3edc45d88b11b423b9485f8d931eda56546da9978a4b74bac45a88b105425dacac28ed928de5a04748970511725eeca7c8379267641ac7ce8f550dd61c3c9e28fb728da4ac46d0925b1dc953e6b8292eb11723e74bb5888f2f766524ac296811d221c3c37594f9157222bc4b893770d8a22d441c8c6121562f9476c8837106622ec27982e1196628c48db8acf33463c8c45882a10b662d247c485370a664f147db8787148e37540c0954d04d64cecc1388291b423b94a7993d51b322f4461a92291ef22c6cc6198cd1fe257c48e687292f5a5494610992d22663a0474d92f92cce0ebc1d390052d162324ba296852832) (q (ReplayFast.packedGroup 6 0x4bbe97798c718c25c14b7c976b209e22c4026904721561bbc41397e5169228c48db8b0723722b3ccd192872be246f41508f0d18424d7c45c888f0f22405cbab947f29325c7caa68be530f651bca4686230c3a3aa49de93c51f6e1e1cb978a471dc25fb4212983d22a25f5c84f91a727d26504cbb8f87157251b42d994f730ce3ff478e8c350f722f44ae3960132ba62dc77d8cb11d62652a7c3cf871161413e45798c704fe413c4584f0dae0a22e482386ef2ed65be43c88f0d1bba631c457827f209e22c2977d2ef117222dc82386ef2ed65c14b7c8f0d0f2237749ee52ef8b7222d26eec5b324c53e1ec63827f209d4f76c6388af04fe413c45858c78b5a22b2823d35f2ed65c14b7c9047318e22fc45c93212e3222d432d865911624f744138f870b5a22b2a1ad94125363f04ae18c3f1f5259dca1a58c78b72631c8238ddd116251fe45c8b49146246dcb828b0723725be4bb588b527ba2b3ccd192872be246f441382a103ee13e4a3f979d0f225d5c5f2987b215601349778c6117a254948478dc12906086c13f8077157246a445a81f709f24ee4768998ea35346a466395b12536653cab896212f665c140fb976b2df21e4415093dd104e5d5c026908f1b82588451891b7160e46e456799a3250e57c48de987b17ca4bbc5e8979d290609fc55c91a92b624a6ca9290ab329e55c46638c6126be223c74b85ad214e291c61a926f312a503c61f95e92c02424cb288b1b309241c435f94370cd23c6abd9cc212b8658d4c4a97b32c0254f461a8c3f281e5bb48ca85ad148d5886bb5970527ba5be4413935f2c4216cc7c34dc19b82370c6dd81812f2a443a847cdc91b7e443c84781812f293e1ebf1945f1f0d4bbe3c886df25de5534b5758c78b72631c82388b11172307c5a48a31236e5c1458391b92df25dac45a93dd159e668c94395f1237a22dc8c3987b214e30d4b73935f104e48bc8558be50dfa1dd4bce8e9718c216b452393c1157246a4ad8994124de492402697052df24f74bb588270542128cc7e972503025534c4085f90b66517a924ccc7312a503c61f95c32b8e4a6cb288bd114ba296c2bb85cd0ba249229e0c27f209d48be3c888850e0e2194966947b103a3e1eaa6946f2d5d631e2d688aca08f4d7cbb597052df21e4482398c7104e622445882a11f0e16e49174f87917e2214bb796211bf64c24727804d28f6196ca4c8ff92a9a498ca37972f1f0e3b747708ea927821edc8aa5631ac620d42917ca31236e5c1458391b92df25dacc638acf33464a1c5a495f1245e2ae48d495912f3e56c4823911d11724fd45f2967526be223c8de947106be3a4cc448c611162013485593051b423edc75f8c3517a24a6cca7957131f6507c7588d89198e504cc1f97d7281e30fcc0f95c29b43631c9fa8da0b03f308437e94d0b07f223c3c8860b0fe260fcc0f914c9b130d7c45882a12ed6128cb748ead083610942118d891ad64212982d8c72e0a5be4bb593f526be58846d08ff90dd656f29fad76b2e0a5be43c89756ab2328c48db9705160e46e4b7c976b318e2b3ccd19287169257c48de959130f62f9445c925f208e622488e922f157246a463090ab104e405c9fa8c211b423edc61a96e7260a16b42d98a472fc66354a379675323249bca0f8eb11d7e2f4494d95c3187e503ca3994131e52331c78b93b9281a426caf391ff23f2564cbb8973727ee3c7275fcebf2ed54c16b8296f92ed64d7cb108ff90dd656f26d0d0472e0a5be4bb598c711620134c4482a1104e51b42d68da0a7eb28c48db9705160e46e4b7c976b318e2b3ccd192872be246f4c3d8be524be4d7c447922f157246a463090ab104e1e4437e93f50b5a291cc6a9675186a474498297911f6e5f4c9b793c5290a16cc5e886eb28be5f8c94d8eb50c1a17e47eb8833106e653cc40926f283e3ac47ae8f511fc6199c3ee8b1b198e424c96b9412af23411cc6398892e0a5be4bb585ad11620134150882728da36862d98da12fc63cacbc85305a6be5dacb8296f90f222194b10964d1e1a56f2ac8d76b2e0a5be4c6387912ead48be82388b1311209fc82758c78b7222bc823976b116a09fc45c88b1054205bcc639047115e22d413f904f1161631ebd89718a23b4d7cbb597052df2447441398c7245e5f942d8945eb18f411c45b911d1172461c8558a31236e5c1458391b92df25dac56799a3250e2d24af891bd30f62f9437e90a726be223ca40988903ee22c49fa8827183e1e4461a96e718c216b4a158a4728da16ccad798c72fc65644c6a8833106e2f44ac6929b24de570ca0f8c3f1d62503ca098cc7260a4bfc3ee8fb70c3a17e47f18f5d31014c16458804d05424c14c2196e92c9636828c3d7052df2209c9af976b230e1e0c3639069293e3ad2ad8d939322544762dc90472e0a22bc45b96f926be520445a827f209e22c2c89d913223a56c27c3c8b1009a3e1c2129836a08f16b445651278096449a7c7d9691f1e554a6eec5ad11594d7ebb597052df21e4451891b7160e46e49af88b3163a63147f58ddd1172411c56799a324a25a4c8e299b51572584445f98190e225dbc45a8b49208251749358be530f65434610885f215659d4b33986d17a24a6cab895c32c6a53bcbb590472c2222fcbb797052df222e4b8c916711061c4445988b11bba0aa43c88f5f203a3de49398cc72dc6) (ReplayFast.packedGroup 6 0x3aaca9480bb115a0a848cb8f5330e622fac26d19711594fbea3485c31ea545f65719295115e2b84a4684a3104e5c1414094e12f3e45f4a3485c30b7e1e6c38286ad27de613496d94990c563d4c3ee90f7036643ba9aec1ad0362444a829c8bf22ce07a48298e5fb18e22ca7d2d2b91e0d477645e84a323954126140979d2f3e35fcc5697a71c8a526c45d8f7b2096209c3cc8e6ea32f187c757975eb0cb1c4445f58a5a2ce07a4bc988b2af331c44bcc50079172401c734575f85025d7aa46d48d314a1bf445c58a5a91a4f9cc52817f116e619445f91972cde07dc27c83d107c60f948248e57116e46940fb92952f3a0a04a45902d2cba3bc491c91dd1c0e04f415190812f416196a46871111715236a4681f7314a05fc958548db14a05fc45f948d0502619445f90cd1f4a22b472f88b926ba515c45e92e311756196c3288b2a91b5daca469335256161960f490009f4b22fc7d294692e2f4384b8d9716b14b14ec45f98a50dce4f269e488b8b14b14ec45f9295115e53845718ae12f9e62947db986522f23b841a595a9255622e429d88bf08da05fc14c94b11dba3ffc7548f9122a94aae45990cd2556390c87288ad29aa3de405980fb1fb145e6c3298a51f6e14ec45f846d08e611c40bf9295115e5384bce917930ca62947db853b117e14e429a817f252a22bca7091a515c62b84be781dd28165e7414085ad115a02cc150804d27460efc45c8fff1d522324b3d88b700fe4ec445990071cd2439cb6e8e492f6a45828bcd76b11725be49e287a32e3245e44138811101651ec4598fb10b5a22b27d8c04d31323ec474a922aacf722e402685b91e825ebc87390071165619629d88bf0e2222e2c52c473314a61942d688acb14b14ec45f98a511761e64b3d8ee115c22b8c94a88af0c864be445c95a924d60a04cd28281117222fc94a88af2f3e0ba49508e45224e631c4598f992a55669645e888328ba449c42f8d7f1e8e66927ccc7873155449e94a88af1c8a4a848d2979d2f3e51147279309116e459c825949d224d6296b3d8ee10a7622fc2368473234a5e74ad498a511723b8445f9295115e1e8c99a888328ba412c7cc8d7f1bd253549ba8e42b14b22f49a382e905d640b495098ad11664334c52953d11593e668d28281252a22bcbcf92a11c8a5c0c893d3e1308222caad4c8b90a7622fc5708ae3252a22bc32194e125f25e7cbb596f90f46220ca2e971910be216c7a393c51c8651ec40596dd2a5656a2b3dc53b117e1c4445c4d6b9ad635ccb3d5777a8d2170c7f05315a8d2170c98d500182fe400498a5513a0c2544ca4552cd8caa4b32994cb0726514d66a599358a5173cac99558838492620c4594e57ae0a05fc0fb92b09b8f22ec6e3813332f159363cc964d207d65becb788baa2a722cc28c8eeca4575be4bb5922b1172454c72b928aae3722fcc63971ab26722cc7f58b1d160e63248dc98c532654e1e91f9386a96b16e445a9061050201fcba998c7296a5ddc6e2904b26121c4445c57778b7222d4830807f0502459ca5a9753318e393c38888b8a96b16e445a9061050201fcc6388bb02661424c5182171b8637346dd916704b252d40fa88bb0a1222c491a87a32eee22f493d933b0946449aa5ad4b520c20a04c5191671162631c025817d1f320a848af88ad0b2e22e2a46c7a32ed536ee6df8dbb042d52d603f8dc52f9a49eca5a90532a01469683097ba9b87370c8d258c7910e22e2866c8871171634ea59882526b3209cbb49358a3ef2f4485598bb23994df693d937d1d054ca699491f731a54f5e14088af27ae43328f6c1e92a5d64ce7879932a727581c8f191e727263c5a77acef50ffe47b430352efa0c24a9416c927aa34b372410b52fd83d24bf28b7c1f32acd4ca658396932652634a90ac8af051a52ccbb49214a94322bc46494a1090645ba8c6d5512ac5577e27a95dea6b322bc19c8f2b025e4d648c682209b8f371c8d250478b5a22b2ad3d2d90176569a9afc0b71ed95be6b7c97bbae0a16e445a88b102fe5eec0fb853b25615eee45c97bb2ed54806ae390ab329d421e85591d0a6cf1aac9b35749ae9222e27ced6e71f393eb6a9288bd1f5a332494d90ab2ae15c36b7396672e195b8624096e0a72746cc84d9393317d4b9645d879f25c9418683088b0a36b3c1416b92b2ae1b5064937941f117a33247d6911aa68716cc7c9590bacce642aab8d94f2ae263ec9a14fa58f5e1ec4968568f82925a3a9fcd061116167061de84850a666702b2ac0fd2ca93ea661f8c1f116e31847e08fa92832507cc4a9541281e478c6258c4d27f23ca43b38fa51e2d5956018835f2ca9642eab895c332154f6e9ed970cb21758d49a15331917e14ec140919703ee4cc2b37c8bf09f207dcb37565facbe59aa998d3311fc1594eb29990b1f51576e38395daa79b2ae49a688af24de63ec6258c4d27f24a6c3b294d5279954f679c8fbe9f1f3e3ca9e51d5a3aa478c8da90871e2d4e4e9c9928ea10f46cc8438ce327264802bbfd50d2efe56c29c9d393196546ee75e91baae0b5dacb8296f90f224d7c82386ef25de22fc44288b926425c6438888b50cb64c2445885ad115a0a84c6388272932498caa6948d0d8a5a7c75487b721a64542c63d76b11724bbc9af97192e0a5be445893210b5a22b48b388af28da56baaaac16f2aa94bbe97785b91169))))) (q (q (q (ReplayFast.packedGroup 6 0x65c645982992542610445f9295115e401c45d882729c25e7c45e99712eb64ad425182e902a222b491a92192d8217048be8e8d25be627ca2f54e7b2d222fc45d88271962469458388bd1992128c17494e724a22c6cbad8151246a5b0496f905aa9cf3184b4993492dce50648ef8f291e2e503484d9541283e49bcb33958d2a4a5dfc5f28b4929ce4e62baec2292eba5d6c05b84bb2d5159e645c8791111e5cacbca86ef2cf14a868d29841117e4a54457948d200e22ec413939b19625e7cbce88b924be5c141408ab915c22b8c32194e1159e5f3c97c92a12aa6391403c97eb21ba07dc45c82812f4e0914a5b8f7b2cba412c45b8e6b1e821bf47cc8fe2a1bb2c6c86e91a5160e3af4c2890ab2e0a01e445f81f7186a22e46308281269a412ca089405219a390ca43965f1c624f84be9958b17ca1afc5e8925123ee22f466496932a4a4744a0c91df1e523c5ca06909b2a82507c93796671ea6307cc738ed7277262829f0c8b9234a3d047f18fb70f0e4f82a43d1a5050222e40fb90cd280a01e445b83b722620ddc1bc98a10ed24f1286ed0dd1ef6522c45b86fd290d43768d281f71176209c45c8e6b21ba13e4a0290cd1cda3f8c37e93e7273d437673588bb117222dc7a086fd0d623f8c86e8fe50f0a1fe47a258a18eda1bacc5098e29c871bf49f3939e9cdb39c473690dca19b46947db878727c15fae8d281f7117622ccb1b97a7296e22f47bd904b0f2239bac20d48d2e0a4a5445794e1234a2b8c57097cf2f3a610494a88af1afe5354a46900711761e6445c8711104e5c1414097eb0dce1e0c8319469293247b437d88b3219a390abf5cd7f2f3a3cacbf58f52b0834a847229841116607a4824524f998e33243ee87db1c853d4e2d688acafd7401c45d88b9291a5c141409295115e0a8405997eb0c3e3abc7a99196afd74a5445794d50f3222e438888272f3a5e7c81f97950dde5cdc7569375117a3b844418e429ea73d4cc525007af3a22e48d2948d2e0a0a0494a88af15c62b840ee90071afe5fac45680b3249e22dc03f916f05be502c026915b117e1c449ae87a330e6465cc5198cb2f060edca268f2b264637ac6fc839b07424f1c6f283eb1d064de46ce86ef1ff253ca9e3d3c729765e544139548a78f3ab41a786ef078240fc9e3535d9172456c45f871128162f94803924f116e0b7c61091a5160e2b3c75e97eb148e55e49439295115e35fca6a928332d25e7cbce925f186a3184a4691bb117a40bc25182e926ba459c0f488b31636164c866925123e2393cb499113196655248e28ea91d6e4584b868e492a4a4c7c8738bd1308e0c7c85a535da81622f4251979f200e35fc817915b117e4694a469705249e22dc03f97eb115a02cc1509295115e535474c979d11720a04a708ae1232e628c859988326ba48d41f598cb1bce1bbc7fc8d8aa6bb22f417484a326ba47747b091131eea22cc7549952a2b7401c92788b705be4694a469705050201fc8b785092e0a22dc1db9705116e01fc8ad944d1e59502e803924f116e0b7c28497eb115a4a544578d7f29aa5234b82979f0dce502cbb288392eae5dcc45f923503ee465c40b92b926a60edc991540ba00e493c45b82df0a125234b82807f11722b8c57081dd281622f487f93e70e224e348ad966f117e0e8429b92dca1ff4fcc45c524f9172518492788bf11721bf494a88af29c22b8c57097cf1e822b3cbf58a472af222b415091a5200e35fca6a92832f3e574ccb4979d24be30d4630948d2e0a190c55c8b0725f22f9487f97192fee61cc755904111061e8c42e8861232e2f448fb8cb31e8e3d4479b94d11ef22c74c9992512a4a4744a0c91471afe40bc3ee987d1f4a206a8a3ccc72236507c937994f253654343438b48a1ff5e748038d7f291a5c14bf588ad11721bf405982a12f3e22f42518d8b2e6e3edc37793c4a49f5fac456948d2e0a02cc927979f200e35fc94a88af29c222e45718ae12f9e3d0437e940b03ba535487f91471f6e3efc08181010f021e1402681f7232e0a8497c979d1e5667046c588bd1d4212a429b834f304a3b84b6a88b29d43232475092652e561bbcbc793751dc251bc0db96d52fc6535c2c1914aa1ff5c1445680b305423de42c990ff218253cc08083c133822322927c1f711721bf494a88af29c22b8c57097cf1e825234b8297eb115a02cc15090071afe5354140940b2f3e1e0cce091471ef2493c8c590ff20fa22cc0da81ad1f9248e429b9354a28f3d448a390e7117a3b84a35902f2c9d5fae94a88af200e35fca6a948d2e0a2b8457194e12f9e5e7cbf5564f87964022bf5c8b90b2235fcbf588b90b221e1c7a086fd2c9e3f0c8738ee1117a51ac81784a3329a44641e581512a515faebf58f6327ce5e0abf5c8b705be142403f88b90b221e1c45f87112fd622e445f87110f0e4facc638f030b7e512cc9357eb91660edc9918f031bd637e47e190e7117a51acbf54f63916e142403f88b90f0e35fc1db8f031f86439c45e946b1ec554a645f90cd1165401e8d2948d2e0a4a5445794e115c62b84be781dd28165e749508e45315a22ccc209007234a22fc27a8079285a096c14081f72806504405982a1117e013407c83bf0782670446450078b5a22b2c20c8b9219a1c44c2088ad054202cc07d8fbf009a3edc8034eabae0a0a0441586df2fd25cacaa686230c3a) (ReplayFast.packedGroup 6 0xd1c1e080e9204e5aa49aa84d3323965b6cb684cd0b724c6acb6cd7f1af65d04cb69549117a37b43d1972f10253cc67fc8fbe9f8f22b40598f391ff23efa857d7412e0a40cc45c8e4331265d5441594b30b5a22b4059828103ee62e427a86ef100a617c458944d009a587479c8fbf1fb250447db8e871e563a4c018909524623df491f82d70eee42bc7bc88ad2e0a3a347e38f3128be22cc734993d1e8142bec71933b1d1e5864baf561d850207dc27a961caeab5d0481985ad115a07dcb8280b3050213d4baa94032822430415088b0aeab16e4ba090330b5a22b40fb929526862054377979520c65c1445c8e433126632c0598281317213d4baa85b92e825c1481985ad115a07dc94a88b91c864d0c83188150dde5e540598281317213d446e90af292a3ab48da84f52e825c146e384cd2c9946d68da97412e0a22b40598ed9110622c41a8944d054245c4baf9397099e13340bc80cb1e7203a4bfc94551d0546d645e91b505d23e04b5e834b11625d04b8288ad01664d1c1508da71f8a3cf2baad8d9117a3b6444188b1054245c4baf84cf099a05e46e38f2b2c625254918939701923ce407482dd227a5154c71564da63622c2b0ecdc72c3a3712c6cc4f507965e9479598d92e6d390eba085ad115a07dc94a88652e0a390c1ec95692c9a22ccbaa88b09c875d043cc90330b5a22b40fb92952e0a670414084f51c864504a598929090252ec1fa9063102a4bd4b2193d12b6622ccc598241048e3cacb9e83c1077e4e9ca315141ae8240cc2d688ad03ee4a5472197f110ca5c1414098b909ea45043bb83b72cae617c84a835f2e0650ac4595141ae8240cc2d688ad03ee4a54bf89705050213d48a086ef2b66617c45997032c2a0d7c99551418f325c1481f881522825904ab64e43ae8240ccb8286ef1eda40fcaef88aeacaf48fc1fc9656a52b5c144589197242d624ec4988aeae8322c4ba085b9116a07dc0bf92b09be337c48985443809a3de40458f2b26ea510abf3c1ef06be0d64bf352a185ae4252819d0612f7559c6b389032a92b1bbc77086f31d5956cea3d95b2ac2b13d48309641315a62ccb0a52b3a0c262b481753879e0a46d49c392b2b0373c14c0d4f4b917e3d2ca2e4fa79f4e22fa8fdd1fb29295126a2488beafcf406414697e7293553760399546af335e6445f4f4191723d04a6e8e88ae3722fc3cc971aa59b2194c6392ccac830a041fb83f905ae49ecb208e82a7af1c4445c4d9582fe06040b7903f115d485641392149c1f4e4c7078cc89b2336446ca80dab0ef22dc7969876a91b52344585893abbe22bc45d989327ad61060fb9841117d428685093c4b083459c0f48e5f2c3537c66f88dcea91b5234b8288b9308222fc95092950dfa4f9c45b807f09f2390c6f883b71b9d4a5694a948d2e0a5e7c03f88b7200e22ec76688af29c222e45718ae12f9e3d043ba9024af3f5e7cc2088bf291a5c14ac584f9252a22bc9508d7f29aa07dc80388b915c22b8ca7097cf2f3a40ac7a88ff7310622ec413970505025534bf295a705b644d2c41c8bd31060ba445692d9226a44c498a8df30986132c8044f51af3a2b8c57097cf252a22bca70948d2e0a610445f92a11afe5354ac5979f205607dc80388bb104e22e47a8972b232e463c4564f51af3a2b8c57097cf252a22bca70948d2e0a610445f92a11afe5354ac5979f205622e4c4188ad0f0e4f12815d1a5291613e46bf88b90dde1b9c16d944d1e560edc6e791351e5a3fdc6f58df91d1e36dc815945f0b1e3d44cb390e6af3f46949509295115e5384c2088bf03ee5234b82958b29163dec6bf94d5200e22ec41388b915c22b8cbe7979d2f3e1e448d5905b115a465c795972b2f2a206c377937532695e7e9508d7f308222fca46970505022b84bce979f117a128c8be86ef0dce60acb9b81af03724fbc456517da54222f41749841117e401c45d9883115a17048be5883a54222f417484a3234a3a6494a88af29c2610445f81f7291a5c14140965d3106522c6bf900715c62b840ee979d2f3e465cb7498eb1de23d9409e8f0104c2384c70a8e170a1e36f2ac5d1a5160e2b3c75e929515724d3445c948d116e597cac59287183e22bc9508d7f29aa4a0ccb49841117e07dc80388bb104e32c4bcf979d24be30d46309705237647148d28b07159e3af494a8ab9269a22e4a4688b72cbe562c94388af29c22b8c57097cf1e82307c9508d7f29aa4a0cc2088bf03ee401c45d939b2f3e5e7492f8c352e0a0a0432192f90b26545c825887510e208647a38f7b2fa63d448738bd1111a62ec7a294e70dd61db2a8bd295115e4a846bf94d51172164c8d28b07159e3af455c934d291a22dcb2f958b250e53845718ae12f9e3d0460f9283308222fc0fb90071176209c9cd8cb12f3e5e7492f8c3518c25c14a8b8bd1289a3cacc5d92ed1172164c8d2928332d23a6445f81f7104e30d4b828281160e3dec31593170432620cb3c975d16364944b4993492dce50649d28be50dce3be4ba153a59172164c9418c3516364944b4995252cce49bca0f9203274a503c7948c3f1e2e570ca06929b21365dfcaa08b49198e332444796d50fbe4572976d2ed29ce46acc269678a38b2c749289693238a65c43c894ff23563aac5f28eb7115a2f44a9296e7232e3cacb3394192e56206cbca926f0dde507c9ba924f2c8d)) (q (ReplayFast.packedGroup 6 0x7dc41388151162465c4568eaf2eed40a6ba090af11761e64a4988b7259a4dc47bd90332e0a1b7c814956331d249fcafb8eaf28f2576c45652cda92622dc85788bb10ca4b349c088bd26c622e29c0d381094622c29c0d493116e5d04b8293810dce62e485788bb10ca1e6496688592abe40ccc639371115e51ac3779215247e493445e91530b5a22b28a9c28d1ef622cc0f793012e72454c6bb93252b5a59541e083bf077a120c9d58ecaa49b524c45b90af11762194966936311714856a4988b7215e22ec43292cd242a4d8c45c5215ae825c14457828d292622dcc5c90af117621943cc92cd10b2485492690eb0eea5d04b82903326e23decc6388b303de4c04a3590af1176524c45b88653172391c9818fe5043239c425e8e891d264a4a90ad741215e22ecb8293711ef648544585381a92622dcc5c9741215e22ec4328799115e4dc49c09551102a1ef48109704a7035d04b829493116e62e485788bb10ca1e649668859206622bc14693711ef6631c45981ef260251ac01a9381221a205440e88b11c96073c9098e99272a1ab49df936311714efe9b89741215e22ec3cc9705051a3dec9c088151c9622c445988bd02a24efc26692d2a72b22ec9ca924d1cea39ec97887cf1de9557eba09705206622bc14693711ef6631c45981ef260242bc45d9493116e21943cc86df2052557c41286b3231a547c8378219116251bc3e7923b097a5582966d7412e0a42bc45d9493116e2194c5c92cd0d664082966d2cd0b7222d2966c5ad2e825c1445680b3259a22cc8b39033115e0a349b88f7b215e22eca4988b710ca62e43ba85b926824c34bf38175097257dc9d096431dd63db4ace52cd91625d04a4988b7317242bc45d92cd116a1e64432942b22ce59fc2d688aca6e35d04a4988b7317242bc45d9371259a22d43cc8865318e647ca159167116259fc2d688aca04322dc3ba85d320414dc6b5d85b926e14a4e45e92f125265a3c88b5371ae825c1414088b303de4dc4a4988b7215e22ec3cc88652c5e62ec45882992c6e4cccb0c88b111665d04b8294692015586645788272d96416c91f9619116607bc28c829920aa4ccc0a896372e0a02e405b921909463cacc4b803120324bc4b7b5897867a1bbca4c87d5312d586698d917723da1334aaa95652f2a1bbc3ea93252ac15a1e91f9686afcf5d04b82835b06ba5f9c25c84f12c3162ee4588cc7117a22ccba09493116e42bc45d879910ca58bcb829469201622bcbab8acf212d4dc6a4988b7215e22ec3cc88652c5e5aec2dc93710dce50ac4588acf31765aecba090af11761e64a4988b710ca4dc4a1588b311620a6437386eb0dda1bbc2dc81f72e0a0ef446e83b30a32128cb1b815120aa3cac7638f3b22ae22b4a3485bf262a402cb6288af0faa209cbef58bb917a331ca349097a156524c60f8be517a22d248198b071d7a6314af895252cce22cc7f58b1d2e825c148fb81f7291a318445b90af1962402c7c28ab930c24944a86929b23a6570ca0c9653283e5504911965f2c895b1645e8537099a5b1484b500b8532402ab0cc4eb30b23d6ab22d0ab17ca2f444598feb2a1a4a6cae18b072c0a22e4b0090a72c8950aec63947b323d4dc6a4988b70eee62e485788bb22e65aec2dc9371285622e29b8c8ad2e8242bc45d87992e0a22cc9a09555116159feb8295552ebd56de61a90a72b6d455eb17915720b648fcb3f5493ae825c14a499371115e40ccba09705215e22ec7bd85f9291622d4b0c9766a9270edcb5d94932e8242bc45d886526e222bcb658729189a5c143cc962f17a262ec91f882720b64b948198b0715724d348dc98b900fe13e4658948d03ee0a04a16975318c23c1437786e70dda2f948559325239a22e461a95b311662c74c628feb30d6602ca4e92f1067a00ac753888329b222c456798612cbe4944ae68f25198e5f243ec8e3f2fc53c96792932929be2d24a92908725365814a0c994f31f6564ca0f958f233d3a9eb828281117a4ee41748ea71e5a40b474191ed230a5e5411296c09e0b22ec3cc882710ca5c14782903f01762164a978e5ea6e342bc45d949310ca40ccba0970500fe13e43cc828d26e23e042dc88b529163dec1db8035317a5d04b829493215e22ec3cc8865206616e445a948b1ef658bc1db81f7051a01fc27c986b2c2e5d04b829493206616e445a84f900fe4dc4c5c86ef26be3db49e290a32da5585eb0b9359203d62f645998c7323e51ec782956d05b60b54c5e90469e0b22ec3cc92e51c7a20527c0d493317240ccba0970500fe13e485788bb2ea6371445a81ef1f01524e81997412e0a13e4a49807f1e0a606c6f89131313a360cb5d568d9b8a5a32bc0cdc52f01360e03f84f905025d4c0599780b0375d041db97049e0b16b44565493a9260de426b8f05099e606c45854938b7222d2c5ed3a93179606e99d92b0a15f52fc81990af0b725d04b8288b5050222dcbe6807f22de606c0fb92a5115e632c45891970b5a22b2c0dd7412e0a22d414081f7116e01fcbc183b705c2606c2678f2d264640b4a49802b1b0637d406d50afa15e16e445a4f81a59a22ca6bbcd771af63e02857d0af11615d1e07d80fd2e8d42be85797412e0a40cc45c8e4331265d5441594b30b5a22b40fb9295338202cc27a944d2c3a3f1c16e835930be4dac7b68073285a3cc4cb697412e0a) (q (ReplayFast.packedGroup 6 0x22ea844d8b1211222e2b8dd8c7259a5c6cb0d91672cfd4226458908928de1b7c8c697f12e0a4d94c32828d318e4c84b0d88b522ce02e4c3a90a0a6cb22cc2d688ad2682011c9b286852ffd4236a44908d2be622ccb8d94691c9e459cc5894932eee22c4a919705051a55447bb88ad0ef245caaf9c5b9211a51a4c5895512be622c2aa8d5512fe1393e8469469316222c472788b30dbe463445c9719117a57cc2e19899115957ceaf988b49c9f5224c638e4ea11b5224b8288b71176423445a94650b92172ca2497cb318e489445991a52a41423645d9705116e418495281e9291222ccc6391f121195b1eb639281294162c62dc88b5116e5c141db8035316253b4a068eff2952483c45d92cd266e0a3403f95af05aa0cdcace9361264a122c795835b25c236c445993b120326164a8196f3116156be45a88b72e0a0edc01a98b129da56bcafa940d1dfe52a490788bb259a4cdc146807f1d165c14a0695f5116e52a4ad783b7006a62c4a76953311693a2e4598e8b2aea4f5c78a4db1916e01fcc638f152a06412c6d852e1b0ca22e2745ce83205a3a2c97080db20da3a1c8259402aa6722c4c7182990252052ca999844b16356bcafa9705281a3bfca5488b7241e22ec966828d1eda62c4aba85b9116a22c49eb92271e2a22cc14c97b0ab5f5c14a5485b9116a02dc45895af0b5a22b2a54d167116e5c1490788bb1dfe52a40f488b3318e393c77f9865117152a62dc88b4a66f3bfcb82940d051a22dc03f812f241e52d499b88bb116622d496694a92072412c87188b89dff22c4b8285b924ae16b445655f5abea22c299bd03b296a22caafac16f0b7222d2b50d04b2d415a46a079202abd7205caf596912be95e364599719117a054485598652e0a22dc03f92272f1a393c99b8eff2de643f46fb8dcd2a02379484c578dae0a22dc03f8c212a4a3fac45d8cb32f1a30d4b868fad2a3254340f48b469dff22dc45e82db05d23bfa87ec8b7076e526c7438df721fa0b5489a4d75aed65c6445c5577aaee59fa8d6d1ad116d577612095dc9e7f4d1c1e48f3ea30b02dc6b991849adf35bc6ba9876b0e707dcc394d719ae235ac45a505383ee414abe6c28120c25f329fcd3f92f7546ce8d98f2923cd4ea69d495ecaae355c4ba09910a79b4f3445c590bb2165d04cd05717b18e5c5ab3fd67f11695d1eba396f8a5674accbb5537da0c24df2998c8b52e824cc27b3cf673311613e830984ea7e341849f856f3b18e5bca83ad8c720e935e66bc8d76a5fb4bf445a58a592426292aaac17f2aa940060f49000a897631ca255247ae82491aa98c5192a6222fa842d7412109513e28c944ea44f13e491388bea0db631c836575faebe22d284dc3b72e0952d6b8294b5117d45be830916eb1f763ec45c53d9af764f62a14d061285150b6830942ca8a707dcba09452a76341849d852f5a0c24bd2bc3c30d2e094ca68d29328b15b4184c56503ba0c240ea8c4d0612311522e830948aad0f3df4b43833c9d7b418458391b91d7a3e14566587ba37a61ea959c8bd25665e1a8efd1df1e52426c8d9d1b31e2d3b7e56791a5160e3af2830d0612f75503683097baa36f5eec5838a31236e46e28d9d1b32e8250327e3cfc7117d4f5e9eb88be9b2b365445f544ba89622fac63d8c7117d46368c688be9f535d047d45895ae826252794d7411e513d9eba08f66ab935d04ae45203ae82480aa9fd53f117d399e73388bea7d74fac45f58efb1de22facc1d983117d61bec3788bea0e741cc45f5873b0e622fa761cec3117d5d9ebb388beade75bcc45f5465a8ca22fa848d091117d5fc6bf888bea3e347c445f57bfaf7e22fa814c711117d37ee6fd88beaf8b5d04be24ff99ff222faabad575117d40e681c88beaedf5dbc45f4f379e6e22fab7fd6ff117d5c3eba0970ead975b2c45f5089a11222fa922d741248952fea5f88bea8f751ec45f5099a13222fa8b6d74122d93f567ea88be9f3f3e7c45f4f9b9f3622fa8b4d74122d150ae3d788bea927196445f57778cb622fa711c707117d5aee3c988bea59b1e6445f4f73ae823dca9b8c7b1117d42beae195b7ab6e22e2af6ce832df657b2ba0d7412e0a42bc45d9371259a17e4b5d8281116a5d9c711945ead775aecba0970526e23decbbb90af11761e64a4988b710ca50ac45992cd0bf2517c7469029116222f4a268edea0533184a4697412e0a5ddc373902917ca47dc85788bb0f32524c45b8865215662749b892cd0bf2517c746942b163a22cc3778bd1183e32c48198b0711622b3c14c8ebd318a4c0485788bb292622dc43286eb0dda532c45c530196924c04af884b92a4a4c4c845930d2cce2ae4ab2933b148a3c3cb3592512b625814b22929b31fe58048e9965323f65064cc29223198e5f249c35301ae8242bc45d8799292622dc43297770dce5c1481993711ef66274a1588b32602404c1218f2b04324b344588299159e17e4a2f8e8d0dde40a441394bd098a16b445680b31e76331c84b54bdae0a45c484594bd018a030c0c0933b2ad65e546ed96ceaeef5d04b8290af11761e649b892cd0bf2209c7bd90332ece205445a88b103ee465c45697770972590c9689741215e22ec3cc9493116e21949669767116a209c4589705289a20749b88f7b1d221ab49968e8327061f448bd88bcaeef5d04b8290af11761e649669767116a) (ReplayFast.packedGroup 6 0x20943b888b90dfa45cc45698dd116a07dc94a8815202a1e74ade58ddae0a17242e598dd20215fa69fc97e91d5622d29b5c8bb05c20edc03f84f926d63cb4b7d93532e4535be03f83b701b555c694d9570a8575be490b88bab2a34cecbaf5749987e5d22b45d94f31f547468e8968b214e6542c10cc21186a3f02c8bc8b3163a645a9fcd3f911765c1445b903300fe1424c1083b705c24c8ca158d6f243e52d4c4481f7050245bca02937d1eda4a2aa5ad42b2e0a22dcbe69888a85740cc9fc88bb2e0a22dca1594b5116661740f485b9116950aea1593f911765c14bc193e7297e459c87098c7116607a49cc54bfa97e3b0ca5f903327f222ecb829821116e0b841db9371264a5b84a1593230a1201fc140942931465014b468e0b1ef63caca769357235a0e8c24293eb11663eacc2c80c7304222dcb8283b726ae52cc84488af27f222ec17093231bd60a048f694bb20c60d5cc538e1130ad3b0e2e188b4a97f40cc9fc88bb2e0a608445b82e1076e4dc4a1593230a1201fc4569399050202cc94a94052f023cac9ab8deb296652ec8318eaca6e35c149fc88bb2f061bbc9f39371129245ca9b8c8ad27f222ecb8288b700fe1424c109783076e0b84a1586ef061e24bc1859399050245bc816937d252a367440a94b3066a4dc445853998b7222d29b8c8ad009a5c140668fd8a85750ac9b895bcb043422445790332e0a22dc9fc88bb0dbe22c4c109399116a52fc45981e930ba62b4761923528764b6c8ee88b91d0e51a47574ec3a73222d4b828281319651a48f652dbb0ca22e2a5fd8211162422445794bf1ccf631cb829399116a0a0436f882b1cce4b6c87085ad2f62175476188aca7331b7c9cc927eb04316e445888b527f222ecb82944d30413abe9c493c4a2df0a048b753f9a7f24b3484488af1d5e209c40a86230c3a5d9c45a9239116222e47cd984129fd3abe36f9239a47216e445a5239a8d24fe491c9865117148e684488af104e48e475793f9259a51d463088b11b2a1bbcbca881b122605e4b828281116e0edc848807f1c3622cc7f58e931b224c9401880452d9a0b5445c8da701b60d4c7db8e8d292e3b8475481511faa22f43e796629fd7610445893f91b2a1bac84488af104e3abc96694750dde5e544898edf234a2c1c5678ab9269a5234c30928721225c14a268281215622dc1db8be523ee2f4403f8c211fd65e2c45c8c35310a2c7492896932f1a54947d3966716923f04a8693cd2536507cae18eb1187e5394707940f1896497c1bd8dc4af176104b828281116e0edcbc588b89c371bac70d944aa9cb01fc28494e507ea63c2b66cd912d995e2eb8288b71162469403f93f92f16412c984979928d65bcc45e8151294948e645c92392e0a0a0445893f9211222bcc528f75117222c491c98a527f26194b8293212f265d7ca3d88ad0f0e4f127bac8b305323dd4c0c88bd0b8665ca91cc8b127f248e481488b8a4735c14140923911664b34b8b5091a7f24b3484488af104e418c84488af0c46187445893f92122209c966964d11661b9c6fd90752e36660c456564dae0a22d4140906328d247b29fcc5b927f1629e45b9705076e4224457861f29da1a0cc5353899f6e1e1c9c453f9ae0a22dc9fc807f116a07dc27c964d076e37c49cf8d830b5a22b2a7fc6df211222bcabb85ad1159593645b84f92e0a01fc45a828106ee0de4b268cb126fa22c4b82944d1169593645888b5116e0de485588b92c9a130c265837729fe22f48448ab9269a4fe458391b92e0a07dca45948d1692128c99d98e32ebe3a3c6d988ad148a458c7878ee1250e46f4af89805157229147878b072b622b3cb355805b00a51c45f2990b17a24b443cd9366b21730d445c94ff199222dc6309705116a5f3461095252cce3f0494d990b2b8663ec94b8c3f31a26252a7fd08915724d349fc8b0723725c1445a81f718c252345a488af104e308480b879129fe22c45678be530c24a1cc3d95f1255222e4c0a8bd121565134a9298211962642c94d95b12cd616b45235821916e01fc45a828122de3cb4bc152a99172331c9549089115e209c45b879129fe405cb2693f909f25c1403f88b529163dec63097cd050207dc5a48ab9076e60849cf8df11b9e360c743923f115a3a4cbc18d6f334e1e1c66396a721ee623cbe487d9271e1c4cbf159a7a69a2c1c8dc948d159e618494395f130f62f9429b84f92e0a01fcbe6828103ee22cc58e99a72f8a3fac81a970f27e249445228cb107be5434b35902d2cea58148f68c352b8e3dfcae4581591621e4436f98152e9e55dc30e92d111594aa645b88b511625c1414081f706ee0de49f3933b2ebe22b49549089115e209c45b879129fe2d2455c934d27f22c1c8dc88b5291a2b3cc30987b186a30845f292872be222c40fb970506f20ddc99d975f148a59acad899411f8222e425190172c9a14cc29b84f900fe0a04b2e8c612f9a3b843ee95a129322f4437790ab289a5ad494d937d06a663ecae18cb1008a507c8ed8c3f24be5a42954d2a911660a649f7564d916a07dcb8294692c9942262dc90892e0a22c492b85ad11594e66a1593712731422684485b91169422684488bb31626104c3288b8b163422445d98b12fe21a2436f88b1259a59fc2d688ac9c37388470d9074a11322dcb829089211a4bbc84d9210a1135c1484690892f06)))) (q (q (ReplayFast.packedGroup 6 0x5ca681b913ea27b461499d82d5227a5ca4aec4e21916a5c14a45967f0dbe1bbc27c807f285a14cc29b96b5116251341db97cd050207dcbaf88ad1c42517c74790851c0e3a0c01a959d1efa53b416a819b205a5b1c06d4e83a06613e4b82807f116a50b4458944d2cfe14dcb4a948b03ee5d7c4568e2128be3a3c8428e071e5a1b7c37783b72f9a0a04778813f027a47a48408e8305aa4edc89e9325293a5e82741c8b51162513479681f72ebe13e403f942d1d064614c728da3227d5da6a599769067138863758e2125a159fe45a970529163dec9fc81f72d2a22c46b895552cfe22b471288b12e0a51341db828127f240cc27c81f71ae252cc413956d115e442c90682db05aa0e0490998e328224612712ce2527fa1c248b95263916a07dc4588d710dce498c6b8879d0f3656f2931d67f0b5a22b2712c8b52e0a522c7bd93f903ee5a544588d712cfe4ff44568e2522e6498ca8988aead2b5a549fc88b1230265eab4ac8b12d2a5c148c085b911695a56b4a85b911695a568198b071dbe2b3c2d68a472af24a1c45688b11ae23184a4681f705025a5405982a10b724d1c8068f5b169222f466388af157214dc8de95f10f223aacbab95772cd62f445f286ef2b6242ac97a95251cba4a6c9a4974b186a522cca790af24dd4d269a496d923c542be85788b6b1f730d4c7d51d3a3a66082ba4cbe52cd163ee85598faab1f563cba4566997a259a2c8cd9191f813e3e58395b1253648047c7968a9ae335c481988bb2df216e4c4988b49ae322e46b8924528c222da6b8cd71248a30d460f96f9196622ec8198b0717ca42acbf488bb0b7222d48c088b0afd316e49a388b51692331c4588acf1dbe5234bf4944d17a247dcaef8ab9269a597cc3095cf32724ca4ad899412536570c7d44d71917a22c42dc88bb268e5be445a853b02fe35c479f52458b724914b7c9033317e22ec27a8cb3160e318445a8b49291a07dca4597cd254a2ae49a691b928a64d1c45e8cc711622b3cc309287237a57c4858931b1d562f441db82e1269245bc91a83e709965d5c66e972917ca415c45c8c352cbe55c28b7c8bb116222d4b7c807f22de5fe48b6837931c545b6bfc9033160e22ecb7c88b503ee4a9455c934d23722d24a469453268e22f45679861237a4a1caf888b1248a42c498d8eab17a24d2417083b70a6e01fc8b797cd09ea50b4c5f8cb322da5c8cb948e0720ae550445d9453268e22f445a90332df207dc85882e1076e01fcc5f84f50dce20e4bab87a70f4a4a52aa0cbe531c651348c282272f42149cb2f91e92b62550489f5571ab6255c2bfcc8bb28a64d1c45e88b1248a22d481996f903ee3aac17083b700fe45bcc5f84f506ee5c8c6b997f8a52b4b4445692952f0237e4af550b19176514c9a388bd2df240cc03f88b522de07dc92298bf09ea02cc81680b7115a0f5c1bb82d921620edcb9197f99eda5fe4992968ca8a722ecb7c807f116a45bc27a83d128a64cc41bb902ca48b5be403f88bb27f20f442dc88b5266214ec0fb916f01724912c5fd6f9050216e445a51b3917632c480b9570ac7b58f445c526fa4de62527e1c8b90dfa3f0acbbc47d30bd5ea6bd488bcaa4f4fe445c8c35214e3e7270fcf2b26ea22e2712d3f91c4a387a6bcc8b91f6e1e1c6bc88ac9c3f387ca935571acea55c2b1ed0a72c795636ac69976a3c722e461a91d0a3bf39348765203a83e480aaa0cbd12a81613e9fc904111714a867b692a131c5577e45d90612bbe613aaa0d70501664d1c66393f91172429c61a8c6120c207dc140952523a2506494d994f24de507caa091df23c6337466f91b308ba116cc5f8f39251e56dcae18c1f00fe522c1db95671b0635bc1f39723005642142619246a9d33f04a749976a68f4d1c0fb9888a68f0f2c9a3996f09ea5c14c6e99c122d24bd47528f0701f603f4ba389292d464ce2783c8b10b5a40cc1e5934732de3c1c27a88b931ba3a9402698791d0e5c14b2a81db258202cc8b492f533824fe437e8fbf1fb20efcc878f731b3a4fcc7da5879ae0a02cc14094110b5a3f62783cd7b1afe3c1c99cd03307964d1ccb784f5267204b4b8298dd285a01cc7b6828130f23dec752929522d24bd4c9180d5246217547b74f0785ba10e417483cb268e13d478384812e0a637475280b322d24bd4ce090270b5a4dac45c93f92e0a637475280b3079613d46bf86fd0b5a0ba416e916925ea409c21c95d70eba597470c8dd104825e8c86088b3075a3de48f58eef1b3a5084a3090e71f6e5cb4458536b91920efc7df88b0acbb63748198ea52e0a02cc1e584f522d24bd49a399c1050265bc45c93f900fe0edc17093b922de5974b518d6f006200ac796936b2e520ccc18e946131b2128c45856a3ae8e03fc0808f3909025a8c4644ea58b5a22b2c6ec5b9116945a60fb85370a2a45a29a3d3470b7222d40fb97050502637436f86ef206613d475292f51cba579410c53478b5a22b2af2c0d501a648c297ad9c109ea5ad497a95e528593a9615285370a2a3a927dac4a31f6a4d1ac6ed8dd0b7222d2c6ec5b927f21dd4c6e5347a68e638ac6ec1f72e0a0a04c6e93f911721bf481984f5202a462429b9173115a4a5440a971f29661eecb2b9568a3135c140fb9469263622c2ab4d9c1115e55a4aef9189006a3db4b5a833aa02b1e6c3ce95bca15f307c85758dda7f2) (ReplayFast.packedGroup 6 0x2ccc9088b3318e05fc15092092ebe5edc8b3984123e20b5418890d91176412ca9b847d264637bc76983a91b4a4fac8605921b0ca22e2bdfc5b911694d6e9ad96f89d4714147514f79adf20edca5d55ddadf20a2c0ed81192bb93cce7998f791cae5efa6bdcd7f1af622ec16e9920a97752ec458590dadf264348fa54bba9765be4a2685b92f5d52eea5d976b319622e2a26d6f927f216e445a9341289a05e445c9041319622ecb1f9240b1975be42dc88b5268205bc457943b0302632c5e88be5169246945838edf291a2b3c0f480b31f0a618494395f12a4a47dc55c8c6127f242ac820965f196664e4c89929b23a6653ca0c96f927f2410465988bb159e597ca4497f72e3216e445a8281291a2d24a1d8b07186a58f4a0f8f67215e564cc3487332c0a3decad296ff2eee16dcc3354439e92510abb5d6f90b725ebaa5dc5b92df258fc8d288b52f5e4d0414081e927f205bc0c08179267650ec71188af1eda632c99288b92df250ec82097f71176412cb81985f06b20b9ca5d8eacadf322c485596f911725dac8208c21116e16e445a986530825aec7a490e12f0e5eec58391b7169228c47d18ab91e3246f498c92872be251c445785ad115a0a84b82817f291a35d46638c61148e16ccbd892b128ce4f245f2994130425d3c5e8929b2b8658d4a0f8eb1104e118ca3694931c9a18748768e392a76173c61a8f7d14ba30fc1af8f112f2e5814a07960123f151b62d993c928da16b4456804d2e0a127cbc385b9116a0a840bf945f1ff25abcb1851f9ac0e47e48ff91d4ae9f16cc2db88af2df222e4bb5974f0aee20bc7fe8e3d23bd4f2645c98652ed65be4b5d8f4921c235d49e4953f0dea39447744fa38b7222d4b8285ad115a5be445c986504fe05fc150976b2d763d24bd890e09aeb16e46ba85ad115a3e8c72b96f91172434c45f4fa3916616b445697051f4622d28e9d94f23a54c662d693192a1a55f49ec58af916e01f4c5755279cae549ac27ce57309d3d2672b8f489f8f395c7e3543b9cae50ea6bace571ae9386e72b8e1aa793395c9e488be9b2b395c6ca4f4b9cae3d2aa25ce572895631e72b98c6a727395c9c94f9d9cae3e729a1ce57268622faa1ace572869475672b91d4a237395c88d526b9cae49aaa9fce572a7d586e72b961aa547395c95153eb9cae4faac77ce5731dd3e4e72b8f93117d387672b8e1ca20b395c88288beb0df395cc3756eb9cae5baa839ce5720e55bce72b96f2afef395cbfb51f19cae47c2903ce57240d3fe672b8ff8aedf395cbb74f379cae3cdaa2ece5728b9668e72b853cadff395cb7f57199cae5c62b65ce572d95511672b9444a083395c82055a59cae56928dfce57237d482e72b920aa903395ca4050d99cae436278ace571e2951ee72b947aa913395ca4453099cae4c2295fce57257d589672b90d89f3f395c7cf57cb9cae5f2ac32ce5730c9524e72b9492aeef395cbbb4ee99cae3ba2711ce571c455aee72b96baa59b395c96654519cae5142870ce5721c1436e72b90daa6334c642d68a46a633395c98c88ad2f762c1cbb596f92d765c1445c8a3111622b3cb1299a314b64fdc9288b1d16364c8415488b5291a07a40bf993931ae59ac06f80e1157243147b4909f1fb65e1c6cb5319af762c1c51893192c49395e2dc8e569f1f4a6ca928c351f1e63eaac9d5932b1d395e45a8e570a765c14ac688b1115e495c2d688acab1b22d472b853b2e0a5634a468b49159e22c48198b07291656c4b2f8ab924ae16b4456548ba91622dc45c90a7116a395c29d88b12aaa3aacb828d710f225d5c5f291f717a2405c8558b4920662c1c76f958d250e57c460f8c612536570cadb9694ab1b22d40fb948d159e22c4c3095791f0a02cc522569597a25a546588c612e925634b1a9419240555562d688b51cae14ec6b888272e0a07dca468b491dbe2b3c4589033160e22b45239257232e55e455c9287237a59acaf895b128e255546b8879b0f3a56f2aaac8b51cae14ecb8281f711625d7c66490ab2916307c45b8d7118c2555483186df17ca5d245e88c352c7a59d494d9919215e625272bce57116a07dc458931b016616b44564e57916a07dc458970502fe4ac2a45c8b5291614ec4588e57291622c445a853b03ee51a498d548ba15640cc27c88b503ee52345a496951dbe2b3c4588b0718c25c1403f828129160edca16944d1de248d46db946922e23e1429b853324c66184b3f96b517ca61ec94386ef0dbe57c45e898e31de248d445a9705050222c40fb93f928d259fc36f8bd1169240cc5838edf159e52347c29861250e57c4377926330f62f9427c807f285a5134a458db71e5a3dec1db97cd21565a546588d7118c235cc8c28da331a6416c90c92572ebe4ea44578ab92aca22e461a8d7b2cbe5f24af79570a43316b445658e3b1c648646ef88bd198e567455c88b9186a46ccb2f95b09de35c1445a81f711623bc46b88e21208a22c46b88e210f2222f445a81f72e0a4ee43cd879d1d1a4cecbaf92d1115941162db90449de351a498d4e2189f25c1403f88b5285a14cc29b96b5076e35c4b3f86ef0dbe5da4b3f86df0dde498c45a853711625c14a26903309f201fca1683b72f9a522c14081f72d2a38840b7818102f209ac77897951e5a421409f813d23d2420489e8e07076e01fc6d182272e5235ecbd09737227d)) (q (ReplayFast.packedGroup 6 0xe2499290610a0e0a040f4988726ae42546ff835b30b25bcc4585429a852371410c980b1ef64da4b438035115e37f4ab28e0d2c1566ee49684a1337537f6c6096f91bfa22ec966946f0b7222d40f488af2322559477e88b10a820a6425499a327654d6ec6096f90b7222d4140906103d2621c03f97cb0dde11b436f846f08be4d6c9d9849d076e51f445d829127fe4c1c7e7923f26d222bc10e931720965b2a9add6f900fe4d6ccbb57cb8dce5f2acbbd6f9318207a4140906132ee551abe5d8c12df222e437785b9116a41840f482810dda1b7c2d997cb2e0622ecb758f491e964104a81904b116e4fe4121980b20024da2b75d6f931825c0c65888bb0dda16cc45c86eb2dd62f9436f91f7186a1bbc2dc88b503d22d2445e8cc928be0edc9028c61116e307c853944528a251ac80c80b32f5e5a64b9c8eed1d7a3cac7498d79318a5254af896691f3a4a5c9878e411e8540662d688aca8bf630445e970311761bb42d997cb11721bacb7586ef0b7222d40f4945f06be0d6480c950328d650042d688aca8bf5be4c609703117616cca2f86ed0dbe1bbc2dc88b520c207a414097692d425be4c6088bb2ed25f2c45c926b0b7222d4903944528a2394c726946b1caa43d4737923f264a0cfc19e959d006e43cc73c8e5b1afe4bc494987ff08c247bc40d88411cfd5a8645b93f900fe40049ab9095067248fc0188035203222bcb50821ca6d36304b7c83b726ae4da2800d8c12df216e445a828108c640044584d7fb18207a46bf88b105325bcab81d6f931821bb42d997cb11721bacb7586df0dde16e445a906103d20a04b81920f116e307c8ed932b0dde1bb436f85b311721bacb75920f116e307c8ed88bd0b7222d4be59703292a22c4c6096f91d5a0ba42dc88b5053622e40f4804d26ea054479998ef06a20904123803125820f049d3532b948a4cacb7c98c117ca16e45a488b520c22c1cc6491b9318a57c4b34963d23ee30d445c90a72dce48146309469283e4764b0395b7253a645c4588f0f05322ae40b79176ac0f6304b7c8cc903d20a04830960727264a8c23e94512cae4252995d32b246201ccc2f91cb07d20fac10c565787ee595a918d6f9318241840f4828124624cac01894dca74f4e9c91851dbb1825be445c90a70b7222d4be5970317ca47dc5e890ab186a418458381e9291a2d247a5904b2d2e476c05997af1d7a63144588acf18c257c4a21804d1f0a632cc30917f322e3ed46639434a3b75be445c904119662f948fb8c35214e5b9c2dc9061160e2d2452298c923726314af896692c7a476cabc96f9318216e445a828128d24bf44585579959e55e4c8b929d187e59dc7b38c612b6d483eb7c98c10b7222d445c97cb2dd65c0cc568b1d17ca47dc5e890ab186a418458381e9050252345a483b7241e54dc28482e1314661744578ab927f24c9419f8e5d29363ad49a695d307d6600465991b9239663147a594bb11622b3caf8872b148a387cabc966b2a4a3cdcc8b95cd2c0a3e3c8e887dd25364804b0091db198e3bec88d5703adf263041ad835906ba0d7c83081e9050262b4b818f2b2096141427f90db28ba6164a35905511795da6bb496f8aa076304b7c81e905024184a819445116d4caeb7c98c1117a07a41409061315a4cac91892370062472cb8193db2096513ac60d8c10b5a22b2c60d6f931826484bdf9061050222ccc639481116e4fe403f947b117a4c246e28dbb1b86459cc2091f1257e438445d94eb101a201c99f845f26e54c26c9088b3318e412c2849309117551eeb7c97bf20c2520445b807f31826484140947b209661cc6e2547b91666484a1d8f14a9035be4c6097bf3242418445985b9290222ec099947b2c4a50ecc398f152096404c6e48dbf2ebe22c2b12d8c111665204bdf9921117a58948b397a520964d0c78a575fadf250ec059828105425d7cc7c8181102651bc76c910eaf4b5be483088bb050216e46e297a500e60f3445899512df15896c6088b3290222ec45e843b02666484c63962521c2412c91a9978a8f722cca4088bb02666484c6395a528f6386c45e9625246a10ec8259978b1834414458804d11666304c9091bf1176482479590731d1a1dd48b95073adf2482479597bf116241cc45998c1324246fc45d9217016616cc7c9944b20a6395c7335053a0a63fe47e391971f7e0b7440a80cd01a255ba746d6f932425efc45995a5289622f47468fb4a4135be445897bf324222cc6bf85ad0b66512c7e35073adf26304bdf85b9116205fcbaf907320a53a8eb7c83bd1d456306b7c98c127f25efc2dc80b332420a04c2098f9054222c2c60d6f92f7e4184c609209065a0ccc190832b321a22dc1db807f27f202cc14088b311761424bc188b932b64c8c79c96f9116e0edcbdf88bb264622e428485b900fe4fe40599921050222ccc638d7b1e0637ac6fc88bd2a9240f48618ead03ea11a42338fe09e733ce481b9781315e5fec1ce8da524f64fac6f0986f2df202cc75690c1093a124c74e58c1adf222dc1db97bf00fe4fe405982813182036c81b82db1bde5be490493f9116e0edcbdf807f050202ccc6090372c3622e26f7c8bb061a37bab0dc779324222ccc63961b1f3e16dca4997772fde3ff445e4defadf222dc1db807f27f2142423e8def06816436c8693f8a41322c4b7c85b92f7e22dc1db807f27f2) (q (ReplayFast.packedGroup 5 0x22dcbe585b9116a418458381e9291a2d2414c98a9159e3b7c9e28cc728d23e146ca917730c232cc0b7954d250e61ec457882b2be22f44ba490ab29d25064c8b96f9318216e445a829920c251a48bb816f115e5ebcc5497cb2a9a20ac0f4920b2966365445d98ad02f250ec45b8e230502631c70e8f1521c2412cbbb96971e564a8403990b3045245fc45c98cb115a45cc2e0872d30cd645ec8b929d253658d4a0f90af27254f16b7c85b9116a4f147db80b3115a1e1c45c4fb7b1825be49e28fb709465ebcc54943b0b7222d414c920b116e388cbe5906103d236548bb88bb285605e4c5694990fb6436c82596971c3e3db49ea878711714f1690588b71c465f2c9e258a9a41622dc71197cb278a5be4c6088bd0b7222d47db98a911721e1c45680b326824f5499d8de3308562a67db85b92f9662a43c388b8b1535be4c6088bd094622d445698a901664d04b1f8d9502fa4cec45d923705d64aca6cad6f9318222d414c8d9522ed5ebec6096f90b725ebc2d688aca4175be4c6085b9116a0a04458920b28d24bf2905d6f9318216e445a88b10532418403f81e90502482c859946922ee05f445c955b27124fe47db8787115a4f547bc96bea7f34fe471197cb27894e26b7c98c111724fe4a348e232f964e249e2555bb1825be445c85b9116a0a04830807f03d2482caad88af11624fe4a34952f1c460a64be587832ede649c45e81510946551c6c79138aa8f5be4c6088bd315a4fe4830807f03d20a04aa3902f05be0ba48e595eb2f5248d437d946b2a621cac8a1520bb1825be49fc85b9116a22c414c97cb050222ec9058d952f615f2ebe5986511715f2e37785b916925f2c9ad88b7183e3a8c37386df20825694be584a31161569645e8cc72b4a22c476f98c52be25d24c278cb331825be42dc88b5315a12a424b95d317ca47dc6309526aba76304b7c8cdd19be574c22c803106be57749d35041a6b622dcbe59041094622c2820c8bb117a410445c4ea3a6b622dcbe58499117a3a8c45d904111713a8ec6096f90b7222d4c5697cb093a124c377906103d20a0423e846d0dbe11bc2358ea32ce23f4485980c5018660cca51909d20594d6e9ad96f9318216e445a906100fe5f2ca3786ef03d20a049fc86e70dd61b7c1db92cd0a12628caad985d21660b84c0588af04825b8499290952a8e1214a5983f1117266ec45e8f792fc650eca2e9719115a38ec3958fc2a59b5be4c6083b727f216e445a906100fe51bc0f4828111764b34a2894292df263049fc88bb2416511496683b70b7222d42838389303a4c94bca8e53310e37f401a903b29da3a1c96898aab10f5be4c6083b727f2) (ReplayFast.packedGroup 0 0x220a22c4b7c98c117ca3184bd7920b183e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080000000000400028000000000000000440a0000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080000000000400028000000000000000440a0000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080000000000400028000000000000000440a0000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 79, 86, 90, 155, 157, 174, 219, 235, 250] 0x4000800080000000000400028000000000000000440a0000020000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
