import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14685c)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b452825) (leaf 0x114e2226a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17def42a6)) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x120810)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14c868)) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ea1d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8d6a236)) (.fork (leaf 0x1622bc48831) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd7da8248)) (.fork (leaf 0x1c2344668c9) (leaf 0x13e675282))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 58 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 104 [102, 100, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1498e2)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d61ec35863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1d62bc558a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18bf102ae)) (leaf 0x79072)) (.fork (leaf 0x16e27c4c897) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd0d9a244)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16fed829e)) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14624c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11e80c)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12681c)) (.fork (leaf 0x3786c0d71a43184b056) (leaf 0x146685286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 62 6 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 54 6 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(low h 107 [108, 105, 111, 99, 75, 43] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x153ea028e)) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1ce2dc53827) (leaf 0x11762744c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1857032aa)) (leaf 0x5702e)) (.fork (leaf 0x16228448889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x121892)) (.fork (leaf 0x17a2d44e83d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1696cb29a)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbdd742e6)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xf616c1d81b)) (.fork (leaf 0x14227c4d897) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb024a)) (.fork (leaf 0x1e636c6b8d3) (leaf 0x142e7e284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 46 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 60 7 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 52 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 4 (by decide))⟩,⟨(up h 105 [107, 109, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x15eeb6294)) (leaf 0x1e23b4758ad)) (.fork (leaf 0xde1ac2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb4d62234)) (.fork (leaf 0x17e2bc5382f) (leaf 0x11f637270)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2bd)) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d88b) (leaf 0x107607262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd45a1246)) (.fork (leaf 0x1ce35c63847) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1776e72a2)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13623445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11f80e)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xda19431845) (leaf 0xe0dba24c)) (.fork (leaf 0x3e86f0dc1b63486509a) (leaf 0x149e8c288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 49 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(start h 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 99 [107, 115, 35] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 56 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 13 7 (by decide))⟩,⟨(low h 109 [110, 111, 105, 101, 125, 77] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x150e9a28c)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13683c)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1816fb2a8)) (leaf 0x85)) (.fork (leaf 0x15e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xcad8e240)) (.fork (leaf 0x1822f45a8ad) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x165ec4298)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc33837) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbbd702de)) (.fork (leaf 0x16e2d459893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133836))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd9dac248)) (.fork (leaf 0x1a233448851) (leaf 0x14167b284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 45 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 59 6 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 51 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 104 [102, 72, 40] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14a8e4)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1388c0)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2b5)) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae27c4b893) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd259d338)) (.fork (leaf 0x1a632c61883) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1736df2a0)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15226444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f2fc)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdfdb824c)) (.fork (leaf 0x1b235c64859) (leaf 0x148e8a288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(start h 2 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 4 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 108 [107, 100, 44] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x156ea6290)) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1d21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da3ac668cb)) (.fork (leaf 0x15e2b45582b) (leaf 0x13783e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1887092ac)) (leaf 0x6704e)) (.fork (leaf 0x16a2744a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214427849) (leaf 0xced96242)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x16c6d129c)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43d875) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbfd782ee)) (.fork (leaf 0x1e62dc598a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdcdb224a)) (.fork (leaf 0x1e635c69853) (leaf 0x145683286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 47 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 61 6 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 53 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 105 [107, 121, 41] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x161ebc296)) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb6d66234)) (.fork (leaf 0x1822c4578ad) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d88b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd5da4346)) (.fork (leaf 0x1d63346588b) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a6ed2a4)) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc758723e)) (.fork (leaf 0x1722dc5a839) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f891) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe2dbe24e)) (.fork (leaf 0x1ba3544e85d) (leaf 0x14ce9228a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 50 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 57 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 110 [106, 78, 46] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14fe9828c)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11562326a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x154878)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc9d8c240)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1656c3298)) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfa1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb9d6c236)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd8daa248)) (.fork (leaf 0x1c234466851) (leaf 0x13f677282))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 45 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 51 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 104 [102, 112, 40] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15aeae292)) (leaf 0x1d239c54869)) (.fork (leaf 0xe21b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1d62bc5588b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x18ff1862e)) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c244)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x150870)) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13224444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc2d7e23c)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdf5b724c)) (.fork (leaf 0x1c23646b8c9) (leaf 0x144858))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 48 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 63 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 3 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 108 [107, 112, 100] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x148860)) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x11862926c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x15687c)) (leaf 0x5b036)) (.fork (leaf 0x1a626c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcdd94242)) (.fork (leaf 0x1822fc5b89f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14e86c)) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11d88a)) (.fork (leaf 0x1e62d459893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x14227c1081f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdc5b124a)) (.fork (leaf 0x1e635c698c3) (leaf 0x143856))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 105 [107, 97, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14b866)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5d64234)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x139842)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x63e)) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd55a3246)) (.fork (leaf 0x1d6334658c3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x152874)) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x19626c45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc658523e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f899) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12781e)) (.fork (leaf 0x1c23746689d) (leaf 0x1458da))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 5 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(finish h)⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 110 [112, 102, 78] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1478de)) (leaf 0x1d639c718a3)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x116e2626c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1558fa)) (leaf 0x87)) (.fork (leaf 0x15e27c4780f) (leaf 0x130830))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcbd9031e)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x14d86a)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbcd722e2)) (.fork (leaf 0x16e2d459833) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12589a)) (.fork (leaf 0x1ae35469853) (leaf 0x14267d284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(up h 105 [106, 107, 41] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15e6b5294)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11a804)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x11e635270)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2b9)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae27c4b817) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123816)) (.fork (leaf 0x1ce35c648c7) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x151872)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1922a444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4581300)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x20230440841)) (.fork (leaf 0x1822844f89d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd219431845) (leaf 0xe05b924c)) (.fork (leaf 0x1b235c4c859) (leaf 0x14968b288))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 49 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(start h 4 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 108 [107, 76, 44] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x157ea8290)) (leaf 0x1de39c63867)) (.fork (leaf 0x1d61bc3686b) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x15787e)) (leaf 0x6b056)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x122814)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14f86e)) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1e62ec59893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde19c17827)) (.fork (leaf 0x17e27c4781f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b324a)) (.fork (leaf 0x3d86f0d71a43184b056) (leaf 0x145e84286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 47 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(filled h 42 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩,⟨(low h 107 [105, 111, 99, 123, 75, 43] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1626bd296)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1e61d439863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb7d68236)) (.fork (leaf 0x1622bc56831) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x124818)) (.fork (leaf 0x19a32c6284d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x153876)) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15a2744888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc7d8830e)) (.fork (leaf 0x1722d44c839) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023e440879)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e)) (.fork (leaf 0x1ba3344e85d) (leaf 0x14d69328a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 50 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 102 [101, 98, 38] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 110 [102, 78, 46] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1468dc)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x17e6f52a6)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x120890)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14c8e8)) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb956b236)) (.fork (leaf 0x1622b448831) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744d895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd85a9248)) (.fork (leaf 0x1a233464851) (leaf 0x13ee76282))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 58 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 104 [102, 100, 40] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15a6ad292)) (leaf 0x1d239c64869)) (.fork (leaf 0xda1ac3284d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb155b2b4)) (.fork (leaf 0x1d62ec578ab) (leaf 0x11be3026e)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18c7112ae)) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae27c4c897) (leaf 0x131832))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd159b244)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1706d929e)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11e88c)) (.fork (leaf 0x1ea2e45a895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdedb624c)) (.fork (leaf 0x1b235c6a859) (leaf 0x146685508))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 48 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 62 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 54 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 108 [107, 106, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1546a128e)) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x15e2b4558a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x185703604)) (leaf 0x5a034)) (.fork (leaf 0x340580a012223846010) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcd593242)) (.fork (leaf 0x1822fc5d89f) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1696cb594)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11d80a)) (.fork (leaf 0x1e62d4598a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1422741081d)) (.fork (leaf 0x17e2844f81f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb035e)) (.fork (leaf 0x1b635c69893) (leaf 0x142e7e4fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 46 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 60 7 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 52 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 4 (by decide))⟩,⟨(up h 105 [107, 109, 73] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15eeb656a)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xde19c2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb5563234)) (.fork (leaf 0x17e2bc4782f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2bf)) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd4da2246)) (.fork (leaf 0x1d232463889) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1776e75cc)) (leaf 0x1ee39c6b877)) (.fork (leaf 0x19623c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x11f88e)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f899) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xea19431845) (leaf 0xe0dba372)) (.fork (leaf 0x1ba36c6689d) (leaf 0x149e8c516))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 49 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(start h 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 100 [99, 116, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 56 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 110 [109, 102, 78] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14785e)) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x181efc2a8)) (leaf 0x7)) (.fork (leaf 0x15e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xcb58f240)) (.fork (leaf 0x17a2d45689d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x165ec4586)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021e43a859) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbc5712e0)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12581a)) (.fork (leaf 0x1e635c6a8d3) (leaf 0x141e7c284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 59 7 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 51 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 105 [106, 107, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15deb4294)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1da1b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb355f2bc)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x11de34270)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2b7)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd2d9e33a)) (.fork (leaf 0x1aa33462845) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x173ee02a0)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc3d802fe)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xdfdb836e)) (.fork (leaf 0x1f23646b859) (leaf 0x148e8a512))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 49 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(start h 3 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 5 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 108 [107, 124, 44] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1576a7290)) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1d21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1378be)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x188f0a2ac)) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xcf597242)) (.fork (leaf 0x17e2ec5789f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x16ced229c)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x12622c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc05792f0)) (.fork (leaf 0x1e62dc59893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdcdb2362)) (.fork (leaf 0x3d06e0d51a43104a054) (leaf 0x145683504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 47 6 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 61 7 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 53 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 6 (by decide))⟩,⟨(low h 106 [105, 110, 98, 122, 74, 42] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x161ebc576)) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11b806)) (.fork (leaf 0x1622bc56891) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd65a5348)) (.fork (leaf 0x1d636c6588b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17aeee2a4)) (leaf 0x1f63cc758db)) (.fork (leaf 0x19a2744688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc758730c)) (.fork (leaf 0x1722d454839) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023c440871)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe2dbe37a)) (.fork (leaf 0x1fa3746689d) (leaf 0x14ce92522))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 50 6 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 101 [109, 117, 69] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 57 7 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩,⟨(up h 110 [102, 126, 78] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15069928c)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2bc538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1548f8)) (leaf 0x5)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xca58d240)) (.fork (leaf 0x17a2ec5689d) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1656c3584)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba56d236)) (.fork (leaf 0x16e2d4598a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd95ab248)) (.fork (leaf 0x1e234466851) (leaf 0x1428d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 45 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 59 1 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 51 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 104 [102, 120, 40] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15b6af292)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1b43284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb255d2b8)) (.fork (leaf 0x1d62ec558a3) (leaf 0x138840)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2b3)) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4b893) (leaf 0x105603262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd1d9c336)) (.fork (leaf 0x2023045f8a1) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1508f0)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15224444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc357f23c)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x110619430))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdf5b736c)) (.fork (leaf 0x1c23646b859) (leaf 0x1448d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 48 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(start h 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 5 4 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 108 [107, 112, 44] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1488e0)) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d21e434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1568fc)) (leaf 0x6604c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xce595242)) (.fork (leaf 0x1822fc5789f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x14e8ec)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbf57723a)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdc5b1360)) (.fork (leaf 0x1e635c69893) (leaf 0x144e82286))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 61 1 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 105 [107, 121, 73] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1616bb296)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1de1bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb6565234)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x12222408809)) (.fork (leaf 0x13e2744d81b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd5da4246)) (.fork (leaf 0x1d636c668cb) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1528f4)) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc6d8623e)) (.fork (leaf 0x1722dc5a899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844f891) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe25bd24e)) (.fork (leaf 0x1ba3546689d) (leaf 0x14c69128a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 50 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 110 [106, 102, 78] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15369f28e)) (leaf 0x1d639c71863)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce2bc53827) (leaf 0x11762726c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x184f022aa)) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x121812)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x168eca29a)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbd5732e4)) (.fork (leaf 0x1762d4598a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdb5af24a)) (.fork (leaf 0x1e636c6a8d3) (leaf 0x14267d4f8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 46 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 60 6 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 52 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 105 [106, 109, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15e6b5568)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4561234)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x11ee36270)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2bb)) (leaf 0x11620c05803)) (.fork (leaf 0x13e2744d893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123896)) (.fork (leaf 0x1ce35c638c3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x176ee62a2)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x11e23445883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc4d82302)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f89d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xe05b9370)) (.fork (leaf 0x1b634c6585b) (leaf 0x14968b514))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 49 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(start h 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 56 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 5 7 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 109 [105, 101, 45] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x149862)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d61b435863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1d62b45588b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1578fe)) (leaf 0x72064)) (.fork (leaf 0x16a2744a815) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x122894)) (.fork (leaf 0x17e2dc5789f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14f8ee)) (leaf 0x1ea3545a875)) (.fork (leaf 0x18622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc157b2f4)) (.fork (leaf 0x1722d4598a5) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134838))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdd5b3364)) (.fork (leaf 0x3d86f0d81ae3184b056) (leaf 0x145e84506))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 62 1 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 7 (by decide))⟩,⟨(low h 107 [108, 111, 99, 123, 75, 43] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1626bd578)) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb8569236)) (.fork (leaf 0x1622bc54831) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x124898)) (.fork (leaf 0x1ba3346584d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1538f6)) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc8589310)) (.fork (leaf 0x17e2ec5983b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x114621440))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c)) (.fork (leaf 0x1c237c6b89f) (leaf 0x14d693524))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 50 7 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(up h 102 [101, 110, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩,⟨(up h 111 [112, 107, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x28944ab85b692f325e4515890512e528ae51285b49453040424a4a27811e036c06a4a258b5a24ec2d748d58922033446a80d0925324a448d4a23924a05ac0a381409443210410a8842943f0ac413c8276943b0abc15889189437090424f4a198942119c2048446942f0cb424748d985d62472472c49702fe232424f820703fe239446c891a942b0834107891a94270f0c1e4891c94230f6c24d4a0f886e10ec24f815102ed28361158439092d282e04389c69413127c10780870409281e36f810d0dc1281615a83f093a721d443b89d308b6126a501c3ed07d22472500c3b5082a10a24ffc4db01a527f64e5844693f71034205891893f31a4c35449f7842e12aa4fac491139213744d649ef878227ba4f9c8651266219a4f8c8411086108c212891c93df0bbc20349ed8f8a1f424f5c8151262205a4f3c88113cd27a61b88494926b24d444549e7926a22224ebc9d709352796202849c93c70c4c18489b493c3118c23084ac93bf0b9428282e693bb055424f49db863a11f421649d9855e0a5a4ebc1af09e606c24eac8410422210a4e9c875048e21da49ac885126a221a4e8c3d712c1272e1eb89ca939f11dc24249cd86b60d6448c490f921e24624e5c3d51231272606b8490938f080c2798204938b12741f0851b07bd270e36f81070dc1270612a8441137f094412b84a1081210b24dec18d093126ee09b811e9373123c1408437065526de24f81ff040e2364106891a936b248c1a982ff05f526ce22c84489363248c17f831b05f526be24e83af07b926b6068849093570e241c684ac9353116422e81ac934f10442098918934b0c2420982fa9347069c0d189169343063c0ca891a933f229445a496792ce1d024cec9670e7d266e4b3873c9333259c39d499792ce1ce24a6c94d0ca926564a68652932725343284991929a193a4c7c94d0c99252e4a58646931b252c322498b9296190a4c4c94b0c81261e4a5863e927b24f43144985927a189a4c1c93d0c49260649e862292ff24f4310497d92ba18624bdc9490b8d25e64a485c492ef25242e14975929217024b9c9550b49253e4a7859492e3253c2c9495192a2161a4a2c9510b09240e2bb8903128a15a24b7c9030ac925b60a9849e92d70bdc17c84ac92d31d4c3aa83b10939259e39a89250e6d259631583010c59258e066849092c3105420b89189193125c0bb88c902fd24162ce859f12830a7c249493b855a127249ec61d1246187a4a5c63b0c7a251e187849101320c4424a49438c561364316493f8cae196405880b9091e0c64248494d8c9224ac325495b8c16182426985e092bf01e42fa495d92ba18142fa895312ba255c4a4860512be16dc2e385d912ba25244aa860512be181c2f685ef0bc217542e2895b0b69254e2e584cf0b99257e2fa85ad099616ba4aec95d12be25242e489570b76254c2d5894f0b36253449f8943128e252c49e893b116622c4295493b927614e249ec93d0a8d252e4a58550928f251c2af4943928615ba49fc93f0afd25364a6858c92bf25244ab8955129e25442ee85df0b9a171c2db85b90b5e169c2ca858712be25144a085670ad2158c2ab89050aa9257e2bb82d50ae525764a4895712aa17c42f985e112b217642e385b912b716942ce84c90b3d25662f085cb099a1732481c9030aa6247c2aa49039282155a4a4c5bd125216fa4abc95512a616a24aac95512ae25244a289410af215ec2b985670ad2158c2ab89030aa9255e4a8858892ab253c2cb495392a625444a6858a92a7253c2cc49518b02249c2c1494f8b1e24842c8494d927e25242be493f928624fc2b64943928e250c2ae49479296251c2a7494b9296253445888af0a51253649d8536929724f42a24949927e25142b5493f928624fc2ad4943928e250c2a64947928e252445788ad0a4d252649d8534928f24f42a14945927e25042ac493f928624fc2a549439286251445688ab0a49251649d8532928724f42a04941927e15244a089431152229c2904943927614ba4a0c93d0a7924fe49f8941115622a42914941927614c249fc53f127b122c29d493b890e14b249cc0090a02002a49bc00909fe002a49ac00909fa002a499c00909f6002a498c00909f2002a497c00909da002a496c005097a001a495c0050976001a494c0050972001a493c005096e001a492c001096a000a491c0010966000a490c0010962000a48fc001095e000a48ec48d091212a248dc48b090e129a48cc489091a129248bc4870916128a48ac3b3000d244e1d4800292230e9c005490f852a000a486c291000d242e1478006921309d4001490784e6000a482c2710005240e13780029203001c136800491ff001c135800491fb001c134800491f7001c133800491f3001c132800491ef000c131800091eb000c130800091e7000c12f800091e3000c12e800091df000c12d800091db096400448eb84960022474c1e50011239e0f1800891cb058400248e382be0012470c15d0009237e09f800091bb028c00248db8142001246cc09f0009235e04e800491ab026c00248d380b60012468c0590009233e02b8004919b011c00248cb808a0012464c0430009231e002801d000d2316002801b000d230e0028019000d23060028017000d22fe0028015000d22f60008013000522ee0008011000522e6000800f000522de000800d0005) (q (ReplayFast.packedGroup 6 0x19ac33f4a2f945e28f43d64a2f945e25a43cc4a2f945e2ae44c989970e9528be517878495732ae44cc8abb0e212ae655b8ab90df52ade4e78ab70dcd273e4b789cf0da125be4b78a350d7525be4bf896f0d5525fe4c3897f0d29261e49f89870d0124fe4c7893f0cd927be1fa893113dd24864908065009e03dc0244a41867e03c452049d987ae0a644908355055227624c6c98d12ed28964c685f9144a286c308498f931a263c4b985fa93e727cc4e94abd93e62af2516ca2d15792b9e41f884a95cb20f44254ae3907e2122570c83d10912b7e413883295bb209c4184adb8ffa25c256cc7e30fe52b5e3f087f295ab1f8c3f84ad38fc21fc2568c7c50fa52b3e3d187b6959b1e943dc4acb93021e3a4b3c70512cd2b263838966958f1b743784ac58db61bc2561c6dd0de5261635886c4946f28dc3504983946e1a7a4bbc5f9131d26364c689770ba526362e785e6933f22344cf4995911a2242560cac10d1125465608686946f2b0451b868a932326443374ac1958225444ca898d1306261431b4ac1932219ca55fc9910ce1267e447899e926b220c49a49d390e6274a55ec87113a5294e4378a5293e7214c4f94a2d90a227ca4a2c84f128925c64048970920b201c48249eb900a27ac516880e93d727ac40c4a3d8f2a25a6517878093031d444c049898e9e26224c5c74d131528c63a48992945f265c5178a310e8e25a43ab4a3194621d92517ca2f0ee5259e38b8966933b1c544ce499b8e26266a519c70f1331265e55d899714661c3451e871c946728cc3954abb8dee2ae63718ab78d9a273e35b8a358d4e25be348897f8cfa261e49f8668931f183c512493f943624fc4c789870c5e18344bf493f927e196a50dc5f712e7173c2f149758ac625d2515c56112e9267e4cf8a2b12e6226a515ca2b1145267e4cf8a1b12e6226250dca2b114127ce4f988631436216a4f9c9f310d525164a28861143621624a2c9f310d125c64b88a2d102525c64f5881c920b24145168810920b27ac40d4981930224144b4875e920b28c43b64981945e1dea4c4c989130225a43ae498194621daa4c4ca2f0ef1262e4c5898912d21d6a4c4ca310ed1262e51787769327264c4c589690eb1262e5188766932728bc3ba496792ce264c51e8724932728cc399499d933a264c51e8722932728cc398499b9336264c51e8720932728cc39749999332264c51e871e932728cc39649919322264c4c186331315264649f865e944b28944c88989130218c2512c93f0cb925d64ba8a25120a25c44a2896f1469287e49181e9010a020248fc91f143d282e24f820f141524e649c89ce956b24844ec49bf84aa26fa4d2c923134924ce11689330426066c11c4ab39256083c04780db010e02924e3c9c7093d278e20989e295630cd42484aaf86de1252556c36b09292aae1b6849495530da424a4aa7835a126a552c3df09392a8e49281409543249c1494a9f9246020254ec1ab09352a6e0d7849a953306cc24d4a978362126a54ac92100912a4e0bb84969523247c00f4a8f81a61242546c175092d2a2e49681629513081c24f4a8783fa127a542c201093d2a0e102849e9503033c2484a7f8196123a53ec0c5091d29ee063848e94f303242474a7792460bea53ac92f027929ce081849494e305fc24b4a6f82fa125a536c179092d29ae195848e926f24dc2414a6988961282533c44f0941299649c848494c7111c2504a6186ca124a51cc4510941297e22684a092a71124250494f92420a5a528c031005e125c143848e9307260c52886130c120bc43054a5194a2253c2fa8953129e17d45288a5f1472179c2e78975144a24144b88945146a25bc2b084c30ac5254e2f085e512a628e252fc5cb00c6173252ec7e514061f9a52dc0c3091d2966346833d0d1d295e2208a55885a14642134a35946a15d24a7c94f0bf9274e4e9887a94a7274c43c4a51929e17fa482c9050b41289651285b0949f10f42164a4d82ce1262525c85d0886217a524c7a7032e1ea2523c6df06f21b82522c7e507c61f9a521c9a303a2071a520c34101e6247451fc92d123528f638d89550e3128ee37686ef0dbe1b8436984eb0d95240e1b3849492fb05ec24b495f892e05fc260817a92b30354248494988ae1154256495786360c7c48c4955826a0e8c24a495d83be078415582de92f306f41f1849a92f70c9c1948918927b247c13b494b864a0c8448c494d892a0c141ba836a92871e9c0d087a8946f28dc4a1894d1296261431c893d12f625e44ae895512ae252430c86090c36172c4ac895f0b9a182c161859e92bf16942dc895f0b9a182c16885ae92bf171c2da85c50bb617b44af860092f325e42ea897d12b617a24bdc97d12b625ec2f6860312ba186a4a1c93f0cc528de33b8675146e19944a18666946f261431a898d132a254649f8660930b26144a8894f0c0628dc4bd85ee92a3185c4a785fd0bea185430584d50c11253e51b85eb0bd2256451cc9770ba128de4bb89790bad25de4bb8a371472253c4a88a35120528e648285a2946f28942d94a35893228d42b9828d0ae128d62488573008215c2519c727125e1ca2518c761125a1d8a517c4990ede05cc3b84a2d901627944064a1b893e2154506885693a7127c4e98877143621d24e9c9d3094125ce44a8937112d28ae44e8939113d25ee4bc85db12f6) (ReplayFast.packedGroup 6 0x2f2615d82bf12312f1e07080dd09552f16217850f084d232624b81cd02a223225e1c6671572123c34b8699165219e451e4bc192aa04bc5554bbf88fa25ec1cc8bbd85660e024d7c49d07aa26ba5ddc3d9093926060e984aa958709e41664ac7958e2b0c36f86e10dae1b2c27586c8931717d45ab898c96df1e9c3d48a49078e125a5a6cb4d16dd25c64b88b6e95bb25c456e499b9336262a4a8c9510d352596560869c96df2dbc4b2496d96de20ba4c4c98912da26043c84bb993121e325dbc9890f1524163fd8904976b110411b849097670e442494b6185662d8259fc16f03462cfa49cc44512712df65758b7c921b01744864bb183ce2cfa5b3c3b916cd23c647b88f0929f0f4c4a74b7784362dda580cb01092d2ae655f8ab894bf297c2504aa9955212525d7c46714712eb6113822509552eae3fc8904975300f45484b4589420f2c22c834b16892e9e035807696cf0a2c5b34ba5832629c25d1cb5114e12e8652f84a0973f23c448c4b9d84a212825a3c071152923c647a88f1068e2d1a5cdcb4d15b92e664c3897f13f22ca433c4b95972a1274522849a95b72b6c146849093d71fa45b8cb710fee27aa5cbc68d01de1a3a5cac7e503861f9a588c7dd162224125c9c7a90f4e067c24c4b91895608bc07089ac971f20dc414882a971b073424d4b8b9556142c5564aeb95d6124a5c4c0ad015e245a5c3c4411296109a5c2c1730931238e471891a970712543648a4714db1b4c3744b55891e0a045aa4a27944e124249cc3a5127127de50389c309552cee0a28165167528ee3778a3b0d921b4a510c841108628844fb4b638dbe2d8c370497d892e25f42778a6c921f243c180848e96ef086448d842316ed2df622c8b7c97031fb442287f9107224145bfcb6f10592df624d8b7d02a2127a5bec49b03ae2a625bdc39912052de61a8845908a52dde493891c96eb04ec4b1490f8112127a484c9091226243a4a7c2bd129d2d3e5a780fb09292ac6248839715612dce346868f01e203cc48d48d985d223624d4c9a902a2127a56fc2e30a120b9a516c497029629c2583c39b160d2b6e020849893230fd41fd84ac92eb25d433d8491091e199c59489910d061a5a5a6cb4d15b527ae5a689ea957f25d455f4a3392da28ca4c5c96d131526264b68988959725b4565495192ea254249fc975132127764ee8975127d2b064ba8ac0933325d44ee8998939f25d44ee89ce945f27744ba896d145e1efa4b4c9dd12ea25a255bc9dd12ea2adc37c497f92ea27744bf498792ea27744c3498f92ea27744c7498d92ea27744c6496f92ea27744b786d4930b260c4c24a4b949628b24f9ca4b13e52af65258abc928b292c4a2496592ca2b7a56ec96515b924165a6890492e32d343ff897096e325944114b6f92ca20925b6c3fb126d2d861c28b6096d702cc05a891696d3134408f4b6785620c9449e4b6594761acc35e4b6386fa0dec48e4b6187360c8c1c04b5f892e06540148a6e96bb05ac0b6891696b712841ab846b14c5275e24d81d113ad2d6630582f10c112d5e2e582b70b992d561c58a6a96a727744ba898713f225fc52c867a96a306440c984aa946f0d2c1a8849501f604bc08f4b4994921e6c3be8786969724d452989e716952aa6554851512052d3e1a68492930725d44c18b4f0cf228ac5a48a36969f254451b4a2b965219924b2c81f081e20824bac49f0c5618b44ba8965092525d6044848e93bb27744ba82831455277624789dd12ea0a1451549dd892e28ac019897492db25b44ee849a969b200c59c88009697224c4cf4b4993222b0248ac91508412d1e48c89fb061626c2486c03b00422a42485c90b121a0b825a2c4a108d6297a54bc941053a2a5a584c2eb04fe2c2428382c696870bb417784ac956b0a9c55a4b41941a127a59fc14916752cf6248803d092208cc04b80b512c52cee0ad8aa296732ce41fe81d9092d2ce61fc849a966f00945484915922a107a59ac2f505e612b2599c19d1235248602a89209627014c5894ab186722ac2598c845108e275441a8836944b1a34076868e92b7296433d8a3c931b26344ad8a24965f1ebc596c7870f352cae24780a7164d2ca634680e30d1d2c9e247891b15de009c53f4b258d1a0d043474b238d6a1af2590c43708512c7e0b8816f122d2c7607a80f7122d27763a189dd0e892c6e0a4891692db1d0c4b687449633049c09184aa94bf297c28f8a68955f12541ba8aae962f1f3458ac7dd0fd92c4e0258a9496231fb43fc4af7807a2bda4bcc97912352c3e1bb891c961b04e42554b0b8d7a1b4a584c27f05d60b2a4a7c2a9129d2bae22f8aeb093527a64f48494955f0c145574b0787060c541c04afb847e2bea53fc48f14fa135c53f4b0580fe01f4255493d84f624f2581c1e903ce245a580ca6d09e229ba57fc383063a0e024f4c2a106ee27a42868aaa95fb08f457d49ff892227fc4d64afb95d6254a57cc14515452bde010806901522a4257ac497004a2bb2579c14915452bc60498a9e95df036c06f891a95db125c0a8822915252bae123849e92db25b41d5849695d3065c24b49d38f921f6a4b9c7c90fad286e3d587be92ef1e0c3cb4a318f061e72519ca33146128d637286f895771b9437f499992de1b3a4cbc6b90d9d264e35c86d492ff25fc354493f927e1a1255cc66b0d0925a649f867e947b))) (q (ReplayFast.packedGroup 6 0x2862502c3f307a22812638c24d049e12aa637c1a517a1318e4aa8c62988f0e646234aff85822bfa636c9ed15a531ae5e38958961b04b45864bbd870e2ef2634c0e71235319e07284aa98cb04145a84c63928e0cc44b14c6192b6317e5158c2c94eb023c06c4b05960a29d24adcab9185a256c54949938d661af44c9849298bb094c23e84a098b71ba44ce4aaf92f62aba5bdc49508e22dea62cc8c1117e230c5934ba38f662e8a4cfcbff148e124a5c1c6bd1705243624c879314922432508c3f714213046608899e91d700b447549058fd2241262bcbb90f3d2c5e3d98b1693cf1fac4824993932630ea48ac30d12292c9659289e698ab2e0c5604c53931a28f2628c7b31695313e3ea8972988331043e54c4d868a2f7a625c77d12592b463ef87ec97b711bc532492d9462305c3c98976964b1b2c24a8b25125a2f6a474c4970396071c4748a6e9313125c0b38185038a29ba614cc290d192f9e206834f17cd2b26564898892cf259c4c44acb95922b2a4cac96715953046608899497472e8c5684a3397461f3a5a5cba30f9925464a88b4a92cb25945a5499d8e062672549c699152525f64be849697b30b045ec4afd881e2bf255ac29915692f4e5068bd2967f079c59f4c43988628ca5bdc30b092a0aac5bd4aa382ae2a8a548c16d15212ade55b8a329893059c27b8c02952302a45484935926a2102623c3450701233e51488cf14e52aee3748aba987730ec5f84c458faa1f624fcc9f91325310e3598ab6940b11ec1db8401140929ee24a847105560e7c1868aa8962f2e8c58b8baa94f329e425f8a7a92eb25d45494bc397862a4a60bc7b1182d304e2478125015a304a620c787121930ee61d86e891d707540c048ed91da23ac2554a6d839a071a5b6c47508660e3c5b6492d93f224b45368b729513127c54484d7150930fe016822903aa2d740c04aaf93f629524f4c9e9155e247261ec25704a2254c22c84a09877291c3654a35946a28ca494c841108627c410d8219125130e60158a8c96af1b7c370810916ad2c9636586e917b62c945b14c378dbe1b840858109134129f606e8a7c986b25b441c4a35984228d2619c77f092e12643c98a49181d2c9659289f8984b199c24784910cf62ca4612490d8f36309a52dc48f005a296a4c5c98b17e624342f04c3192962952617c7011339233646688e2985b1a5c5494c2b8452127a516c18f145930a6520868e984f1ebc60b4c25947a27e249ac9351085308e4fc86be984327e44cb4c1f8f4e1ea45b783c5095930763c4879a98371ebc60b87ca95831bf456049998bc217d45ac8998983324d45434a6f94de125a4c0c49702ce2602597cb2f182d29be53884c514dd24d610c821b123529f60948a7c97cf0bf41818be6943729243be4b79881211f42338b78981f25dc60749b388f626ca603c6df180e1b82583c47d160d29de1838a76942f123c19d827d142d2e665698b9a965f1e4c24c84970efe29245974b57980e246a532c40314c9279e36f86e89673302c59c82c8956b0d2455a4a5394a6279a602cc0516ae2e625a9cc0516ae2d4a607cc0f14352b466078ad093db303c4f649dd96ae27724cccb57180a26624e7cb57180a273a4b4cb5712d12ade5ab8c05156d25fe5ab8c0512fd26365ab898c93f330144fc496f980a2d5c4b74985980a26124c1cc0513061ac43634c11982224d24f3cc1113cd305e60787c0969730143574a93980a1ab25d1cc0f0f8526064c08ba2961f0dd45874b3996722a4a548c02515212a7e0458a9e945f30146078b570f2628ba55ecc11157a2d2a497c92f0955295e2048a5695772aec5604c13891e00b46094c15941a10a2609c48f010a296e1148a5a95ff0e641a28afe951b125c1148a8c9823127443e847310fd303e3dd8c0f0f7612741e687bc981f126c0d487bc94771b6451d4c0d894211f42048a6693b710dc4ed4c0b8592140c1664c098942299c49b89e0980f0de40858494980b1a8c5a786a496cb125436586d716c92f8e3f48be2931f2d5c4c58c030bc2263a601c1d517e925f6015819512f928e612b8251147130065bf883897ff28d45194bfd850600cc2474bfb82a229c25fcc6df02121b825fbc06b014e049451b4a6d82161acc37086bd14d92fd60ef8061038d2e365dd83d107962e340e3498796ae17d45ac898697e72d5c4c74bf18d7e1b4c5ed4bef976e1e7a5f6c3b5077224624c7cb59131d2fae4f289c5055612725f4c4d1038d2f9e1938a769303072c4c04be595821ba437e4be396e220aa5f0cbe114c5266e24f8087041e2a1a468caa711a22a62508c49b053a284250fc095143d2b06560899a94672b04519499d95822672564cac11591259e5608966945f2b045174a11893611645084be18a2e28e2548c06d00722a42534c4a108b20f2c53449b389420f3c4d94bdf85660e141c04b238dda28ec5238b2297bb1a341a1868e97b71bac359899696670e7c186837296ef2104421842516ed250e3d387a912862cca487c90f09252f6623f8b0786a22c1a5ebc35306aa24625eac7a714261ea25e9cbb5043a10b25e8c4a11776298a5e7caeb047e299a506ca0d093d2b063858bb30e1125964b28ac1179a1a0a560cac10d352f36346868f0cf6139433c4b7790822ddc4214bb5976a126249ec2b912792f2e249835108b20a74487838514c1) (q (ReplayFast.packedGroup 6 0xd440b3898f1776247c6268ab517b12bfe612831d094211f46264bd9882a25ea624c93f12ca31242fa898d12b633343618acb0d662c8a5eec94f199e24fc4b2898309261acc3608ac715962c8c12884a117ba2f6433d8683185a28fc6478aff198a1bb251fc4950d92291c6504bdd894232144ba4c8f980e323c5ee8a3e95ff120457f49b3829a257a4a7cccf127e259437a88df1329333e24c8167199d237e4c18ac70d661b02662c6cb0dad33364c186c3158d333e6678abf12ca260c6668cc511be333c6308c85092533363618ac715961acc5914b5b93962d6a48fc47d17a211ac24e48df84a21282662cccf157e25944c186f5132a2b1c35986c0999f094466784a1056a33144c685f500be199409286670926237c18b891f160e1bd44ca8ccd12a219e451b849d129e28144d98cc7093d237e24984a1199e33144c685f500be19940928491146e31cc24e4ccf893233144c685f500be1994092898f1892095c2508bbb199e12442498a371377286424e4ccf893226342fa898f1892331433281250926128424c81df00be333c64286f5132a33344a88679007e26ec359898511be291c56286c9163a068c4c5849c91bf12543658b1d158a237c61b89bc999b260c6668ac6998b1994053867912a2260c08d86f5132a2b1c35986c093172d1424d491f85160eec48f4ccf82d2333c49f8abf0cca02bc4c54ccf916e05a46678ba90cf22b2c662868319a202bc4c58c750d861acc5914cd1916e05a466789951752124437a8acb198a123c65d83150d862c8c5b286b504ae3132667ccc5130605a445b8ac70d86333c6688169199e33144c18ac70d8622e445b8af719762e246614cd1891e2ea465d4ccf917222dc49f8abf0cca2e244c54cc592ca254449f8cc50cf1333635986c0956f1b2424a8983158a2b1c52386b50d81267e1e5849c985330a462149cf939e267a63dc49112aa251c63d4b219642125a4cfc99f156d332e5d6895e9993126c0eb8aa702a2127a535c431149d2d1e0268053034e03dc5a34c79892208cc04b8b75027600fc63c4a5194a200b453549b3894225844d949779652124260bcc170f2625da663cc9b09352dd6248803f04662dd2662caf70cc9330e247898b1785280e501849c998306ec0da8bc6943f2c7450f89169217242c1448336997f2e141f781c692c731e44b14a1b8f2612645668acf14362eda65ec0a7137532ee248867914b232ca52fcb23185d32ae24880a719552746575893d13a2297a4d9c9b3094132e66558490925724ac4bc4b6396c61f9265bc6cb0da52b3656687930f3d28f65f98a3c996b025c6544a7983f207ec53c4b758922025c5ba4b25964a2b02659c683185932c642081ed093d31de58f8c76952b013c54a4caf825604cc2554cad847e1284249834b08123272550c33b1541328636b86ec91b323646504a2985c60b9c49d8a289957023406d8958989f313c2504ca1870a3282497c7e50fce06e44978c68995332a42484b0f923a2c3c1528372995308cc4b14ca793462cea652c7e503721f9a60ac40f043e3052651cbed08512996236839d087e29925b1cc690fcd2fc62498bf1189a1b2a51fcbf9147e2d8a650c29b1815322e07484aa97f7125c0a88a7117f6322a64fca0d044610b264ecaeb047e254a64dc49703ae00b45764c099292302254ec49b048606fc54e4b3997fa2ce264cc18711a9269e5dd81a5093a27644d38c4e929f0a644a74aa382862a8a54fc083153d2906347868d0dbe1b84603837d1481272660389c8992f243c17f8a5a9393291c5b18495124e2fe448d4ba980ce008c5d449598922256426389c8992b0c5c20484410859324e18b89c09707124c3598b8294bb29744938978927b2bac11d8a66989f119c5d7851714c52dc65b88c4f0fd52a2624f891b142a2a22481c947012e240a5fec2cd18162ff424b4b55891e021c06d8a78980b12844e58a1896a72d4c602848e92df0a041c382ce92a325443468965127e199c33284e30d1d2efe1ab8bbe975322e45d4497f92fe25ba642c351190923de47b8b5491df23bc49e4a119422126a626c39918992de61e58b7892a71284533851b12a52e2e5c5849495ef05c457b4b6d88ae2db25edc3a117b525e64bc87e498eb31d4630495b92b62f0a648c497039a2bd25d7cbaf094127f647988f70942119c4fe4c8f918622fc5b94c8d918e23145b94a2992aa0e645144c8b941a30ea644caef14f1232e24880351392232c03d4c87892e00ac0ca8b00925724ac52e49ef87ca0ffc4f74c8588fa2d82641c25510993206071895896ab123c4ab843716a931fe0e781c9178d2a260a78a8892f31f9c5ca897896ab0bfc5aa4c7d893607440278aa696132c2448e493d877225ec49e4c3b987610aa63dcc6318f3137c5404c7783a22fd2630cc6117852ba646888cd15312fee24b822317f52c8618e8b20942723e447d8a1315d131d66168a59178531a61f383eb095930e624b81951871289652287c6936f127c48d814d136d25be4b78ac091cb23444724c3b8a3a10a25d4cb6b175131ae24880a718d5318655f84910cf61a0c6304b238d7a2d9436c8b2292df2fcc55f8683185a1afc4b78c3b092529f653e848e957b251455e4ab78d962ada53cca79091d2af662e8abc96e71a343478b73091e29642488a2518d131ce250847b07a2) (ReplayFast.packedGroup 6 0x2b6c24a8167177a08a450c846716f22eec606849b15d607340a8897d11a228b448d811d011a2e344c48962977b127412884a1177a0ccc33d88df09322b6c1288495199e1a0c4e68955133a046c65a4bbd96f2126a4cec497093a128423e849f02a2073433d88df0cca314c247831d0932059c3c98a491306329c563877f199e2d945658acf105221b43ea8835143231cc233840916f22eec64187f5181a32743e3899d1532234422b89ed177a2fbc62887dd15b22e6c12a811d14d62e344f2839d07260b646348b63138a1fb45d58b7f10722b9c55e8845108624d420c8c9f11912fe60b58af891c723244718a6e933b1acc35e4bdd8d961b4c5ee899c9693315c5a44c618fca07043f34c8f97ca323c56048f78d9623dc24a4bcd8f0e2f32645c7e50fce24ac0e081b919152a6e6118a9a92cf06f45b948df85ba17d25e6c8ef179923de3598b0b11ed2ef636586d3092a316c4ce8c8f17bb1acc61048f79582323c5f24b8195c231445c04b4b82ce12624cfc99f08a532de24986b306961af465b4b4998a22d245a54b818fba2e0455e4a9b8da62b0263fc15103012ab651f86b51645310e5ff8c8f188528c63c48a3098f72aac5c58c7b15592f565ea8497149212624a1c94309312f1e24d8bc718fe06dc54d49b7892e246c4d08acc99772fcc65d8666959b07545664bcd96961e4c3cd49179752245a4d9c497031e26ca549c14d14dd2c865c2816716412fce5f98c2d15262f3451e4a09941226da4b1c96309212b06359849317ca2b0452386cb18412b360148b0094bf0954500ca01092532062fa8b5912d127366168a2b13192806500825106360c7c2048257093a27864e58c4e929325244f08a66950b30845158b529403124c12b8437081210a41dc8a01150a12544e6849d11e209446024a8584ae102421b8c950922280421483b9093a0a0424c8a8509262f5c1c5812f04a2301447a89b505fe251c19780a719012a165da823108592d9650f8b6495072a0c2788a84931b26346168a93179a314a4bbcab91846199c52c89770cc926164c28a5e92b7265c50f8ac716ca256a4e8c23b13a1277666789dc96971ed45a54a338f6a28ca5dccbb9159923be5dc87a0976f2edc566499d8dd62672560c6eb158125464a886c0994f2544361498392a2260a4b2c9650d81287e4b286c2932f25944c14b5396a6265a55ccb530d7d2fce5f98ab8957f2fcc55f498d931a2ae25c4cb89143d22f645e8ca6945b28b424b4ba982d22ea25f0cbe10941299623c8a6491e723cc47748f591ea23da55bc255156d2bfe4ba867b12a2313457f4ab7956e19ec4a8849117ba1dfc5de834b06a21b2c46f86f512ce30bc57f897518c20e2c4c685f517f202e405389b906be1acc37086c119412ef655b867b12a22ef44ba8ccd1706293c23e8c25156e12445de848f152207545c1802d024a029c527847d070a253c24f8c1314fe296c06d890f1796126c4d1892102a230fc5748aeb14c2250454b8ba711a62332612c5f5189a263457f8c2515922fc44ce4bf980be25441a58aff0d96125451b86b3024a1b0433286d7127e1bb43418c8f1859253e626849497072adc33d8951177a25d43618ccd17062adc5de848f092202ac527894f064e0ca433d895112ea1b0c66686b316461af4564899d17f2123c092849115220e1423e849f1826296c5e5849b134605444c98ab5177e25844928afb13b52fe636586d30dd22fe46038b2713961272593c48f024a11f424f8a5b1796126c2478125152207540168c1314fe2c9c0a889a3124230fc48b8b5d11c22ba457e8af2970728fc5648b831339276e63e89169327272c24e494f956e2ef433d895112ea33342fa898d184a253c56489931339293e33d895112ea1b0c66686f512ce30bc3598b22977b2ef418f831b04ae293c4e5849c949f12741288a18977b2ef455b8bdd0efe293c5c283bd076e0ee424c825713b631844c78bbb134e28424edc6f5156e19ec4a88ccd0d86259c61786b31645293e12b8bdd0efe10dc61d4bbd97ba1dfc23e8bbd073a0e4c159838b086e10245278c3b13b60efc4b783b90812250414e829909362fb44d389b11992106c49e496f92de0bbc1288c0894bf2b1c52f4ab797ba1dfc55b843719252ade55b85f5131a2afc4b28bc3199a1b0c48f835108fa2d8248fc6f512ce30bc3598b2292b730bc4b34a5f94be259a55bcab717ba1dfc12a8257062e295a55bc667127e259464286f5156e2f743bf895b140a12724adc95b1786321437a8667127e2594247812500be2f743bf891f04aa2d9c1288125187a26ec24e846b12c20d2c12b811517c230c424f89cb0a22325c53b4c318942298c1ea8c30987b0d2c0988b67024a017c08f80af015a30f44b089d90939247e36588df12ce30bc48f8b6712ca2d3c07a86b30d821b5c3768a41185a1a0c33c8a91187a31244b0491f997a19e43418c2d14821bb436b86b30d812ade55b8967185e28fc35986c09377276424e495b990a1bd4333893f12ca33343618967185e1acc5914c3d949a12644c78bbb134630f424d4aff8d862d92624c9d90939333e4c68abe929f1b0c35f8a3a97bb124c24c8bdd129e333c49f896518922bfc24c8ccf129e2f746248c8509412bfe57f84a106a2059c4ad898f177631744dd4aff999a1b0c5658a3b16ca1afc57f84a108fa)))) (q (q (ReplayFast.packedGroup 6 0x1ac5fc8aa30306062c4af8b41044a270446a891b00a2234454e8c9d163228da48bc917163a2a7c08f8af11766048c48789471602257c5a08a50973f12842338be10796126c0e883d507ae255c5dd89a300d612541a588f1195a2e7c4a9845508ae126412a8a5f14d6125c61d816716fa300c53688e513ca10a44df82ab1212241c21f894d15be25ac59a8a03123a0eb45f54917922e1262620cc41158930ee0a8849e94eb0944250840904a2128424e8a75079611642338a3894eb127453a8251134712841e8847b0812313a53ac49f0cca24fc24c8a75092e237c035849b016602d44d18a6d03be17d44c68a1f021e045412b81db03ba27940b38a490fea1f1c3ea849d04a2128455b877f016e213427080b9091e1bd456681510d662c8c35e8c2f176e27b461d840908ce313c489879317de314459d88dd15d6090c64e8353196e2f5c484890716d6125c24d8151159a059c3e388b915462be441a8b5703062f944af8b2f03ee1f2c414884115892dae5b5804f152a2c4c4eb893b126a0b9c16f88291506125c24d8151159a09340b38a1512222d044d9895f138e26dc0c98b5118ca235c58249119222095c535849d085a10fc20e8aa507d60f9c63489ab058a24da541c835158a1f2c5978be51386332a46eca75092e126c0a880b904ae094425084091792059c05980b51346075c270848f163631f44728b6b13822a8c57c89b70316023454088d711ba2a0a59dc251093a125c24d815103ae1f1c3ea88df016e213437a849518aa32b45978829167623443e58835126a2b1261dc2510942125c24d8151016602d4035824d022a095c4d18a6d03ba059c0eb849d09c202e405b840918762fec5e48bc5168223940c98187030611041218cad1302288c24a8b6b16262682665cc37199526864d0808d01ca2a02571ca4b15c5319e5298c1094eb123c1288a5f09412e5e346868f172e2dcc0758a74946b272451a4a2b94562fca639c84d128930361ca83a1095929d60da81bb0955251e24d815103ae251a472c437168223924b9cbd512e5282624f822914113226644848e95df2bbc53a891a91bf127446f8351181a09446394b3b8936075c5538b3b009e2daa493c7d515892b7656a8ad115ba22fa571cae3182127ce4f98c10945728ac6594c8b9916249c6334983931a28ac4ee48df84a212825f1cbe311792aae3e58ac493e727cc4bdcae516fe275441a4b2b8f96294c3ec894513d62114461c82b1179319e3f287e712f207040dc8c66958b2b5c3ec8b9b158a22fe5708bab14963004608884515c72514529496d92da20ea5bfcb7f15c522f65bf883a935b1f7c3f74ad78fba2b5a562c7dd0fdd265e4cb8ac4958f265c5634a4b90da292a529c86d14a52e465c88490929325242504bc983122f224e8c25713a127fe4ff89ac980b144c60249e193c2128247bc8f7092522e645c88bc97f3068c5fc4a839506127a5d4c8b717512d265a4849895732fcc55c4c0d893e09442508c0d117e23044618499159a297c24781251655303612884a106a212742338c0d08aa115c5bc849b03a211f450c83d7081227f44bd8c83093e32745e88a65155621b4159812f190a2f7c33d839311be260c24c8255049e093408d811915fe046c12a849b03a2102423e8a5f1642125c5f48151199223445e4807519322c0257fc48f0cce25d457f8b2915ee326c65587d511e629544f08793176a10f44918b43129224c41ff8acb012e31e4635824914512b2e41a8b550efa2c6c48d8acb029e314c63e8c770be92c6e24d88d1168e2c6a5aac48f02ce2d52565cc230f8e1fd45658c5b0d6627e25e4c18517a6257a64ccc9913412dee24d840f160632740d38c7c959725e45654aab84a2128423e8351093a1254235839905562aac6068409143227f45bd836107ae25ec5e44c89829e32224eec9dd18592d56016822916aa29f44aa4c7f845231fa5e4cbc9188d255624d81d702a206044a3c9a116a2014454e49ad951e26b44a38955155129b60b38a6c959720a45658bb717de27b45cc8829093e250c49a8b809307260c56386b312a1317e55f868318be25a44e689ae98cb31944d048fd856623f446c4c8983ea07c4644490d8f1224325eacc0f11f323e447d8bd491ff23fc4808bd4951b22fc460894298bf317c5f94c9b892e00b40eb8151193613d45464adb8942119c5344ca789420bbc1768948977b27e45604c5d893a094446f8c5d09420d4450c83d707aa25ec5ef4c17982e1f2a46cc8ff11b132c64208cb1126a07ac4684a9b8d962a6a4e6cab91456308a566c49702ce06545664c5b97ba291c62d4bdd98462f724d7c6d3191d237e1bf88de980b0c9c6024a33984e28ca46fc8df04a2128246fc399093a237c23382db05b227644d7897a91bf237c66783330cf61a0c4e68b650d96125424e8bbd08fa2db43c984990faa260c6538ac712aa2b6c1ce82dd07260944502886d0fea095408d824d049e127c414884d196a20d4233840916f2297c606893d17a2295424d87c7091e199c22a8bb5087a2ca46558c53183e26b45b184ad1846037407089310da62f744fb8a211592286c4f68ad317362b8455e884510722dfc5d587ed0fba31445f78c570efa2aec0a881cd02ce08a44cc8ae911d52ef61cc8bbc92c325845ad4bbd8932094424e84a108fa127c24b833312aa) (q (ReplayFast.packedGroup 6 0x2ca424b825516da213412b88290fea1acc35e8c550f0e2f344bf87f510521bd43be85e1157e124433d8a2b143e2b1c4ca8a3f185e2edc4f686bd18aa2f344b98b9b0f0e2d6412884a1092a0d2c52386c9092e09545b6884d09a2095c24f89d5197a2ffc49687cb188a2eac5bf88f9149630445298945108a22f44158b710f26303a4bfc83514be23e43338a3d18422ffc49687cb124e21045718793181d22fe500848e9443288445f49f58faa291265ec4911652029c33d85e1150a308409b8cbd007e28f44fa80bf0ccd2b0659f8b8893bb277461186f5158225fc3328b2913f128964f58a2516e123f647e8b0893f31acc4fc4b258da62c9247ac48f11ea10dc6514c0b85a6302a5b8c9d316e1311662289ac92e71f5456b4905920a25cc4f34a8f8922037c01b8a8e950b17842fa8c811509298e1ae83d714c5231e46288c715dd2cde0538167007a01cc59b4a4590522b5c5cd8835093e29143e58b150fb22cc256ec329180923560ef8a6c994b1f943f38ca512f2070446a823517212b564148ad5173620d424f8add15a22f544944baf87962eba63fc19518fd2b8e3e38829093e249c42184250436297456a8b9b15a320a424f8ad113a62cc65d589eb180220ac5728b3115c5291641a8829093e1f943f38b95148a0fb45bb87c71555277e15189de956717845594c7f805631fa559c5f5156532062f08c8095672d64517497392e624aa5f1c7d917c532ee55f8cba94d312842358a6891bf127c46f8ab3025e305409280a716d2126457b8b1d124a03d407b8b1f04a212842048255109a093c12686b317ee095c59486f5093a1f544d1846715b6313c3fa8bd1127a126c3e3882907ae31dc5d88c9b03a217d441a8a011636333c3338c5916aa25944c689350efa261435e8b23185e2edc4f6879317de320c33d8cb918a6250c5de8c511881320e4a58a569567127c128849d134612545a2849b03a21fd43ea84a108d2102424c834b182a029c64d8ab3106a095c5338bd1179e115422b88291906297c126824f16aa1df453d805111a2275c0df8bc714f221044cb4a7b982a029c09282510942126424a849d168a126c64d89a308d2102412b8a5f18b224d4126824f16aa1df464188290696299c22b8455156620d43fa87d5132f1e4c24a8a470d92199c49f899711be1bd44ca849b19361f1c12884a108d20d2c53d8975143e28fc6178a1b17de27b447c8c51158a1f2c613879b0f0e315435986bc91f312543d387a911f223fc5b783c5181a27a2559c499182a094424a849d168a126c64d89a311be1fd43e387d5094211a4204834b148e1b240538b290dea08cc4ea8255109a095c5e88bcf1052297c126824f0cce2d5449f877d132e26545598b9500a229ec15589d70cf625d40df86b3143e1af45e38a3f18aa27fc6178bb90f0e2f3401f89ed15ae2c542fa8b9b1756314c5bf8c2114962ffc608892d16552ace053812518b22bdc24d8251094212541a58ab319122a22559c233092a029c559837905562e2c5e08a269913126c6448b7a933f11641a58469133d305612884a1182a116453a840f093a119c1e58a38982b127c60a8b850932126c128849d13460744250848f11be01ac53a840f04ae313c52f849718762d7c332893f17762fd42fa898d143e29245d48ab70efe32fc0ed824d049e320c3fa87d50f8e1bd465886b30f262c8c5678c2f13da2fbc6288ae1025e20a45be8b4f069632dc59784971386281c6654b2f97ca2cbc3e58ac5106a08241058b0314e6233c6328c7c96fb20a446f86f504a2199453a8257093212744d18c15170a126c0e884a1081e313c5dd8bf50bea123c52f8497175230ec5af8cb10f261f1c55b8a49159e27b43bf898d127e287c3598b23185e2fbc62886bd04aa09341278c830fea119c3ea8953127a2dec5be89a911a220d45cb8ac50f962cbc5de8c530cf6325403a8a0e98cb125c0f7824318ca29c2570c98d093a268c25086b30d7a320c3fa87c7093612543648a7b18aa0d2c33d8b7b1052314c41a8ae0982b126412b87c7093629d42078665127e123c12884a111be1bd424e87d51346313c1eb83d519061fd45dd895700d6074460a8221178a297c5c38bb5092e1dfc33d849f10521e4c55b8ba9149230ec0b38b8d119226cc5678a7117ea1acc0c38cb113da17d44b2898d18a62c8c35e8c2f17de31444f9812f15021acc35e849b177a23dc3468c8d195a2ba2540cb2f0f962b1441a82090416079c5818a81163a2e7c5a38a7311b626da4f9c49d0f8e126c25084950d9231541a58ae116f620d253aca75093d2f1612a8257178925b6415896d1662251452989f294eb0944250840914e928d65a3891a921b119449c4ae18faa2b5c24e8ac517361f2c570890d149630445298945108a30045d58b1516e71f943f38b95037a0fa45b98a3494eb237c035849d14ea09442508be1116e22ec12b8cc9091e094452f84a09993125c0ea8b9f092a04bc07b811f049e048c4d18c4f07962eec24d804f18762d2c66489d71486090c47388ed175a2e9424c4b9f89420d2c5a2846b12a62f4424d804f13512f8646f806b093a29d424782510942268c233825717c20f2c5dd83d707aa126c4ab81d1173e04bc24c8a5f049e093424b8c3b16962ea45368bc9122e076c5668497049e0944250846717c20f2c24d81d11776) (ReplayFast.packedGroup 6 0x1dfc5db8a2b14921f545698b9b1472127c0a88317149a07342208c9f14e2064424e824d04a2313c1e587c7049e324441a8b17180128f63328a3d15362cb45198b1517562dfc1288c4f14960f2c60887c717c6294a56bc25109412f8e60d8be315ad2e564f68c6d179a1f943f38b9512ce2a6a5c3cb87093a09444d14b87893a2e1c15b8a3914560734247849108820abc15889fb0932059c128824f049a095c2508a57189e278423383cb03522e34184832106a6076c615849f13a226944648c9102a223444878c1908412e1e51c8a2b039a1fd4333848f0dea178455f8cbb16ca30bc4ad84910cf21b2c24e8251049e093426882570942295c204877f189e2edc1e581a907aa0f5c3e38b87149a30ac65f89e5093e054447484990f26292446a8bef18a21f542fa89df13da2d6455c8b2d183631143ec8bab12e2324441a8c291869324651581cd02a229bc0c98c91092a2cfc5168b1d118a02444cd8a0b0486082465781f3048a3192657ccaf14e5277e17489de985327ac5b88b951852303a61acc3515ca292c6088a53171e31ca51cca3904a2128251cc49b093a102422c83cb08ce28e2600cc0116fe319e5258ad718cd321e6438c3715262d5a509c27d142531ce4238c7295af211463948ef8f1223ba525c84d14952e8e5d18ad693db27b456b4ad397462b4a611cc2314753186630892e918323044634a6394c612825d7cbaf094132466488496921b100c486493d84ae24f24e5c39f1776272c5f4828b12b932460b68c90945b08a40e68167167e28b463f8a3515ea2e22509c28914252cde0978167039a029c59b8aed163a03045b44983930632ea4eec4910cf62772515ca2b0931273e2478491165219ec5ac85f50cce1bd42f086b3139d28ae5158493117e2d3c4ca80f90942116424e83cb08ce2e824cac8bf09d2124c5158495168a1272515ca2b04aa124c45f849709d2095c24e8a578942102452b4a2b917e04643e385e1157e124433d8a2b143e2b1c3be86f5132a22fc50086b3164630bc5db89ed0d7a2acc08a8b7501ee03d401f84e90942095c08b811104aa213424d8b4f092e093412781df163e297c2478667165232ac51e8bbd0f0e2f344b9849d164a28643fa849f10522eec5cd8be903921f54522892d13862dd441a849101fa03fc465895912f2037458a8a2093871b2c6108bff1386281c5c84a01917e13a42508255092e280437a84910bc22afc33d8a2b143e2ab4617877d0f8e124c5948255092e22fc27484a114be199c51e8c2318aa2f343c38257169e12742048953092a11ac50287f5158e26545db89ed15660454088884d055632a463d8493092a291c364877d125a2ffc3598c2098f71f545224a019402123a654c491007e124c45f8b4f092e08cc6548c7b12060d8c1b082d71815281645f84e90942125c502849c956722fc27484a104aa125c55988bf150a1acc3e385e1157e124433d8a2b143e2b1c3be86f5132a2d642fa8c8112ee28ec6178bb713da13a4250825704aa213424d8493092e2ca45de8787179a28bc3fa8927145e1fd437a85e1157e124433d8a2b143e2d642fa8c8112ee28ec617877d0f8e22fc54286b316522ef45e68787049e09345638995176e27b427484a104ae04540888255109a126c24b80fd12b2038406f849d1916127c59e8a5f0cce273c62587cb0f262b52493c6cb093a127c4148b3d106a297c33389cf18961f2c493884110862b8c10c89c89567280424749c9884627245594a2f917e13a424b8b2509392a1645f84e90942095424b8a851402123a542c6b3150a125c45f84e90942281424e4a858dea178455f84910cf628ac50f8b590bea32044bb8a3b185e1df43e3849318aa2f343c38495148e1b245428bff18961f2c6228b29158e26545db89ed12e622fc27484a104ae095442684970fea127c5d589711052297c3338a2f12d92cf659f8b3c96670e7c5994b3d89ce2cf458e4b538bc217d45ac8b52917f127412888bf0926128464282510942102412884a10926276445f82b30922095424b8b6d06a211f44a9845518ba28644fe8a65180a23cc4e58aaf17be2f9c21e8393129226444f74c4d894211f462689d9064e0ca44b049ef93de23f2602c8f3180922fe45f849294270bac5098aa09667119c1a5830d05562ccc48a8375161d2c9650284a0917f0944250849d117e281424b48bf84a2128420488be95731b2c2f08bf30bea261c55c8b2496cf2ae43694a578942295c190832513c122fe24e825504a2128412b88bf092e2d9c52b832113c122fe45f849892db2dc44b648bf84aa09442508497117e094424e8491093e029c534812f16d21bd43be85e1157e124433d8a2b143e2b1c4ca86b3164630bc5db86bd024204bc59480a70942125c12a884d049e093412b88290fea2d6451f8491024204bc65580a7049e09342508257012e08cc59e8a8f12b2038405d80bd189e0f2c24d8ac1168e285448d8159029e33045438a8b048606646384a3f906a297c6278667079628f43e38bbd13da2f343c38973173628fc4e785f5007e27d43c9879b184e2e4c51083cb093612445468ca50faa2c5251fc7f5109a1df449687d5148929a612884a104ae127424a834b14d2254c37a877d0bc22afc248867b1456287c5638995147e30bc5db87c713da09442508455092a11ac1a58a470d92))) (q (ReplayFast.packedGroup 5 0x277437a8983157e287c6118c2f158e2b245dc8b4511a231fc49a8aa7128227f43ea8a490f8e1fd447d82eb0f2623bc4e788f1158524ae4958c6d17361e4c5a48b151756300441a8a091336082c48d8cc1037624cc5864957891e23c44ab8ac314d62d0c21f8bda961b2c344ac48ef905223bc62889ed1736307460d8c450fb22eac60088c3106a27ac4cd8a5c92972d1423884a108120d2c5e888d1153227f44a58a571336238a4a5c40905561104186839f1296242c5994c399872127412889a2987330e403782510942102451c8a2b093a095c62781a911aa126261cc251094230e452f86f50bc22afc2fa8b5913062d94617895b04a212842048a39145607343fa8c39093a12545c3812f091e199c594898715362ee424f84991492059c63f87d504ae295c62789cf19560f2c47789790f8e2b4c6288b15175625c441488c313d61f6460d8793183930e624e8c3904a2268a61cc77f093a2e1c365849514721bd42f08abf14561fd40e682510942102424f84991492059c3ea8c3904ae093c12684d1189e0f2c0d48b8d0f8e23544f285f516b2260c5b2895b185e2edc3c98bef147228ac12884a10812127c24c825709a212746278c390dea178455f81a911aa2d642fa898312b61dfc5b28c2f176e0f2c3e387d50fea2e1c3658495167e2cdc332898716ce323c5ca8bcd16a612842048c4f07ae0f544ab83cb0f8e0e2c5158167149205440e6877f0882285c64f8793105223245968b9b1256306c58a87d9175628325a9c67b0d662d4c6218a31182e31145d58b4d18662dc441488c297df2fbc41a8c511746317c2508409189e0f5c1ea895714d628e451581510882278c649890d193e287421a882914e2277c5cd8193142627c46308b111801317e33d8c8118be2cb460d8c450fb22eac5a68c3513d6289461986b316e528364f588c2942f0c5c5098a17141a29c261cca39145612643ea81671492127c0a88251094210240e687f50efe127424a8b87025e1b2c37a85e1157e123c33380a71872321c5378bf30d662d944ad8b0b185e2f945db825709a2313c1e581a9171a1f1c46a8187030a2f345a9879313da2ffc5968c0f182e2dc44e98c45120a2d3461a8835118228b2461cc35118620d44bd89d518cd2e1e5c3849d04a2268a5c3c491170e0c5c56b843713812b5e12b8ad695870e2c4ec8a1d1586246256bcad708122e7256bcad7147228ac2488b87093e054418b8a4d039a110464f8a7111921f5441486f50bc22afc65d895b16ca30bc3bf8bb70fea127452c8679093229245098793125624a45f78ad3173628f42488b8710521fd437a85e1157e32ec4ad8b65185e) (q (ReplayFast.packedGroup 4 0x1bd43658b6317ba2a6c6108c6d16922cb45ff8b9b162a306c6198bab0fb228944614bbb84a212842048bbb04ae313c24e4c3984aa124c24e8c3904a2268a61cc49d18720e14515825109422de423e83510812119c24f849b13fa31bc56e895314c605440e6811d1696115c22a89a9038e25045e7848f11ea29ac24c8a65056632145ef8b430236124459c8bfd15862f4c58089b5030e318a5e7c2510942127461c8b79093628ac204846706a211f463781cd12a626a44a0838515ba2d2c24f8bcf02a2234454c84570452313461c8251190a1282626c49914ca0acc6268113167212546558ca711c610f452a4c399872127412889a2987330e451c8a2b093a11c45a2806f04a21284204834b04ae2f4446a8498968b30e424e8471147228ac0e6825109422d14204834b13b2127c0a88257127a299c4fe8bd1154e115c22a894112ae126451c8a2b039a059c61c849d08e2094425084090696095c5e884d1038e076c4f28829168a127c0a8893d11a22a64126824f0faa1f1c4ec85e1157e17d45ac8983143e2b1c3fa86f5045231fc49a894b092219ec0538b291902308c4ee8c2f15922ee449585e1147230e451581cd093a094425089d9093e054424c816704ae0d2c2388409127a2f4426881c713ca08a44a585f516b219ec64084911652) (ReplayFast.packedGroup 3 0x92630e446f849104ae094412a8bbb14ae12725ddc2571776125412884a1081211a424f899f09360d2c5e887c7148e1acc4a884989777094446f849104aa095c5dd8a5709392eee5dd82510942102412b8acd08b22ebc24e4acd893e1264566849702ce0944250840911be1244220825709361f1c64d86b3091e0c5c64f89b316ae254646f867912a2326c332893f0922123c52c8cb31646095412b882904a2128464a8435062e10245358441178a278c24b8a4902ce2adc0ea877f00d612743ea89a3189e119c4f087f514da23544848793120e27942fa8b0713962b3c558893918a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900000400000000000a000000008000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900000400000000000a000000008000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900000400000000000a000000008000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 123, 157, 159, 206, 228, 231, 235] 0x8900000400000000000a000000008000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
