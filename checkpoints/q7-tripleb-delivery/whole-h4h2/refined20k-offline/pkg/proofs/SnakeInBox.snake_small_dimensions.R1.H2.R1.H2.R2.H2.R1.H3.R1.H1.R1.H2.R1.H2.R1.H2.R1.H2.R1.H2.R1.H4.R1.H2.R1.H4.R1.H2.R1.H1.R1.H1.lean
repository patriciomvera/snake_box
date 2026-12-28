import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13766727e)) (leaf 0x17a2c45688d)) (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39833) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x14d86a)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625449883) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14ce9228a)) (leaf 0x1722d452895)) (.fork (leaf 0xee1642b817) (leaf 0x6704e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3783f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a432849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x1378be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x141e7c4f6)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb615c29843) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x153876)) (leaf 0x18e31461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722644a889) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15aeae292)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d22a453889) (leaf 0x12964b276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 38 5 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 44 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 41 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13be704de)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1a21442784d) (leaf 0x10e1f5))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1706d929e)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619431823) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15369f28e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc21642b819) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746689d)) (.fork (leaf 0x1922a444809) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x19e334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11b806))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10f1a5) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1448d8)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1aa1742c855) (leaf 0x110a1f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x188f0a2ac)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x160eba572)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfa1742a81d) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da39471865)) (.fork (leaf 0x11218f) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 39 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 50 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x139e6c280)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14e8ec)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842e821) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14f69752c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c23646a859)) (.fork (leaf 0x14624c41803) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x144e82502)) (leaf 0x1622bc48831)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x15587a)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1422744d895) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x15deb4566)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742d855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 39 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 45 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 42 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13f677282)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xae15429813) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d432835) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x176ee62a2)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x111197) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1576a7290)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x109159) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x149e8c288)) (leaf 0x1e62d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x85))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2b7)) (leaf 0x19e324638c3)) (.fork (leaf 0xe21a433865) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c22844e891) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14c8e8)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xc217c2d81f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x1a224446889) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de33c6588f)) (.fork (leaf 0x10c16f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 40 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 47 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 43 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13866927e)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x168eca592)) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2781f) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x14685c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x79072))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23646b899)) (.fork (leaf 0x20220430841) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1101c7)) (.fork (leaf 0xde1b43584b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x142e7e4fa)) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c29843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc2b837) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x154878)) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15ceb2294)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742d855) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d6394718a3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc35867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1722c454889) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 38 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(prev h 41 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 49 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x13de74282)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1a214427811) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d439865) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1736df2a0)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1488e0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15623c45883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x148e8a288)) (leaf 0x1762d459893)) (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc7b8ef))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43a869) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x18c7112ae)) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1822844e899) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x161ebc576)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10815d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224447889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1de3446788f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x120890))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 40 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 43 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 50 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13ae6e4da)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439865) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x14f86e)) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431843) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa25449815) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x14785e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xb215c2a849) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23646a859)) (.fork (leaf 0x15224444809) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2b452825) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x145e84506)) (leaf 0x1822c456831)) (.fork (leaf 0x1aa15429815) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x10a131) (leaf 0x1be3646b897)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x185703604)) (leaf 0x1aa334628c3)) (.fork (leaf 0xde19c31847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17a2744a81d) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x15eeb656a)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ba1742d84d) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 39 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 42 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x140e7a284)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xb615429813) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x10f1d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x152874)) (leaf 0x118a2f)) (.fork (leaf 0x1ca1b432845) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1596ab292)) (leaf 0x1722dc5a839)) (.fork (leaf 0xb614c2581b) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da334658c5)) (.fork (leaf 0xda1942682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14be9028a)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x4f01e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2bf)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14e29451883) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1656c3298)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xda19426845))) (.fork (.fork (leaf 0x104139) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcd593242))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2b45588d) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 41 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 57 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 48 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(start h 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x137e6827e)) (leaf 0x1da2b45288d)) (.fork (leaf 0xde17c27847) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1686c9590)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a625c49883) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14d69328a)) (leaf 0x1722d452835)) (.fork (leaf 0x1ae15c29817) (leaf 0x6d05a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043e879) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21a432849) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11ae2e26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14267d4f8)) (leaf 0x1822c4578a9)) (.fork (leaf 0xb615c29813) (leaf 0x112a23))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17def42a6)) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1101e9)) (.fork (leaf 0x1722844c889) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14a864)) (leaf 0x1f22e45b899)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc3382f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722a452889) (leaf 0x12a64d276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 38 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 52 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 44 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(filled h 44 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 41 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 58 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1418d2)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xe214427849) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1508f0)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619431843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1546a128e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b849) (leaf 0x19222424809))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623445883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1171a5) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x148689288)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1aa1642a815) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b235c4b857)) (.fork (leaf 0x106a0b) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1578fe)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d638c6586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1616bb574)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3a472865)) (.fork (leaf 0x12223c46889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 43 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 50 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13a66d4d8)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x16c6d129c)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15069928c)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235464859)) (.fork (leaf 0x18628c41803) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac2582b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x145683504)) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x104131) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x184f022aa)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15e6b5568)) (leaf 0x1101b9)) (.fork (leaf 0xfa1742d84d) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 39 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 42 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 49 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x142854)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xfa1d432855) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1776e72a2)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea1a432863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x117197) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x149862)) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2581b) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846f8a1)) (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a23346584d)) (.fork (leaf 0xe21b43282d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1458da)) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x87))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c4b857)) (.fork (leaf 0x104a07) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2bb)) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c32849) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e821) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x164ec2298)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c437869) (leaf 0x121812))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622b4558a5) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x140850)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc72875))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1696cb594)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842f85d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14ee9628c)) (leaf 0x16a2944a835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x144681286)) (leaf 0x1822c457831)) (.fork (leaf 0xe616c29843) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1816fb2a8)) (leaf 0x1c632c61883)) (.fork (leaf 0xde1a433847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1762744d893) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x15d6b3564)) (leaf 0x1822e45a899)) (.fork (leaf 0xc21742d81d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22e454889) (leaf 0x12c651278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 45 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(inc h 42 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 59 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 49 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x13e675282)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xae15429843) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e635469853)) (.fork (leaf 0x1ea1d439835) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x151872)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1566a5290)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642a849) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19626c45883) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d63346584b)) (.fork (leaf 0xda1ac3282d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x14968b288)) (leaf 0x1762d459833)) (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2b3)) (leaf 0x10f1c5)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1422744c821) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1626bd578)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239452865)) (.fork (leaf 0x14224446889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19e32c6388f)) (.fork (leaf 0x108a0f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 40 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 47 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 43 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(start h 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 50 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13b66f4dc)) (leaf 0x1de2fc588af)) (.fork (leaf 0xa213c26849) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e234466851)) (.fork (leaf 0xf21d439835) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x16f6d729e)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac32863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x15269d28e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xb215c2a819) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15226444809) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x146685508)) (leaf 0x1622b448831)) (.fork (leaf 0xea1742c855) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1568fc)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1606b9296)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 39 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 54 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 46 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 42 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 50 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14167b4f4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1181d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a6ed2a4)) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22644b889) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x159eac556)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1622a453889) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14c69128a)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xee17c2c857) (leaf 0x5702e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a432829) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c629451883) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x165ec4298)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xce595242))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622b45288d) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 41 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 48 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1376674cc)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1686c929a)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x13625c49883) (leaf 0x1035ff3fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14ce92522)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xae14c23817) (leaf 0x6a054))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11a62d26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14267d284)) (leaf 0x1622bc56831)) (.fork (leaf 0xe616c2b853) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc39857) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1538f6)) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x15b6af292)) (leaf 0x1722dc54839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc3384f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a452889) (leaf 0x129e4c276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 38 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 44 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x141852)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xc214427849) (leaf 0x1141f5))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x150870)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744a815) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x153ea028e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b21842c857) (leaf 0x15222414809))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b435865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1131a5) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x147e88288)) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15787e)) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1bc33827) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1616bb296)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11318f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d62b45588b) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 46 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 43 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13a66d280)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x16bed029c)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842c821) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14fe9828c)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x18624c41803) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x11a804))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x145683286)) (leaf 0x1e22c457831)) (.fork (leaf 0xea1742a853) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc33837) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1558fa)) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1422744d88d) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x15e6b5294)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xba16c2a81d) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 39 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 42 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 49 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x13f6774ec)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d42a835) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x176ee65ca)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x114197) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x157ea8290)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe1742d84b) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a23346588d)) (.fork (leaf 0xda1ac2682d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x149e8c516)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c63897)) (.fork (leaf 0x102a03) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2b9)) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a433865) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227448821) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1646c1580)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ca31452865)) (.fork (leaf 0x16228448889) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c43786d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 40 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 47 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 43 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 51 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1386694d0)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1696cb29a)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10aa13) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1de3a473867)) (.fork (leaf 0x1a62cc49883) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1468dc)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1b235c4c859)) (.fork (leaf 0x12622c41803) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1438d6)) (leaf 0x1822c457891)) (.fork (leaf 0xe615c29813) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1548f8)) (leaf 0x1a632c61883)) (.fork (leaf 0xee1bc34867) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x15d6b3294)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742d84d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639471863)) (.fork (leaf 0x10e18d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac3384f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1d22c454889) (leaf 0x12be50278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 38 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x13de744e6)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb615c2a853) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc2a835) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x173ee02a0)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x155ea4290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746689d)) (.fork (leaf 0x19623c45883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x148e8a512)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xea1742a815) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e434859) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x18ff1862e)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1c22844e899) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1626bd296)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10915d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239462865)) (.fork (leaf 0x1a224447889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233c4784f)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 40 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 47 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(prev h 43 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 63 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 50 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13b66f280)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439855) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x14f8ee)) (leaf 0x1822f45689d)) (.fork (leaf 0xce19431823) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1478de)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xf21642b855) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b23544c859)) (.fork (leaf 0x19224444809) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x146685286)) (leaf 0x1e22c456891)) (.fork (leaf 0xba1642a845) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc33857) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x15687c)) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c31827) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14b866)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xfa1742d81d) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 39 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14167b284)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1111d3)) (.fork (leaf 0xea1942a835) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1528f4)) (leaf 0x2023045e8b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x159eac292)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d639c728e3)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b42682d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778b1)) (.fork (leaf 0x15229c52889) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14be9051e)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5602c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x63e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16629451883) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1656c3584)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x10a139) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 41 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 44 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(finish h)⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x137e684ce)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x19e1bc27847) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x168eca29a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16626c49883) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14d693524)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x72064))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043e841) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21a432829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x142e7e284)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1a616c2b853) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc33857) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e6f52a6)) (leaf 0x19631c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b22844c889) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14a8e4)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1d22a452889) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 38 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 52 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 44 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 41 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x13d673282)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1a214427849) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc32835) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x172ede2a0)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431823) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x148860)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623c45883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x148689510)) (leaf 0x1762d4598a3)) (.fork (leaf 0xba15422815) (leaf 0x2023fc7d8df))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021e43b869) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x18bf102ae)) (leaf 0x1aa33462845)) (.fork (leaf 0xde19c23827) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x161ebc296)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x10315d) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3446788f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x120810))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 40 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 43 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 50 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13ae6e280)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x16ced229c)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c32863) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x150e9a28c)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b855) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23646a899)) (.fork (leaf 0x13224444809) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x145e84286)) (leaf 0x1822c456891)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x107131) (leaf 0x1b235c69897)) (.fork (leaf 0xee1cc2b837) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1857032aa)) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc33863) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13a2544681d) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15eeb6294)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xba16c2681d) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d639c71863)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 39 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1428d4)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0xfa1d432835) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1776e75cc)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1b434865) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1498e2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2581b) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023846c8d1)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b43282d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x114a27)) (.fork (leaf 0x1ce2bc53827) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14b68f28a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021f43a85d) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2bd)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e821) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x164ec2582)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2d857) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c437831) (leaf 0x121892))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 56 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 44 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1408d0)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x14e86c)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e859) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13a2644a893) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14f69728c)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23646a899)) (.fork (leaf 0x18622c41803) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1388c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x144e82286)) (leaf 0x1e22c457891)) (.fork (leaf 0xe616c29813) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1dc39837) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x181efc2a8)) (leaf 0x1c634c61883)) (.fork (leaf 0xde1a433827) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d88b) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15deb4294)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da374668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12ce52278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 45 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 42 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 59 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x13ee76282)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1518f2)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x156ea6290)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14968b514)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1742a815) (leaf 0x5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e42c839) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2b5)) (leaf 0x1181c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1822844e891) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x14c868)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc217c2d84f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x16224446889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x19e32c6384f)) (.fork (leaf 0x10a16f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 40 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 43 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(start h 2 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13be70280)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xa213c26811) (leaf 0x3e83f07c0f51e43905a074))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d439865) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x16fed829e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431843) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x152e9e28e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21642b855) (leaf 0x12222408809))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746a89d)) (.fork (leaf 0x19226444809) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x10e1a5) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x144858)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xba1642a815) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c63897)) (.fork (leaf 0xee19c2b837) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1887092ac)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x160eba296)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 39 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 46 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x141e7c284)) (leaf 0x1622bc56891)) (.fork (leaf 0xe615429813) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba35469895)) (.fork (leaf 0x1ea1d432835) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17aeee2a4)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422644a889) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15a6ad292)) (leaf 0x1822e45b839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722a453889) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c691520)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae17c2c857) (leaf 0x5b036))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15629c51883) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x165ec4586)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1be17c2d81f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xced96242))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 57 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 44 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xab2158c44d089e0612157c27f149e0ab6540818c85471d9463b42a18f622b6c3c1429f98fa20dc6a588308537050c0a28188852b33c444842938cae182a147ca21144a061a145c60b050b112c2248184850731fc16c8cd905a90a065008c8084ff320c525815f149d09f621c84350309096664283c70411095e20e841f031109568b5917a83df07bc7d3425383de3e92128c1ef1f45093e0f78fa0849b07bc7cf41b183623aea125c1b11d7109260d88eb6848f06c475a424583623aca0dcc1b91d5908fe0dc8eaa847706e4754423783723a9a11ac1b91d4906f60de8e8e846706f47464231837a3a2a117c1bd1d1108b60de8e868457002c73f4229839a38b2113c1cd1c5508960e68e28843f0734713421d837e382a0e2c1c51bf5086e0e28df8838f071c6f641df838e37aa0ddcddd03be06ec6e7421983be372a10bcc750db1085663886c88427303c3908890842331e4060820f8a0604d2105ca2d190a13e425d4209899e12f2103cc7d106e34dc41a40439902321427a84bb081e010c102c445030907fe3d5883483fb32042e583a5081d07de41d8791101d00e601c818483eb04e463c41f39f723eec0f8c985074e32020f7cf9b00023e720f6c8b1116622d445b818d142e286c64a41eb89ba13020f4c21f18f9079e63c8c8100ae105c014813883cb31fc1a8835718fa1ed4452402798f204d4013813a83c72e8c5d08c7d00c232020e4cadd15be061a0e1cc7b101e34c440641c19c063814055c7230156320a0dece8303463a120dccea11d4606863db8c7d03421ee463f41b59d7a3afc0d9c1d718f61f6463e41b19d5e069c758412f9ce239bc7238ccb1c91002e0058e5f1cd9002e0f1812f039a38bc0e58e21039238440e28e01036a06cc0dc81bd038206c4005917922ee3642005c00b1b3d06c60d88dac838307046db41bd837a37120dcc1b91ba906ce0d98de4836b070c6f9412f839a072c0df81c5038e390c7228e311c6638b470e8e1f1c2638346fd8ded025e06ec0da8dcd1b9e37246de80831b7504be6ee8dd7025e31e20f1c1cd039606fc72c8e5b1c8e39240f08e3f1c5a387c7058e03196a38120f0ce491c8e38c46628e3283bf077c6dc81911b75077e0da8dbc839b388c0d28e24839706fc0e48e0e837f072c0e681bf037606d46ef8de11bb237346e78dc91b7a02046dd41cd838e37ba0e5c1c51bf907260e481c7038637c20e4c1c51bfd071e6f380031bd107166fa81951bed070e0d981bf1bc506ce0dc81b31ba506e60de81b91b8506f60e081bd1b6907060e081c322ee45d46c741c3801636720e0c1b11b5506fe0d981bb1ba106ce0dc81b31b8106e60de81b91b6506f60de81bf22ea45cc6c641bf8016366a0dec1b11b5106ee0d981b51b7d06ce0dc81b31b6106e60dc81bb22e645c46c541bb801636620dcc1b11b4d06d60d98daf036a06e48b7916d1b0d06e60058d94836b06c46d141b3836606d48b8916f1b1106d60058d96836736940d8cc731b41002e6378d9280130024697800a835f0024696800a835b0024695800a83570024694800a8353002468d800a800f002467a800a800b00146528006834f00146518006834b001465080068007001464f80068003000464e80028347000464d8002832b000464c80028323000464b8002831b31d46388c90831331cc6378c8e830f31c463a8c8c830b31bc6398c8a8307002c6368008830331a4005417d98ce002a0bdcc63001505de626800a82e7312c0054171988e002a0b7cbc1001505b65df800a82d72ee40054169956e002a0b3c99d000d05964cd800682c726640034161932e001a0afc995000d05764c9800682b726440034159931e001a0a9c98d000d05464a580028293251400141479286000a099c941000504c649e800a824f1f3400341258f96001a091c7c9000d04863e38006823b1f0c00341198f82001a08bc7bd000d044e3dd8006821f1dfc001410b8ef6000a083c779000504163a4800682071d1c00341018e8a001a06cc743000d035e3a0800681ab1cfc00340d38e7a001a068c73b000d033e39c8006819b1cdc00340cb8e12000a064c7050005031e3818002818b1bfc00140b38df6000a058c6f7000d02be37a8006815b1bcc00340a18de2001a04bc6ef000d0256376800681271bac003408f8dd2001a046c6e7000d022e372800681131ab400140878d56000a042c6a70005020e352800281031a8c001407f800e1a84002407d800e1a7c002407b800e1a740024079800e1a6c0024077800e1a640024075800e1a5c002407380061a54000407180061a4c000406f80061a44000406d80061a3c000406b80061a34000406980061a2c00040678d02002202cc67b00110156336800880a719a400440518bea0022027c51300110136288800880970eb4002404987560012023c37b000101161bc800080870dd40004041835a001201fc1a7000900f60d28004807705cc000403982e2000201bc0d7000900d606a80048067034c002402f81920012016c0c7000900ae0408004805301fc002402780e20012012c02f0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6ec71b41c58376087471e41bb844a17a42f581c5038e179c0dd45eb838238222f4c5cf1c31179e63c8dd700c637622f0cf8d000e3e3a2efcfc7000a3f222edcfd50bb63f5464283d31fad176e64089a71fad159663c909b0a0e42622a5d10f171a44421c6c38d2276152c89c438d990e0e3489d856522710e361c68c888baf456c0d7915c8453458c0049164844f087472082290b9e072c70e421d844e175c0e0821c8baf173c70d41c19c06070463b80a71c090b3e1678c7e85eb3d1417a8f468b9f384c0618e148b9339bc73887730eda0632185cc7f0f6a24b418545c5813a02422ddc1a5031116e635d88108b6f1eac41945b592be27822d9caa3153a32522d8cc5117122dc22d6cb771ae62dc226cc71b1121129e63b84d9099e129c159457fa1de15fc87845a7970a2dd22cac9a30b1b2e0c5ba457798fa20c42bb8589816206322c1cc830af635dc5284581990e2bec6b38afc8afb15ac46683448af72924641457798fa138408b88308ad7233c46882ba8ad3417c83084631532320a2b3cc8917de35dc5fb42058882081216cc2d918fd159631485638a96321a2b0c61119110bf664082570312015c17e455f991230cc5688bee8ab31224025848e83c731e45d081e3041e32022abcac71592061a2a9c80b18f5153e64085030a9b0174207445188a232122a5cc0d0c5a322225fcc8501ea13ec25f454984ba097c0c2454798122af45fc4539990a03d425f453784de076c1a683128a6b0674167452b84be0242291c9af1362061a032c0e118f1018e032806318f9144e2ba85770311144607180e70309143e29985310309143650a8a1f0319142e6418a4f1ace2942284ca4b190513f6312851d0c2d13be57b8c8689d70b3c16a803f09d30b840c444e7a1de2cb487844e5952a2a6c0c642ab854e32c415544e1905a31f2032c0650daa32021bfc65706fd137e3ba8777192912f638a875c807b00f40c444b9a282198c8a1438da27244ec1c68c11190512de15d818d12a6277a20dc5cb083512d65458a87031912ce4d48add16e112c64628c9486bf31dc240835f019a033c3ad44af86c22fba254cad515a6061a253c71d1905128e4d489d889430aec4ed449f8826320224ecef91e1d126e7a282e51e8d106e1d2841a827b04f463c449794a6320a187c51d061d120e4c18bad064d057e63b833102be1d6a1b7cc2906dd120663b810101ae1d6a23ec583192511ee58d8d6b163d043e1a289da820f043c08344718fb611b63c6878288d71ec458b41aba24606ac892433b9222249419d846799da0c52196c0d3065911961a5836488c7417c24f906088c343bc8788b3b167a063222cc13f18f1115e0c6895f14a5115649b81f4887f10bc308442386f631ec38e871505e2257c211818d030e20ec3e8880c86870d0c63f442386f61c74211413998f232e409c443d97e635845fc44238e2a0bc44af81870f0a063220ecc85097e343c25d44178fae2dd21a1c7b50685030e0618c78882340c4823440d8fae2eac4d183a68353429c0d490a888132eac5bd43fba28a0fea203cc7906a204e2202cc85088612ea200c8ad18fd0ffe28e860c87fb32042ea841286f30de48a743fb86f245321d4c3a919050fe65938b2519290fde3e887b105990fd66168c2519290fce312861487e31854675860a87d705840b289d687bf0c5c674831287bb31ec48883de87230e441ee43e3916622b21f0c9f113d2276a1efc7e107b50f764b48c8687b731ec405811d10110ee61dc8c7a8663036419843c38fc231745bb433186620632089c11318f50eee27a8c8086e70dcc63f43b9824a048440343b78f2606321dac4bd19090ece1bd8c80876318ac1d7c2610c210cc6198816313ad0eb64338782875718ac30843a988ea33ec23b433181b20cc21d3cb751b0a2dca1d0c83d108232521cdd0ef0af243c21c9cc7b10362084405438da27218f489d438393ca27b44ed437f84c2185a1bdc9d91ade275a1bcd149035a452a1bbc7b5162d044e0898117100d0dd643f887d030d0dce61a87b511450d86518836086e3282c5c789da86df30c464a436d820a06321b5c87b10f2061a1b4cd1309790d9e3f08b768197032c0c3436584e60c4a1b1c7d716f5041e083880886c328bc0c3435f98fe22b46af88a4869f20b46a7882e869312ec64243459412282c64a434398fe30d45d688a310f621e415e818712fe2c5a1a0caad067b12fc642433b924a0b1a19ccc7b1012353c403415f82060aec0c6815f13ad0cde2a08cfb0a850c3e6448261061d0cd66428aa5155a320c21b84bc8663057c0c6432f82060cb60b3818c864f32044fe8d6f13f50c964b28c0915ed0abe1578c82864726844ad89d8861f189c309430d8ff6200c103430b98fe21dc61a88a285ff2e2c3eb8bab13462dca17ecc8105fa33fc20942fd882e320217dc87719110be627d8c808317062c3cc8c8685ef31ec48887e105d10bc64d082ed92b22762174cc7b0d822e2c40442e787860ef40c240a981521c9464142d18b9a173c41642cd834621bc3c5878285970ca413383188593068c3c587dd0f050b1e12d831c858b127424c818885431f441504223844631f2161c8cb05750b0648b891f19290afe4ff8d6b14050af656c8adb030d0aee5068a0703190ae635f8a0d13b90ade28b861685671d8463b42ad94fa) (ReplayFast.packedGroup 6 0x91a11dcfb30475176e7d7823683e709342ed85df1f5a07cc7de45df8bbe3f2a2edc5db1fb107be7be81ee845f3dec117421f9ef2087a2f0cf7504350936377824d0bc23dcc2fd8f828bc317847c846ef9eba1bb67a486eb9e661ba678e86e79e1a1b9677b82459dc608d60da8ece845b39d40ef41b58bae06d412282351d2a39cc11641b5836a3b022ebce610a9738d472541c19b92070212acdc7038108a612a82290bae4582114c22922d1095612a854b0bae457a2a5c22922cd06ae0d591210a96445a0d5c1ab2255179e2f3911f0a9644522f3c1ab2251173e2e7911d0a96444a2e7c1ab224d094e12985652149094e0d490b284a309442b290a284a306a4858424f849e159484f424f835242b2124c249049e07cc7e2424f8bbe3f4a124c5db1fc1091e123824903e63f0a124c5df1fa1091e2ed8fde847708ec12381f31f81091e2ef8fce8477176c7ee4237846e08ec0f98fbe8477177c7e642378bb63f6a0f7c1ef046e17ec7c542378bc23e62117c253045e17ec7c4422f8bc23e5a10fc251043e17ec7c3421f8bc23e5210dc24f043617ec7c2421b8bc23e4a10cc2190492071c74c823a843306d476241df83be091c11b822f1d2d077e0da8ec28383087c2e781c10436077c10c85e68a0f141c63c45b5916222d445b88b3031a16cc2da44239a76108a371c9ad13460be41a444eb89d631fa145cc890ca20a2a295c195017614aa0bac1a303a206640ba461189a6184236ec1950e221c322dbcc7d107616da36dcc85088e13e42ba46d9832a026404844ff990a133c2f444c1898213fc63c44a789ae129a2dccc7b107e16e236ac19501b602ec04846cf81ea09bc1a681db063d11b60d1846c8d9b065405f80908d97065429545478a8e322225ecc770e9a12f2241c483190107de0fb8c7a83cb0d340f242c786520b1a150c1a305411b262478d01092117160768195017a10c413285c4891b124c65d848c8cf331dc3af8d3b054516be18a8cdf063106be26a81af0b5e19e2309c6131911041e0838c7a827304e409e4337866e321a1fbcadb07ed1b1e4188c7c8d8720dc63e46b38c263222305c60b1911185630a8c888d6322ac63f46af914e31fa356c8a918fd1aae4528c7e800f001c49f46a9906631f2353c83518f91a964088c7a8d4700044a846a195f2321a34fc1ad189d1a76002899e8d3727ec64044c5898a3212261c4c319091a662608c848d2f1d7463b46958eb631da349c75f18ed1a460d2874a8d1f2944641468d949a320a1bec00106f91a2e5278c828d13000c37c42bf857e3202343ca0519011a164fe8c808d0727fc640453d8a7a321a340c1a302e911ce2398c8288eb11d4641447988f2320a23bc477190519fe0d387ce8cfb0654048411f823e31da33dc191006115162a28c868a7714ec64345418a82321a29fc53f190d150e2a18c86836f069c0db4221844231f233bc1a30f050b4e1698c7e85ab0b5463f42d785ae31fa33acafb190d19ce57e8c868ce3203463d466f900e31ea336c80f18f519ae4048c7a8cd32bfc6434667835e319220cc4191901103e2078c808ccb2fcc644466197ee322232dcbef1911196657a8c868cab2fe4644464b97ea3222323cbf1191104de09b8c78826b04d463c460d8c1a3222321c1950e1900260048682846331ec3eb8b8b101908963638c7a838f08c41128e79025e39ec63c8e5f1cc639340e38e3101ee38ca112ce5f0449190612d84b5869a0c7a1ead05f096a41821e6c3cd07aa061231ecc89186a21dc2b3463781e603bc0c2463598ee243439082b28c63137419e462f98f20d6402d81348c5b3bcc4218ef4864b0c9464346298a42061209dc13b18f1188e0c889a50da61aba0ffcc7d107607fa209ca8f152e3252014cc81081e104c1cb8029031118865d1861f96ee35c45b745e78bce376a112c2251ccd0e361c6913e8c370e3489e41c18382381a2e7c5cf1c2d186663f80c106b20b3a2eccc8312ca2a9c52545c38bb2170c6494611990613744b28a528c1f44645d2911a8c0f4034210900e8c07065421c85c48c033d1445c8f468bff417c54190608bfb009c0c445fb9f020d5c7bf45f99ea63d547a28f471e7233cc79845f7a01a283c80745f5914631fa25dcc850976330c26245f3970a16b22f8c2bb0b6a06322f7c0f5063d17b60ce819b18fe24b463e45eb980e300464a45e9885613022bac4c11a0a12ea17ecc81077e13ec17e44ad990e0e2c2ba8540885326ac35c89d8882b1f743f181868817317c365435786ae31e2201c27b04f206121f8c4fb18f10aae1f88c88845731f43da84e0844f062c155421d812a02bc4eb41e1895a2a0c64141cd882a32020e5c7f10fe6061a0dfc1910d5d06f63f687e7030d062e0c58c7a837332142058403097506c64d18b8313c100ee01d8045030904fe63f87ad1166229a094cc7903ea32ec09f40ffa01a10a4807400b8bd217ac0d881b9038a3a7c0de8227043a002c0df81cb039a39fc74081e1025238cc7188e711cde380c70280ff0ea231da094ce0b1c3e08ac7188e6f1c2604a463c422b9c5a386c7158e411caa397c734421d843a38ec115812f1ca1089e115812f044e3954735800b1d0117ae0da8ec88bd33b6c7654233836a3b1a0e2c2330bd2089473581c5044e395a2f4ce7d044a397c7334225838a394c72881e1038f))) (q (ReplayFast.packedGroup 6 0xf241e288a88383095411281c091c70aec40f48e19fd6400246dcef310aa3bd2255d05f0956418246cc84f0aa5235e63e87ab163e049435348d5a19e438a469cc7911a3030409a489989ea22b41a44849913231f2338c8490ce1225e63e822b0f6a225a467cf1b1e45232663e8c7f0f521ac409186a6918f03440c648c18c4e185a45fca0d105122ee1a8831691733d144638f4689cb417c2729060916f034c066868a91632e2c5b840d9892e036428448af92b21a8a2b8c34706aa15c2199c33318f62e2c0fb48ad87a20f2c0c248ab84de09c40c248a984c609940c248a799021a0c6b48280881b2e2c20648a59f520e447d544e3a112138c84548a39f52259c7d545718ae615c2450c965160122766438ac517061e54192489b8c96361433248998f6a2e8c1158897811e1a9a443c8b1110d22560c685f112be224e69a89de911f13e463c47b998fe22cc3dc40a981521c8408f488b8cee061a444cc7906a204d2443c8b71929221682b906c8aef01e403a80930aed220e27d8c7891030d44436c1d506250d961a6836490b70144649468799020aec0c689770d0d215e26983b490a725844ee48518cd6025c336484f97022e2464a484d882a2dc240dc81b1901212e11888499a86154a423cba30455211687390f8907313ec25d41e183c2062241bc7030e020de4382821907f608a22b8c571192520d645a818c90670d3463c483187a20f2c201482f990a1a6468383b4905b1f443ea8186904b3c8c79c481b903635a441248298d7e2082413cb8b13b5209664086d117560a02410cb8b103f276c6b189dc903732043688bab0d05205e38b8642902b06cc33841b1857606344b081b090231c7c52a480f916a1cac356480d8e26190a405c4ef024219a2404c6bf13b602c42a94807824e04643584803970625943fdc9d90142278222bcc83055e0ab438f84568fcb0ab40c6895f0d1d1f6664482670f9f18ac30647cd9906259460e85088f971b045c989d88f9331dc55286c118ee1c8448e86968f8f1f5c63d463f92221eda2b1c63f0ac51f1663c80f5069a04d23e1c0af01421a4a3e0cc870eba1de23dfcc83183a17623dec0e501d206123ddc90b0f02241a13bc2d319aa0b5213ac27704ea1bfa3dcc7ad0d611ede3e989068f4b076c0ee82048f47322432b82aa8df70aec46086fa8f43322432b83b08f3f09b413586fe8f3b31f45d6822a8f371adc0df47998fd21f940c3478992ae25c4351478589f20384263478386960c7a3c0c7df0fb6061a3bfc103020a001a3bec6b9037d1dee28d851903091b2e22280e50d9511b63ed846c87c731fc3d683e28ef3321c334867312c21e540c641618ce605842774777957e2b040c3477592b61a8a3b2c90b0fc2241a3b1c4011a9a1ab23b0c6570cc6196a3afc32901d6096c18f4549830a15240ba475d96522cac0c640ab815631da3adc7e1170a2dea314c51f0c511d661d1837c87630ec4644475784ee09d40c247539912189c135860c8ea30e1c1be474b83321a023a4c0f509f2131a3a3c7e1171616b23a2c5270c4a185a365c0bf01321b2a2f9c7e10be51d0e6448c09158a191a271c4e3154e320a37fc3d707b2061237ecacd159e061a37dc34511760aea37ccacd0def25f435146f5a0da41bc2319053206a40fa379d0cb21c9093e85d908f049d1bc68329078848b091482a46efa0764152376d03b209d1bae809902883e707cc7fe46e99fce3ff22f0cfe72005176e2f085da8dcf3d2c7af46e59e963d922fdc1b51e69177e78f8f348baf3c7c79d40e381c63c3a2b2ced11dd5152e7688ee488e30b9c87986ff21b90b9e12686ff21c10936173824d0dfa42f2173c56521990936126824f0df64242126c24d0df241ea126c24d0dee419a126c2450dea4142122c2450de640f2122c2370de240aa11bc21b0bf6405210dc1f30bbe3ffa0f9c1f3043608dc1268fb083e707cc7f4421b848a086c3778f76848b08d43768f60846b08b43758f4c845b06d43748f36836b06d43738f20836b038c3728f1081c7026c1228efa8137026c11a8ee6813708b40da8ed28063003c006819100ba0b9c0184091832a038c04d827101210eb63f28ac103461ec43c783ac871b068c567887d08e108ce6228a3a837706ec11941df8376398c0ef85d71ced08b60dd822d0a9639920d5c1ab07191c1e0d587068e071c0c3834741a1d643fa39fd0ed21f91cf687590fc8e77430c86b4739a10a094a39bd05d20e51cd682d90728e6741748384731a0b641c2397d03120911c9e804901e8e4b402c80f4723a016408238cc2491fe507be7b581ee8e233db40f7470d9e863d5a385cf411ead092e7a18f58847f3c5c795400b80163c1a119ce63045906ee11981bb1c7108ce71a8e4e845345441144219a2a2455a0e2c1c51ddd002e0e2800b1de1071e10c8ed4838b1c2c119824b047e071c0e28e9c8e17086476c470984323b5a114d15504510de68a38378871b44dc1c64707a26a0e3230dd1330c351c16898861a835744340d54703a21606aa2f3d1090bcd1c0688385e68b9f44142e746ffa192159637e90b884a7425c1294251a12a09420d4d0930352159485041a9835242ba37ec6fb0dfa42342b2909c8dfb06a485546fba0ee1be683186f7a09a1bd681c86f3a04e1bc680885fb9ff6177e0f98fe484933edc12442479f6a) (q (ReplayFast.packedGroup 6 0x2be6076867c8b7f16fc2e88ade95ef3224287860c95eb1af44ef4af392ca307452a4af1925a21dc31f4aef9912288c619891e95cf42041284ae395ae2b443064acd959a321a570c05f0cf52b7e1958321192525366448a23181e21944a64adb81f60612566c75d0f2a1a8235acc7b0d6a2852565c78f0ced2b265688c889587056c0c6489b9136322255cc83f0d510a0e1a68282956f017409e46c3815a023436148ff84e623fa55ac2c9030d2ace292852703092ac663c834d01ea13ec09d42c980de01ac43082c8955f03b40788184955725943e54aa998f204ec655813c8e731ce439d445998f204ec656845895332aec5d0875a93ff41a40d4c9ff20fa06a2121cef304863bd2203cc7900c2101a54bc485209509de13b8c7e9527008400c8c7f069a13aa47bc83f11ed155e2ab895d0d452a462fb8c808de34034685900e849f1bc41274a8f9912183468a86b29517052c3b68c768d5f1ab46a486ae9513218c396880c934f31e41a6813a87a70f4c4d38c80950f31fc79786011e723d3a4cccc7b0d822662542d0f90e0113a616f84e8950718ac30b4a79990e1e4c277461381d626ca2d4cc890ca6098430945a38b52168a2fccf550bf23cbc79c4a77885e195c27e4a75863633041894a73957a29be3ae8b1e839b32040e68cfd093d29b661985468c9331fc1a682e30c92030416a4a6981e219ea533c1850a2219ea3eac6d30faa06fe35a81be94cb077c45c818c8c471f54311453598fe197c29a457f81da298223ed0ef21e215fc23e4a61817a19f251ec58503122cec51e4a5f93fa434a487c90f1722199a52eccf708e9296e38e818c94b304d465f813694af1c544ae818694a701841fe4a47948e321a528cb211a962c6a527c0c1091d29366438c09157a291a055c90d0e421a5a053c0a70155292e0018188949321ac6078bfa948f1a846a28668948b21dc61a8bfa9487000c25281889483030c060830a947b000c0c64a3b81860c2a51ccc8312ba302424b42d793021a8a169cc7f05ae32e41694a3597162dea516c3570d61032e0fa802d026902260448151019510ee64284d3087620ba3fdc9e10ff628b2519c965170627844018a2d82c6063250bcc350cb5131e21580eb09ea131a154c0c10911010615280410551285663d8797170a19aa1ffcc890c4a0ffa42bcc8504fa215a503c1a7031928166418c0f1295280e64189490d1920de307883685cf138c4ba81c111462294173473989c61ce2127c97509c6093a126c8a512ea138c0e088a3049a43920d4c4e303511c2645287088bb7228c2ed423b914608ea11ac8a5038208d47b242479146091a38cc8a30e31071e45281c6838b22940e2421b914a228c0e0821a83e7070445288a303e517ee45281c10bf508b645281c1045908de0e088a5114608dc8144a018382229411a8f5e81c722940e080e2813722940e0809a825f22940e0812e836b22940e081b51e7508fe005823e848b229445181c104891c0e30787028357183c0d547078c1e1c1a2f3c60f0bcd1c0630787008e7725d439d425189c60942129c4e3210e094a4ffc975217d27f64ba90c093f71d343a7818692cf2aac333439192ce0e4464149f98e9a1d3c0e449f5833a1a024f8c185040a0e8c24449ef839e074c0c249ed9906061c4ea89590a1127a60ed81dd0309273624d8f528b7331ec2dc86bb107e27324f3c4f5069122be4bf88ae93cb1a346b1868a93ab28a4515818693a730d448fcc09123d273e63d86a5139b35142a943a9990610ac16283a8938b3d141798f46938731742d749c1878a0f240c249b7991221dc61b865a8bd3321426985e893670ca42d743af9912195c1d749ad98fe30d43da86b08aeb15d4642499f957a1d74339499d83aa0d2c18d499b92c606324ccc91d0cd5265e1a680df06310e660e088a501361274071862d1dc1095e12b839908312656303900113273f8c7f548599de6216463d4991a02e40643038fe30dd1263e3558d590be926360e58b6e93172e2c426498981d60ca42d7498793462dd24c2cc85078e135c1b4c369067925f62ea837318f925de5c18b7892df141c20e400b914a3b2c4b7800a92eb42d456b90b6914b3a440c58e929147228c4528c8289c7422c84484e312e72ab463b496f838e07123f2c7e5190525b62e585a092d72fa45ec8b1692d32a6c2bd495783aa075c5b84955986a2b445fd495392a625d435149519ce2052c737415b82b62c7a263c4d3098d211e4238c7c929f31ec41f884b8fae212a164c18709521ecc164480f901e31fa42bc85719091de6643818d0ef225840b289e0929b322461b889a9297320c4b387210a11252669d8496928f058c0ae868c928b2e2c1b1494383aa25061a883de927f31ec5c9879706710e7e1c3839e927b276c0ae89d8927731ec3eb88f8873f0e7c1be4939815e028434a434f869e31f20adc15b162d24de64283cf126713d425d48538576214c0c6492f98fa20ec3d48206912b0aec44a4919923231fa48fcabd0cc9246661a87b89127224c4f04909884e062247fc6530c2d024605d809091f331ec41d879103ee34d435245a38b46324a436c34b10d923de41d818c91d343e487d839b21b6438a473c3c9078a22aa472c9550d45090677982411de9077e7a288c31e8d06ee48b8890825f06ec09781de823f0894360811e84ab) (ReplayFast.packedGroup 6 0x2dc2280c50100111bc67fb86f11ff112e625c91411882450a25cc4b918fd17e679f85f899830aec2868c810b960f3c1d284f50831294e5298c80997b322462e8ad10cc1220e1598d3305450bce6428acd1106107210ec21d015e35c44ef42ef85e60bbc0c44cbb990a0f4c566834909ea268c6404cb98ca231045ce4cb784ce213265acf0904d23c2a4e6cc7f1e623cf44e64cb39912189421b860c9963321407584d7076932be64484430cae31c2656cc89086e0ffa638cc8918e2182a2a2c54519a61502645c6571915188e3118374995713e463c4ca994be439a20bcb8b082d329e3f58620994b321c594866899471b9c2ed4a51990e2ca45234493892232f4249415382a605945284ca1990a13ec070833c993f321427d80e10985026e07b8c791cbe254404d4c9d88a20d2264dc6570c3121b607a886c85b313a416c4c6d98da03de7188e3301ee31e260dcf251e72306a21fc657087d2fe60608bf899332cdc8024c9799062a94390857a992332142698c8f81c21a62646c9a91356061a1d8c657085e0ec2645c51d08862302639cc87170619a2638cd210ac1117622e849290d3219c434818698df14744264c6d9cbe04ba635cc83067a0d245538b9b092d31a605380a50d19295e6418a0314ae142a633c715030d31965d18abb16e9318e1ab88eb07bd237e19f88df16b119de3f88676963b2c746b68b1e970307440ec82b0952b133419e44ad990e0e2c2568cd30a89281e2658b80894b129454a8a0698c3018c09e46c998f20d3436442a98cbe0aa262fc21f1e9e3d8a304c609062931661338b58989f1ed45914c4d99061c84624421f93fa087a2edc9fd0bb508be4fe822e8e2327f438841ef93fa07ba10dc9fd043507ce4fe81f2846f27f411b46c998f213e421580c10d92009c1624c4b986a2e72624cc83181e1422503ca0703110e561ca837c988f2b445d08b78988b0d2c189405b81e6016c33d4c4384ce0ca45ac4c3f98f2269e06089a68eb308140c286ff0eb130ee63b8aa50d821a5a61ccc89181e288c3324c2f98f2018444446d984da112c05e86d8919f3d4c2fc8601119d30ae63c8061025128b618b84671459309e31386510886099c30b4c238c760a9255ccc7d0da22ae2610c99d198221b260fcef310ba3bd260dc49b1e9d2c6658b8d7b1631304e2a890da928f43bc8788b3d128d2426806900f01fe2422608c6a51a6a19b2363c6d1107e1b1a52dca5b19053036002818c980723dc3cb81c2807f31fc1a682d5007e0b3a52dca5b055d30061ab86a702b623da5cccc8314fa2e625fcc34d059d2fde035806f0fa21e343d7888a97eb00cc16a4a93816a2a4a16ec2e305ba324a5f9c1d708c92fc63eb8c7a8dbb1ca436e42df98fe0b7c0cb82d297df21bc438818697db4034286900e97d71e44459883b0cfd206e64085dd00c2103a165c357125a0b2a2bbc57710352f9e3d9867692ab21944aa4bdd9736196a5ecc5630c4a19825ebc0c109f21222546c95f151a1a3a5e9cc770ee21af434a47698ed21dbc23049fd9ee20cfc7b741c593fa07145e88ee8838b07147804bd19de63bd47708ce51dbd2f3e8128b9b2045251e877894721e117962f28ba119012f263a7879a91171bf44454659990e1e5c4b286591af613ba5e3c563181211d25e2cad116611a8664386a11aca19ca187c30f19112f0e38a86429783141c1a48bbf81ea31e25decb791aa22dba5ddc1d5063d2ee663c84f9004d2ede2018ab30d012ed682190f920ae439c8368ae714bd2ece642842b09ea2d9a233c467062d2ec664284fb115a10725b3cc85077e2d9a5d7cc7d037a13823c1c25b0f052ea60d48ba7a0d241ac2ff904b0dd92e965d583628a230ca42888314947331f45d1834e82b304cc6418a391812056452d850880c7018c63c4b9d8f6a2e8c58b4b9b888e32125ccc96314052e3e29187d49713040c34a4b8189aa324a5bec32901d60c525b3c4cf0989267e4ad87ca80e32754038498581d626124cdcc8718121d744cf8a4d0f26266a5b0c0f512852d7e7a282ef1e8d2d766418477196e11e25acc315198e0c6a5abcc09168921366448627151d1c365c2884c84971c341258f451e8e3cf47988cf31e5d2d466438c0b09dd2d3634980d50d2d2d2e1948267063d2d1e0088017040a0e7427a8488968b32243238d5f0ca91cee642844113cd17f68068a1d201d094e63c820509f215642fe423b84a61cea10fc21f047527f60e28f02849327f486a4247848e228c1248ff49687091c7f84b37848e3fba128d08304a12b6e07c8ada8bcb2e8c2f28c7c924b03dc63c433f98f60cfc4928c76959b03dc63c455780ee2b32038c0710aad2cd65d18ad112892cc66448269142d28f619488a90631267e4cf8c86886b0ca407581d50f050e7e1e58435073d27962218c84915f2684457491f923e32224e9c9d319111be651786f8929332246048abd17e10fce5688c8915762b5c1f98c86874714641d18750859301cc16446238d72188a4a3c58714791b364f28c8282c709c407c84450d9905760ae8c8302c625244a3485990b23bd22b2c7090ac92cbe63c80b502750a0e1418c7e931f263c63f4b2d869a31fa592cc330ca92c5663c813d198e04da587cb8b12792c2e4b28b8313b12c1e07a86989607321407a882e95ff303c3254afd986e192a57dc86b0c8d)))) (q (q (ReplayFast.packedGroup 6 0x14c642434384ce096c5988c7e80a734742cb80530686082c63c434381ea31e2029cd1d15a2133463d8053122234742cc85e50ae631f43eb85bd04b631fc3b08c8118f203d41ef83570f9a1f541a185bd04b634742668c7f04ce164c2c585508ec331ec488825b18fe099c63e87d7067e164c2c585970b3217944b687b5186a2f1463c815b11362d4c07a84e307be28b40c58357038622944be45bd98f6014c488833f0b322d6463c457398f6014c4888b6118f11336029859904d2237c63c415782fe1a02033c34d01ea0c4a029cd1d15a234bc63d81571a3a31e4642876104d2166407a825b18fe34c41ef87cd0faa0d5c5b087d70bca0d0c68e8c7902ae32143b08d2f04d2166407a8c7b04b631fc69883df0f9a1f5c5b08357125e0d1c0338597041613e42c9858b0b7a23945a98399083a342c0298c091a361e244c285f080a7321c2a28573140e17c436082e9169a062c26684db00a523962f28a348f9b165c07a820b04b631fc1338b6b17891d8668e8ad11a5e31ec0ab8c791a3a32143e689a30faa165c07a820b0fae164c2c585990bca1d846988d2107be0d5c1a6834302ae31ec69787d70bca16642c585931a3a31e464287cd0b2e03d410589a30ec234c469083df06ae24bc5ac832b16fa13e44728b53083a342c3c48c870a8a15c42788d290be1239663d87d70bca28d21a1c34318961ed44d689790d4e229606888f68f131f546048d1b031a1e2469a8bf718cd15462a88c35123e15123b0c0f518fe03041a6864107be31743ad8761190e0b5466e828d19b51f3668e8ad11a3a165c63c8157190a03d41058d2f18f613e43e6871d1a2222940818bcb083a1a2a3e6c59918f234740ab8c8501ea318c2cb820b1a5e31ec3e687d50fae2ac443b836b1a4224bc4528b531a162392558cd1d02ae321463c80f50b3234bc63d87d70bca31fc1a683df18ba28d24d8cbf918fd229663d87d70bca28d23e6c5990bca2d945aa89af13621f341b58c7f01ea34da0abcc7918f634bc3eb8d1d0b26162c640815704ce321407a88a509c6062c17441579902055c6408ab11909055e6428d1d1a5e31e463d859901ea300438e81571a620f7c6888357069a033c4be4c0181ea34742cc85930b2e162c4b68ad10baa31ec3eb85e51a7234c461a87b518020f7a69cc59902ae31ea558c59918f234bc68e8c7b01ea34e438e81571abe21dc1ef8d1102022ac269cc5d50b32164c2cb858b12da31ec2f287d701ea318c0ff8d1d15a2055c6af87b5112e2b0a558c0cf03c9055e07a8c7f0c9203041a6864115621d7c2df81570d8219e269bc34d07bd25c65ff889a91cb06344b888e49a6b1b0434b47858886135c3c24d2f9a3a31f46428ad11a6a31e46978c3504b631fa69acc7d0baa320468e8ad118f6179463c8d2118ba1f8451ac9a3146934c662e8af09a5f09a45b08c5d04ce159a696cb7d190934ae63d86c117160f6a2a2c545190d34a638e8c3a9a4f141c67f4d2381ea15025c7c069171d348607a88808527110c1494d1d990a32242cb8c7901ea150268dc96501b134664b2857a978721d45e14b1d8f562cf458e4d1798f62cac3c98b1d022e070a68ac92b126a213a688c6c10ecd343e55d875a9a1b03d41b24d0b98f620fc35d85529a132cec34e4d07812a0aca278c4f109960cf2682caad0769340e201860a9a03260c66a4bc38e5a2f0a285c2ad0e3a142a67fcaad06791bde4ae86f68afb1c842be4cfd954a25944ec4cfb8342062c3404cf981f622a24cec25b133933de5c189a316f526467fc8c811fda40044c84a43a0be41842558a4309c933d64b28508994b321c4b18ca499e725744bf86a299e32e6452d49698e3a25a2177cf4505de3d1a677c443055533b63d6847a8f9f322421b87ce996b207c35e85f091a313e446848a598f209a44528cb518fe0174676821099d706940c64cb58b2e09a44528c7f0e7622aa452c59713ce22925e7caad07312cce215825893fb08141a449e79736279a4bac865114b30d444d48a3954a27b241bcc3511351c1604686948c1f2ccc59c8c94868b0d140c345cf8e0a0fea2a0c5411909138e2b18c090a7912e622189368733321427c853881ef32d407b839888e312e441b42e7996a03dc5e789fd05cd07065e78cb501ee27f430788a512ea138c45181c108e2173a126cbcf196a03dc4fe824c8dd72f3c375423581ee32d411a472f979e1cba208cbcf082107ce07b8cb503e517ee07b8cb50bf508b607b8cb50459280607b8cb51401038e07b8cb501c504be07b812e893b32d424e41b5996a03dc0da423f996a08fa005ccb500163c5c7964245979e32d407b89fd04890de625c837887f712e41fd4ce7979e40b2672ccb51e29338e65a8f1299c32f3c8174cdf990a281c64984ed098933762b186270c8d336e29e89491812110c522837f18fd10263f58b8318ba2b144d184088f9b317443e887f0a46072c5bd457d954a1f321a2c4a90f662c5a161c57d05860d1230acc890c2a33bc3064cc9876a33242624cd789f603d41a44835916620d266acc3d1739334e0c7868090b718dc1a4454189f2101211bc2b10c19014e2a0885b0a7a014c2a0421b996a2f3c07b821b0dd61bc411b4cd189363cba667cf511e36177a666c42f17b9332e5c287e116e1331e56886208dcb1b9410f4cc595a218f2661cb83158a) (q (ReplayFast.packedGroup 6 0x2cce5998c8489e313c4642475997421d6263acabf19e525d64ba8c888f131e2464146f794421bda2a8c55119112e3e0358b8e984f326c63f43b18762322221fc43f19112a1e1308c8a91bf145c613455780f6155a21ac25b0869220e6508c848ec3351464246d995821d822aec55d21b515f62be8c828a333324642446d84d2237a10ec88318ed025604a821c81b7036c36c439f8a320e7a216c87315821ecc23643a3885a0e8a36bc06318ea1b5a10bc063042d1b9e3738a868f7f134c3df4d59895235626b6cc7d0da624b44234bb5886e324236ac0990da9280621b84d3105d183e30790f083eb2ed45d8415580ae05540fa48178c4e1832295c09d0a551cb639688168bb728042ed4d6b98fe195c16a4ca1877e135c650483181d620c418f48e591ca43ba6a6cc7f187a24b46a64d69925a217c4834c1b990a110c64746e78dce306a5dac0bb0c051a76156875d0d3a0632238c73d203611c46708bb4846b10dc104421f846a087a6b3c273069a17ba6b1c8cd0319357e07a8640815702ac63b4d5d990e2e0c4b284ee93bf277c6b889d69ab7189c559860c906309e441882b1097535666468423030d3556540868e9aa712742eb4d51877e12fa5b3c43716cd353e6288c050ca92e760a58128930330f44c08ad317391a764bd89630d3935363da898e99cf40646734d4b877e24ca6a2c44317891b9e3738f4e970f041452a4967990a10ac26784c2924331445c3892112cd350e73881551cdd01c66448c5d00e12ebe0c38085175d0eee4d183d30775350627a8831080934fe6208c351a7b32242218c709a77069c4844d39906a1ac2674cce918f11b9e3008f308b771b9c2ed4585a1de43c423085870b0a16ea69bcb8318c9187630e8c789a6b0d6409a4d31991209cc6384a5981820d6452c4c8f89f2323a697cacd195615d25e2cbc5190921865598cb28dcf177c373476190c21d82683cd070d2d34a68008cfa9a3b268c1e989331901346e543849b1e9d32de65b8c8899df32243288cee9a27321431b85409a233d9c1174d05990a304e27c80f5040a15d212ac25506d10eee1dd84048abb304c2ae8544999f3bf46714b5799122b145ab444b8896333a67dd01719cd33d66448c0f10e2191a674c359042131860618c6099bb0f4c66d426d84d609b40c24cdb990a110c499c93319090f4e1e98c84999f02f424448a5954a2292662c26d115932d65ba8d5716f1324e5c18abb12ee355c5ba47d593461f52633cc7f04ba066430c48e591ca43c2600c63714c11cde39b906d0e722b9c4224bf9893a3c925e7c39d15b5177e24e85de979713e463c45fda01a403c2fe8a191929129682f9061095612925e2c4f901ea15d25b2ccc51911186e3d68b3d08f50fee30d83fa92b3195c4ac4b459fda4002252ca9b09492cc621584c4965b405c673903e884f4034213900e932326446734afb981233d2561c96518e52ac644b88d6952b0bbc0028a64950f3c947978a871e72333a524cf63043d28b6060803e92fb0e741be4977957625da4accab31181235e46b8ac2928303bc05e8134908b1cf452f884508e123962c285870311236607a8940918f2aec2ca48a5857632d241bc6bd13b51f5655d87d51742355c4bb47d5974216523e6cc89156621323d3cc7d125a24ba1b4c36919091e264b28c0901b11e1e62e8ac50eb51b1e3638c7c8ec31ecc565475995a23174375c7e1146913ce4b28b8309e515ae3c387a70ced0b0e2b582c28d67303c4aa461d818229622ccc0df0652190210dcc8712ca2e0c60e84ee83e707cc10d86eb0b2f181c7f144db89b6324a2c5cad118ba30cc52445518c8a187435944f38f2a2c02276c6e90dd5108e4ac82d686772a0436642e992c62c02168c4ed15290a3652c8c7880e332246078afa80a7014c49280711912165c2a08c7882b309a44328b2d0625020e056869480e3014c63d85e5051a172c2e68c8118fa1f5c03889f918ba28d2038c59718f2162c2c9807104ce096c63f8269051a014c492820b0aa101c62cc8053124a0f7c1ab828d0b9a31ec63e87d70b9632042c9858b0b2e0c5419f832b065205644978c79179e0b4463d8b850b2e2f3c60485cd18fa1f5c2dc8ac500a6249410583570b96320449785930b3232142a084f9168a0d245b58445010620dc43c807106d50b4664385450ae213cc2cb8053124a082c63d85cd18fa1f5c2e58c810b26162c2cc8c8509e20d2420e84450d822e2c17480831a16062c211815f09c61b320acc053124a16641ef8c7f069a31e2041c5cd18fa064404280830eb20b4467d833880e327540388c85133e2ccc0ac428d851a17546408ad100a6249463d85e518f2250c62e87e114690a365688053124a31ec2c9858b0b2e16642f28c7d0fae0cec63c820b051a09a4133825b19d231fc3da8c351662274c58f815b18ba2d4c2a283df145a342c59e8357031a03441b9428d8b32162c2c980530b2e31e4492820b15a21d8462e88fb0a8218f42b3864718fe198c271834d0c82030414682d48ec3165c2cc805318f217944928bcf18f62b4463e87d706760c4c18a8357069a0ca40ff8c7f0f6a225c61a815b031a1b041af433b98fa249419f8d4106760c5c18a8c7f06ae09a43da8897186a07fc1b989ad02b6231a2decd051a2633fa029caa500a515ce05a8188899b31ec1d088d880a7) (ReplayFast.packedGroup 6 0x3ba4667854b093a175c78d822d043e334437242fd8032006c00e82fc92c727a42cc405f80be0f3c64246598cb2321a375c887142607b2213cc77154a1b0434a405f80be32121fec1c90dd5017e3f08be700be109c4b18c8914f231fc568863c80bf109c02f8963143a31dc4888c7909f6018461d86c1154a1c7433c83fd0baa375a50ec51f1bb90ff65c685ab07b6154c056818d12be0ff250cca1914392f9e5668c7900c233a45f34c058d82154a5f3c9631912109c63f8ad10c79294e1478d5894a30af45f34963990a31e42218c8509f603d41a44049893e0124207410f9346043a33dc0dd0cf5216e64282b110b5017e643805f190a31e403084271b8e31fc07a8ce88c73321c4b18a50835f18e40d74a47888236c22c0cc87170a2aec2c0405f80be321463c84431789287e130827680bf321c21389651726017c63b8911154a1b041bd89d718f201842818a53143e291c6428c790a06017c63b8aa5190e2e4c4b286c106f61754030840f073a244425e850d088636aa523cc891b8e266c63f8b4d159a33a202fcc8712ca109c66d893319122e6c6048acf00be2b5c52386470caa21fc5828d0e80bf32144998441088a074466d8c89159e321c604842b173613d44b284270e862d5c562826910fe31fc6468a9900bd244e4898c048f471ef41da464d92161e5c3364581990e1e4c595858086b70d6c3264673910e22422d4c71f0f45109e3398c8481ff33ec2d4842701fe0bbc6514ca5957e35ea555c8f70aa519ce3398c5d1911115e60784568ce7110c339450d954a2aaa1fec37b0a1a0ff2339cc79079e13ec07a83488843108424f4659983a19621dbcc870eba19cc65283b69bbb31e40308ad70a4218dc31e8ce918fd19666438b930cb1050627a806101820d6431b81408a0319742804ddb991221ac607864a8a1b0f6c2864dd1954a37426eccaa50d820dea567cc8717261e34567832495fb322443b8afc9baf07542d04dd5847206226e9cc87170a2b142774c05954630126e7c63709852bfe644886b15fd29b66448a2314d930166298c050ccd37365528dcc8083044402041d989520b5a0e8c1d903a1357663f83591ba529e663c806106b2373a50eca1d192920e635d8679015a273a2a4c85b190905d664283cf1071017e1e78c871726357453c818b02ea15243de805f0cf618c41fe822501b21432326c64d0a011dde60e87769ba731fc329819f059d374636084bc9b97037c6e54dcf98f2140c30e441f883e07325a3cc7900c2195c67480c1168e18da42dc4fb10b507460e881849b9b1b045c58c8d13b1372e0ea83511695343e6468d0e9b932e6c4994d8395b222ba325c64b1b06191a6e3cc89157a18f26e2cf4f045d1e5603b87950f45370e6d58c789b5313d41ab8c79128236a26e0cc7906a22502055cc770e9e02aa3b1c76318fd36fe35e8692977722a45dd4cbd991221dc61a8cbc813731dc724809a9aeb2fa45f1861e992f35d464b4dbda0361cba6ddcca30c02352a2fdcd4b0bf618046514db992ca27626dbc31110cd36b65688dac9b6b2af46d64db3996e321a403cc7d18fe1ed444b85f5100e1ac26d8c3cb12f936be6408ff70bee13b26d6cc7f186a31f43da8373135a225c403c0d1100d1e161e387849b57323437181a30c6d36a64568d129b4f321437f8d229b4b24240d28bec9b4702646c6452f990a2ba46a0852f15b5280e5018a5a8b1b32342c64da184fa35426cfc4f90bd136761ab83de9b3721dc3324a0392be280a6ccc4f901c21a62403cb1f02b6201c0c64d9781662a326cac8a90a21364e6bf875c9b1f110c6c7433b983a0cea6c8c6d31791363e27c8a4e8ff731e43df8c1a86771c7c19d449781b21fec24b4d239a4632126c6c3d718021bfa6c5d06904a11f6621787d883bf077c2e44d899686401269dcd3b17d9361e299850f14c30a145304d7d9afa31f2408ca811021355638e8d549aff1c745408a5486ff18ac217837e8a1b14344eb45a99ff232047f685a920023f8c3038cfa949f195c5274777830e1ddc3c784ee951f158c6048a8e9afb1e640c386d3125a08aa6bdc95d05ad1e8e42f883511210aae15587a30cc631fc3da8b189aef1ed40ad4219843208a268dc7b51a351c5638a8508815731dc55286b7015535ce03186a89a4b34943064ac7958e1bda2bbc57718f935c6097854a9adf406c6714d6d886e3546267851895d3110c6a843ab886e0eaa34fcae90d3d3546328860a97531bbc5d44d1b987a260c58c45d79e363c8c2eb8d1a9a9f4164836462f8c6e18ba2d4c5e119f6339c2fb8ff90dd10b4e28b86270b510a5e63f865304c216a414b82d29a973c6c1168ca319a2176a6a2c07b00ea296a5e1c74d1785350664284f508092ede00b8013176d0eee1dd8c8490cf3504642456b95aa219c2b54bf784ce2df2546cc83153a2a324c2c07310f22fda388c9851909091e388824683df07bc12347198e221c62670c1ef0e3108661bc82188e5f33843974ce599c24112671cce1208507160e28ce4845f3da41174c419dfe338a331cc410cc631fa0fac1f5190931ae20e8c6a92b309844ac486190c23222679c4431a5d33263f98d6c976b2ed46424a019402321211ac235190932866a88c849937353c6444c8f9a963212645cc8f19092bee57d8c829283250463c42d185a232120acc86b02b1))) (q (q (ReplayFast.packedGroup 6 0x1c8463c89250db632aa70ecb9b1c3a247463b8c8b18f138765cd8e1f17262af4605879712ca2c041d98cab191631e2655ccab19090ece4b28b930e3e1c8451f875d18ee1afc49b83b2995732ac70e4e2191522df270fcb9b190a0f1c28c8c789c3b31dc2868c3b07a61b9a70dcc7b0d8224fa70cc07900ea31ec47b86bf0aa5385e511843b1905108e56984229c2b0f4c4d184bf1901384e1ab8351109133ae46d8ceb0481262613389889c23100c30b4e0f8fc21f5c0d98c4518f938363eb8ad117462dda18ec7d703661f8463e834b063938165d0852316e919c65628e0487ab31f45d586c683c331ec3eb88f70ce1000e1ea800303c10ea664184d30751382e1ab892d062d1b3e63f86630f6a263a25acc85096a1b3c13886ff10ad382640782ba9c0f31fc61e880687ff322421b8c8908060ffa702cc0b0cc12bf62b1862515f9380e1e38dd69c0332141e38cb094bb2e4c52e4def9bde32226ffcacd190a107427c8c789bfb32141e78d409bdf14a41eb83d908062ba26d4cb9b0856274c641425784ae06220ffcc7d174607fa232c9ef08c900b601682769b232b446c1cba116dd26365688ba11319297652e8c868f3b0d5c1a8879c8efb1f7c3be4ac7935e2b1a692cc891a4a15826c0cba1190135ee644851d196d305e3b4860e93c7257c4f14b9198f61e0433549158cc630f41878c7e8ccf2a9460b8b91122a199a6bccc5d03921d2a3bdc77b02ad33be644852919dd34ce69989e09adb2b346558698902f32241b0855e83fb37bc0fe40f781ee31ea245c3a509151aae40b8c8881a7041406986aa8f3726943cd48b9893622e463f483380c620cc09a49cb899e272a51bc1c5038e3b2a219cc83086628da10ac2250429356e26b8d7a955736a464249b99372257c4dd8aaa906320c46424bbb81d62eea528c9a31b010ff662e83fc9407320c5528a02907320e463d4297852e32220dac06b14a1016e0e8805a81c7038c0da4809901231ea07fc0ff190135566ad8c888f2b01fc3ca44f3983a13ca698c25f1a612d460398b50979301a45e44c9f8a3a2b5c5d18416917b327c6424183830622f25f3cabf17cd17ee55f85fa8fd31fa46c8472d944a1cb21d5c3ab191135166aa8c8295d32ba46444c079ada321219dc33b19052d9e5b38c84976f01f46a244239442108a2c5ca230b152e560078bb68cc332243308d790c8d1abe3578c7e887b10f4644461986ae1862489cb9512252f0e5148d828dab097c36a4921980e2482169c2d3191113065128bc288e7137426041e183c2417a051c0a308e52c965928c88895f01b40398c89186612ba6fdc01d003209025aec023003e0902245c65f091508360d0820d0d5112663eb85a68713320c1c4849916b933de5d08cf69a6302fc3014bb997161f5c1d340399a62321a012c045004a00e2387cc7901822ee2321c70f0c852f6e6438abd18161f020d7c32b035d2e9e134866317b6182a361c6c30319287650e8c8884a32e9c1284df98f26070a6fbc5e516ed192e3258c889beb322413687ce9be70cfc48883189bd32eac51a43dd98f62e2c36083dc96a331ec20a8b8b1bd1217642e8552939731ec48584dd09a631dc6f586c113f62d444ed4065990a141c0328698938f272c15d89c71699078683084ab03c137c64358c0b0cc137be1e78c809bdb22ac25a4a1598f6247450a4deb98f637a63c589989bcf379c64246b798f213ec03080ca87c31d3c3cd86b707c1379e1e7804a83630aec4d18837036134ce69989dc979326ac0e58bc89bcb0d34455831297770ca45dd4dcf990a13ec6e74de397422aec5de46eb8dd62dca6d0cad70a3a2e844c34d9b914e020440f4c9f89a6327a6c7cac519950b6616c8c7e99af36846424bd7991230d46cd48b19912110c69841fd990213d40fe488798fe221c42f87628e971f8445842a18f1a0a82244c5630c561982142c01700220a1432b84888097335c642403f84b6073c0bf874a804f31e407a84f9088631fc1a68bd71b1e0304013804b007e0622090c1250242070a235cad5174611aa2fdc95b05ad077e2fd81df1945378664280eb1401377e1fb81869bbb2af46434b19975a2c620dac1b5149136060e48b8b1749346e83581a8807b2d3447b402b805600f25a8cb4d057529763cb8b508dd736045b841ed8dd628440f649cd806a00b424744739906297423948cf9e46273479f88ce908706843da82ce88bb2eb468d445388a6117211cc843047231f2561c3d308391b9e4928348843f2b0c64341b598da1c247748ccf1e4a06d4373821e9bab18dc2954db198f61f4c47c4daf8d822e4c4094dab9912189c28b860c985f31e427d80f5185d35fe5528d7e9af72a9c26984969ab313e410284ba955302f45544af5941a2bd26a5c42b1915176e79885da8c1f183c8774d3598f202ec69a405b830a1bfc02d4d0f98ee2a9425e48bd917a1bea668cfe31b5d25ce63b871d084d1ca662e8b348c871ca432144dd89ba25ca5f3c97f0ee919f604e867c84833bcc77a8c7b0c5a31f41208dd48c33030c09a419398fe064c30c4a17991221dc50b4a1d90ee196a3decc850f7a134c21583b4942710545bd47a384ca26ca372c2691365175e3d18c84893b10dc5ee428785320a1c5ac40d78652096c4cb40d59c9231dc63c8e5f12a2352a003c0d501ae001a10fcc6d0e12) (ReplayFast.packedGroup 6 0x175621785d4952b32141e784be952732245118afe95072a944374a558a6614c431b416d9ff2320437d87270b2e2cda00ec01d072e05b21aec5330b36344a004c35d0011291e1a88bba92e313e42208348892330a44b8448d8922123406186630be927c663e8edf0c5a27c251fc8cf1a21128e5c1895b094517ee4d485fa945b049408c86a8807b00f42a94a0b93de31123cacc8509ba20ba051c2c501460622392cc770d8224442868d0f191914b663f80b9005e0b52145c01700223224296828a8bdb06842f684e0897312e464245d789a6175a391cc890c1a2b5c28e8d828df71c8c39286f120090d164d1898308460d121cec4c114a50a1628180c1073a0a122a5cc6d0a9512c64868721183a1e520c1ca0b1412060c25886fa8d0f32044d1868682e72bd450686bd02e527d664286ff097527c67748cce8b13162464349a7945a31fa4cccad715762b446d9485b990a379c226885a92fb2e6c6f347b7925a1eda23dc117024a11ea4b6c51711fd25661e7891798ba23365688ca691273664642475798f213e44d3429399121d5c14944ad895a13a2445cc8918ba2872437c6c1161d0db61e0836c90ab3cf47a9481597163012401cd4315291ea63d48bea806f32047fb85f71a5100be0178037091d16be1e785ae8fb7307c675437f8a1e0dfa3eccc5d1b1d1d9e39087668eb71d74591470d98f203d464246d998fe195c4d846b19746313a1b3cb8506cd14d629a89f08bab194454143c38bca17541e146758fb23222338cc8715761d740c6896118e519ae2158443088e320c6448c5d16ad191e1498c888c1318b463d45d9990a03d463c421d921a08722daca9318fd0ade15b8c7a85c70b8c2e145b190aa31ea1a2cc3d09820d122d7c3d3192516263348d470ce915b63f886d8892b19c464442ed954a0bb2214c5630c4e192a10ec71b04390fae63d878107932e4c3cb8998878b20240c641678c4a059a1d9cc7901ea32121b6c5ab12d90d8e312842f0cae185a161c387148d0b0663d87db1bd50ae62d580530b410ade360866a8513288c51386aa83d7110c4ac41bb87020e520cccc8915a22c920c0c4bd039105e60bc8cd2824705fc4fa411d823a048c448417783e20e9462541739aca276a0b8cc7f0332309a0b6c42f058a12520b5c38512f9059e32882b681a31ac406885f482cb15b486d412783160ce2082cd4b190903f609289d707d61622054cc85015221ac438886f191a2594134886518fe03f46e68c77020a302c05881bb024e2df41ab8c7d12ca07fc6328d5b0b3e0da2093c0b106520c62082c86b016221c44378c8d10ca31fc1348c2119860ca44e140fd92ca373463b87d7036631f41a58a748153302c56281bb0152321405880fd16d20eec32340fd92ca302c3cb8ac5160202a464281bb07a626a44d589a3190202c407e8665190a302c586888b0e2e13d41b4841d0bb103f664283bb016303ac07e87c8815325946058797158a2c040dd850d18ee0b040c081eb154e2a8c54e80a903d62a745518aa7181606ec2868c77058206044b28797158a2c044e4816d020a0ae40588c81158a06ec3cb8c0b024e1e5c48b866e824f32540b88bfb0cca317441783290c122052082c9650f2e2c040b689c902ca2a7455182c3020a1e5c38f8891122e0fe2082c18d168216cc48b83b88153207c41480a9181606ec63b82c1030225943cb8ac5160205dc0938105024e0b044b281bb181623340c68167065231a408f4105992a2cfc0c6871f020a1b3463b8329014a047a054c225190a25943cb83290152047c448828918d2242c48b8b7d0b5e05cc64a8c7d02d6105c2cf8368858705b40b28177024e358c2d941eb981606ec2868c77058206044b28797158a2c04401889302ca07ac093818d0e3e2e1a0f5cc0b12ca1e5c5628b01037607ac38f896518161e5c562875d160106065628c5717f6191c618818118fe1d6c5bd836317e631f2160c0eb190907ae0b68a55112205cc0b482c083771e5c6058a2b173628a464283b3158a2e1420a8cab0b621c345ba8be118ae387407583c512ca2c040b581bb076628a45158415158a2e146558b7518161e5c1e28965160205ac6658c851c3a03ac3868c570b620ae45d58c7d03d60b0c2da8c7f06960ca412d831883d70ecc5148a2b082a2b145c28cab16ea2eac63e8c0b0f2e0f144b28b0102d6321470e80eb0e1a315c5f085b117360ca44e181eb0e3e2244144891708260db45538c8b18f10db64b28db9191e160a0f5cc851c3a03ac51483b314562b14655870d082a2e145ba8bab18fa2f84605832913860f144b282b90f2e2c040b58c5703d6259415c8797154e28fc4488289122e047c2d98b4110a507ae44a8429079106ee64084f5087607ac4018893085205944458119031a1c7c2bd836d0376104a647c4d3023d0f2608c888a878b2e6c1d98ccb195628a45158415158a2e145ba8c851c3a32c464783c9078a32045d58c7d1152321407589b29c3b32ac5cd8c770a1a2f1463c436d9602160c0b3836c99572e6c68e8b9b18ee24743908cab178a31e2665c3b318ba2b1466583d3190a31e43fcc0f504150ece5cd8e1f17262af4605879712ca2c046428e1d09ba28a45cd893709ae134c64083b30af60dec35c86bf13aa2fbc3ae83f7020a31f4448833f12161fe44ce86d918fd387e63b87c9123a)) (q (ReplayFast.packedGroup 6 0x2bea397c90915211c566448a2f136d1bc66de853d0e5d19f62b289f11d9910962128c848b87170c12b46798fb6177a2d1cd6f168614f6378900080ab14f429f80550b45137e26f8c848c9731e402e8210886302fc218867c8b43320c515871489bf0f3c26f85a118f2192c07a873b1bc916862d080f518f116863d284f5079e0d2226fc3cf0e1a0da4458867919060f3c386875f09be31e43ab804d0b4213d438683cf0f4a0d222d0c5a118ba096c5438d5f16ca19242df41bb837627a2498c7a506911d7e28f852115b613d41e7864b040a0d2233cc3cf09ea0ecc20e464b89ea31e4060805d0f89137e26f80f518f1137e27a83cf09be1e941a444df89ea0f3c20e869118fa0f3c5d18c7909ea03043e2805d00c60d343ab8c7b171a347c4588c8313ce096c54383df0ebe357c3e9891318ee0cfc360855310820d24102815703420d3c47988eb126223d433c864b17fe137a066ccc10199123e32b8443091d22c66448657116130c61398a76895b14742d042b798f62e4c15b42e185c2144c2564545863633e41ef447d990e14542a240c586a203120a6c8e5029a11f25e8c52317792e061e9874a8d1b31745b240c5888a11044f780f5088632242158c8300c2236462e8b65042231fa059c0c5016617d22b2c565199e31045e8854a847303d41a88312836f2cac3ae82ad0e3e1a320c7c239031e06da174c18d0eba0ba242ec0a5191d1afe35f885c961b354c62f8a37093630824b3c3d30989109627a83bf12cd0e5e640839708492c165828b0d0d4d22865c988a0948b30244c58a448d1b320c60e868c89c3018427043cd874a140c1e6464d8c9a31ea2a6cd1102d9104e20988f6879b32041e6854d0309074664281d1170203bc1a44c29923a386a282c54b0bbd00262828008841f01841074c27889a27a46864c219e5e177a2facc7f125a17d260ccc7f1e62126c600cf391b89228e4518c82825f04bc6678c4117a235c211fcc8312ca307464b857c83df08fc0f74b43a03a338a59bd01d19c91cbe80e872e9647406c67246fb96861bea551cb43200d292659b86fa845f3d441174a379ea229224dcca371e4d002e51b800a838b07147934971838a3ca243ac1c5001503de07b8f248acb31b42b2470998da1c22097c12f0ac912d606f84b490e72e4c600448d89261232051c0a31905095e12b8c808a5f26e463d428b851614bc6444095812a31da41ccb2318f9175e2eb8c848fa321d44398d7c8ef7004c3bd45ed907231da29cc53919090b5e56982d68af715ec64142cd8fa20b32263c3cf098d0a0e63f80c10505178e4b88c84841308246424491954631f21dec4911911066e0cd85ec86b7178c1ad425d9be2322210ec21d18ed048e12e812282d70ef40b54167885e059a487cc19121d30462218da8981731bc6444a5d94ba321a5e4cabb19ed1b3e32b86ce836b21e40da4a139426322236eca250db914ae077852a865b1cac1964af5888a2bd2211c9a9084501b60368bc896a301bc5a84be793422f9a4d2ca2119491fa64d287e88e5b218c3964c0581d63212600c7970eba259460e8b0097f70e4415c4bf38fc22e2c3754bd7957a2f5a52cc4f914b128fe5188a8883df092c51f81ee8b2b2eac2ca4539878e14e25f5c12f0e112f6e21a8c84977727bc3c145f398ba2b142f94b91839e1e0a42acc7f1e5e180442a436186c226da509cc5d15a2285a4bbcba112ed262e6428bbb17362e441a48a2907a628ac63d8be917c6262c5098c80977703d463c4b91990a13e463c45db845a176a4c5cc7b17d22f8c6428a2b1452262c07a8c78931737f46a083d313152d3663d8c7705260f74437818c8a5710e42954abf982231ea4f0cc7909f627824d7c42b1a5d0b5e4d782d68e0b022c382438d8f620e32506c1ff0559176e6dd85da80830a6c084804093c331e40308d34917b0f4c4d188bd190127266428443126d22be4578c5d15a232142218cbb0e9631ea173c4dd0d31093612682e721ed249e64284f90bd123766798c84915f2b34457875918f522be6fe8c80904f1dcc3b6889490172a9c5528c1b18ed1dfe63e8bad1af91bde2698104803b008c00e469198f201846744389990610ac1c4466995ae2b44323457b983a34622abcd03191113be06f894287f3321c6058abd17b606346b2855682a32afc37b8151115d0cb638f88b515021a4204ac6bd012a1a52149cc770d822d32066cc8d104d001e5b583c707ae0f642cf8b910b360f641eb8c5d191209b45478c5d078e2d4c5b589e107ae0f6462e8c8904da166c6fa8c5518b60f1c4b283cf19022d8c5a98a0d1412213414984ef0cd2202c63f875d07f2060c4938bbb139203341fc875d12ca237463d87fd0efe001c2bd40cd8ec60cb4066857a97772d4c4b28c5d19122dac1bd8cfd154e31dc60d8c7893c325946998c7713c22a9c6448c1b18f12e464548b7d18ee143463d4b87814a308a212cc81084a106201acc790182140c22c803509152d0664484430ac10826009800d04fa082258cc7b516312cfe29486168dd333ec67386f10dd12c8e5d18dac8b4f2aec2d34b0f87ae375437f45d58a52175257ac015002630021d1c3d70745175613385d494272e2c5d08a1295471b1c6a48ab88d7331ec036806917261ae45c84a9d867e242c18c42cd8f5e0b32461c3d309850b9646182e518fd) (ReplayFast.packedGroup 6 0xcee60e8abb0676294c3ae843309e60ab219dcc85051e31e419d84fb17690f8e64181050faa32046f08c76820b041463b806307c63212082cc7f020a31dc63d890b0f2e196421686b90a3a0fcc63f885f190a3044269889318f10fce42684b9190a262c0a383f3030d04166428c771906134c0828c78895f024c35144338e2e289436643f399061c5c3fd402d8a2e23fa00ecc85003a018c1f9802c884b32246198c3887e732246078cbd173a31fa016c02d18fe0fcc00e8c7b0e9a1d3c3608b8b156a26a446e82ec805b0fcc6428acd00c600b21f9c01d190a018c63c83510ece31ea1f1ca5918f108761e38ad8803b087400e8c890eb231ea119c4f5046508766408c8318f2321427a842b19222aac641801d1902321421584f5043a2b34348842519120f8c4358ac30bf50f8e56682e684670f3c20e421d803a32244358aab18ba1d9463d401d96320074643407781a2063200ec01d155601dc0ea8c8518f213e4641842f00c60ecc6e08a910466198c4c782f7034208746d3423389fa09e46d3421d83162e5200ecc8518f213e4641807718fe217c00e842f1556018c4d183b315220f8c10e8ad318f61f845c589ca843b00744d18ba1196a2e2c63d407780ee2c6464341379aa61162047c71307d501de03b8c8304e629da03bcc83003a1f54643862504e610fc3ac8c7a805b31e427c88d2803b3204047885f18fe2d1c047885f18fe195c43582691902320c2178063087e31c41f98563190e2e0c03b8c7f0cae31e453c80c10a060d640c98137003a08740168a4b0ce1023e640808f0e1a37f2047cc811906023c64284f50e1a1d34389842f121a31e43438c7a811f3204641842f1556321427a8823159a1d3c45789af05ce0eec34884a918fe023c3b18b83192612bc2b687c10dae27ec370823308661dd44a98b11162634e23b1c823190232146418dff07a222bc0318c8709ea37046db886088e3436c5f6894708e117ee63f890d18f60f745c586c110de1f0441a818d0ec61c6c0678694811f3204566869118fe320c4d78aab0bae30f4407808f1706324c2b687c1173e2e5c4fd818d12b617ec6998a71142220dc443408f9906321c047483798aa243a411cc81190a243438683bb09ea320c2178b670bd21e545658b4c85e732242af89a314620bca374c6e9207d1a1e3608bb50f2a1a5a2ebcc7f187a1ee2257c82310560eb42c6449598ba1252179cc8918ba2b44257898c811f2aac4868c7b16a20f745c587e1191a023c3758c5d191210dc3438c890c4a10dc63d87e11716185429285271b42320417983d1102d0bce21b82f30bae278441b468798fe30f4407818d18ca32045d08e0518f21a1c56980f50a0e272e4e5869898cb323421b89e10bb21e5443748378bb231923e0c093106d01de03b807b0f81234e63c835911a52d1e566869095430efc3868d4081ef03dc76544d9906a13624f0c3bf0e1a08d20b8cc7f18f205c45a3481798f218dc4f081848fe31fc440b48ff886e189447f49c1802e00544e08cd689b313640c64a09954228244ed4c69955a134c2504b7b974212a45bd40339906288c0194b738fc22e2c62e8b728eef321c4b2877698cb1e545a64a45878e29125fcc61910192f466c489948b473fac2d14a2197422f42047c08f0116154a16bca2105ad2b065fc8d52811b02345604c4f811e022c3374b6f8bfa13b25b2c6b316c92aae5558b1998f61e5c17b4aab990a018c1ab8c7909f2250458c8c83190e2dbc6448aab11de2c646438b6f11ea320c4d18c890c4a321421582670e452aae64082c31556003c201886096df321463c84f91632320c2158c5d16de32045688c7b190a30ae5f38bf5879e2e025f3c3b306912e7663c84f901821f125b7c75918f50b0e29282c2968722b4499468d8d1a322258ccc8500c623cc1ab876718f51ace62e898b0d652a8e13687cc8b472a8c2d14afb8582061a3b3c6c118f22a943e4876701c22e7256ccc850856354231ec2bd0c792a2e1ed84a0856f0adc63d4749878e133c3a442b78f2e0ada50fcc7f0182195c50f421d95160872565c08d1b7d2b0604582a284bb322455e825c95532b0456543f980ee01ec03f83f89523030c4444a4587a60efc6c08b6e8ae726842b94a3b957a29146e345bb98fe3cc424d85ba8ed31da423087710c1d26566b789951685116624d8c5e816b31e463f80b508b1187663c84f90c39115e2ff904b20a504e609c8a3b027900ce22b8c82805b00cc01643cd9902172c1e64a2f90aa3c6c467454998f2321427a85490c6e2aa445643c598f62a0c1e249f198f62e2c6854767921a1d9a3a9cc8519120d243a98cc50d55138603184e088b32fd422c49b798f20d44615496b8d2a033c357490998ee2a2c38d869491a3234463c46d98db231ea3d3c7d30f4d1b664858db08a5b31fc1398c79004e0d3427c852c828f31ec0a38c81190a31e43ac8b6089430a4c2504603817a180a2f0cfed0bc11a8e04589dc828f31e46408147190a14a40008d23088619441ec8bc31c2218ac6414147990231f45d68ad912fe31e41bb8c7f04e61a8c0a38c7c8d471a8c36c896a8d4732044bf8ad90d460f4c6914147828e32044bf8ad9175a0ddc63f8bc317ce320c6188c8686ef30d41bb46d983421b6245dcc3516311be606f88ba8ae7256c37c42d998fe15cc16c475f954a))))) (q (q (q (ReplayFast.packedGroup 6 0x516007877a82871d3c0df41318f4e31f2004c65d001104ae12f84308247146c091406f80de06d2092cbd1042d019609280651912023c62e886b0abe176470b412598f601946448759190103de40a8c7a812310e404840e98a2a173433b40e19742261a049c9a302ea0632032c09314f201946438c85011e03a42c58c790126038407b8093190a31ec3f08c8117162e844c382610cd103de64282750a81024e074808f0b1644bc0a88fe3024a3cbc72f8beb10ea31fc300870b10be321463c80e112a201948638c8718f63b2c48587e117160b24097897110aa1c640b784fb00c204c402f84070126222481a910117e6050c0a2814b0256030c1e989ab13463234472832d1a9a0e741478ff90e2e34ec724872701ee10442588c9902c905be63d80e9011e162c64280e100ca321c64089a317e6150414083d902dd059683a85ff206a34ec6b787330e72018464284fb18f6038425d8631152e1f9482b84710d7e1cdc2ee881b02ca08820bac2bb105105463b08c78824b321463c815101c20492049cc7f187a024a0b7c0db154505466408ba11346054463f885f01d2023c63d8b8b059223d448285d70e5a366c5294151990a31e426b8c1a827f099c6d54131990a10dc45e81750dd503a66428c791906134c60d40e597461fac5bb406582a2019455d813f18f6023c64280e918b60392074c367173e039655d8c7b170a05c43f0890b0f2e214421682610b163074326865908461ae44b28873114221a4540871f02de2c9c44881310b6620442bd843b01d20392216cc1d0f2e242c63f85a910e5054609f808f02e23784641413f98f6019464087e11742169c4d18c8081033f8c2b54065990a10d4032808100be31ea040c08f18fe18bc032813f010231e209fcc89186e2a4a040c08f1902019463f8c8518f6242c3cb842d02a21ae40c3828f0e2e1efc60d40659906180c0478c851906134c3178c7f027e10dc04080648ce30f4c28c40659902260c0328ba1064d18be63c8c8518fe217c047862f15de03842a08c85000e18be2798c828baf31fc61e85d71c11180e0478de102e116a603e85a88103007404044b198fe3cbc3008c00895f0f2c1e8881687ff305c3b5876884671c3412c4117990a1c34119408f990a045c63d808f0cb2320c1ff875919021c3411943ff98f60ffc644808f0cb2320c2698c1b18f10ffe63b84af16310a0664283d70bc5083e3868dfc811f023c1078c5d0ce1083e1078c8318fe180c6bd8116811f045c1408bdb011d0a0608b84af041e320c63f8a3b1af5083e04784f318f1023e6428c77121a12bc0478901056d023e0478c830f9231ea047c42b041e045c25784df190231dc48683b318f61b0433c869909ba0a040478696841f31dc48684af041e240415b420f98fe217c1d984af1822083c1a484f918f1083e63f8c77095e045c1e983c7096212bc08b83d707b20f4c1d983ff18f62e4c10744b1990612c43908aa50c6a15ec0818a328223321427c834911260f5c0888dec895f045c64384af09be3204317875918f519e627c8c78895f31ec317867919060ecc08b8c8504661d64640420f98ee045c59986c1190a08cc640842b1216083c435891911de0f6a107c4af18f106fe3ef81be817b02f410746798c5e180c63f46778b56380a338c8b1190918be08b8d7b190d02de63c80b7029e04ea30cc0a50751180e62e8b648bf719e4651456b9fd600da13acc8904ea32ba279cc8501c2249a229c0c3110d087610e8c8485032ab426789a1133d04ce3f08b8b16f5045e1408c89022e13cc3868125990a110c27a84bb07a20f2c4178c79136e30bc1a88111017a27bc418411789e61c3463d87e112160a046448c77190a36dc27a8443154200741a4879500da0f4c4378b8b0d821bac4ed89d9120a1f0c3e482930d2e320c0c6871308a615ac3c884a9030e204c4ad8133022e04946438b1b0cc631c2082c8db183e04122d7d04b0b5d09de64284d5098900be05c802f04ed114e6448c85088613d432883a50e1a36dc41784531a4916be37a853d20ad15b682587350e62415c23190350b4514f6591853d166d13f663c80c109f218ba279cc7b0fc232045d08b8b1332261a257c433124e137463b86c1094112960778602892b39c47378d430ee61292219c4f9160d085e7fb8c811b12085a19dc3d30dd50a06140833b0e1a1a42205c443088e1d0a140cc5d19022b443a38c7a823332041408b21162e04644e3433b98fe0cec63d8c5d16ca320c63c850310d62b4461a8ccd17022f9a1f9c06d1af10f8e3f58d68867731746408ad1174231ec4d18bbc85cb268c6c8425d9e8e0b947a2402380460084397401b80fa01fc5f640198032006c39742178bee35ba10acbd7191105c6644886b092904fe6448c3504b9041660682408127175c30c813e8117024c04589d68103099c040408795ce44bc422408198ee04143ea8b8319020f8c4b28c85010e336c66e83bf0b5e0f44257882b18f205c410b880b0d661b7c6dc840b0102085432c80db0f99021e1f18965020a1f546408b8318ee021c1f98c78810f0f8c08287d5190231dc19d8087010231e4441880b16150fce0458093190a220c27d80e1095e277c1e9863081cb321443080e514010cee2118c8512ca307455d8b8310d231e427d80e1176a0cec3c7867716022c240db85af1939) (q (ReplayFast.packedGroup 6 0x321418a815709f203d4237846909920a041ef841d068e0d541ec86ff115218a40bf8055054d057e0ef807909dd05464b28b931bb104ae095815102be1f54640415198f2320c1bb8c8902be04ac6408c7d085e0ec463f892d076231fc644862b190a33bc27c845d175a1ed40a8826904d61e7c68985190a620aac0f8848d08b60df20a8cc8902a218321bbc15f025632042048c7c854710ac3a44233990a10ac119415f98fa3204151815f1912099c641812b190a1f3c56b8bab1346126463d42a382be320c63c8c89190a099c3e7853306ed02be05782a286732e143eb8b7682bf320463e8c7b081a31e40af821d1905057e6408c7d02be103463d415f98f2057c12d8c8519060c54033415f98f2320c0af8315990a03d42e2828113d1057e64280f519060c54095833f02be31f43eb8c7a82bf321407a8c8302be0f4c27c841c82bf31ec5c98c7d18ee342c36089cf0672320c0af8c80862b0c5413282630dfe13e420e415f98ee1b045c9879310a62824420883d18fe2eac562894518ae31441d0836f17fa23140af8aad02ad057e3c98c770d822e4c1bd815f0d3d055e642842b036904ae095815704d2321c6408c7d18f632246418c85195a10dc3558bab15ae268c20b412b98fa32040958c770fd2055c43f8d6114a231ea095c12b190a2efc1d142bd90f60af41b5412b990231f4095840d18f50af64bf82bc825704ac64280f518f10dde2e28da6825704ac64242bd857a09f65d683768257119c6438c83025609f2233cc7b18ee1b040ab8c8318fe120c63c842b08cd120e63e8c7b1902268c59a44679b0a2e2c63e8c811756320c2688281036a17141bb84dd13d21ed41c18c63147110c607c80fb10c1055e0ab8c8501ea31e211acc85078e08d20abc1571906321427f84f918f10e8e64184ff179632121c3cc5d0abd055e64384311af60e1c0ab843104fa31ec3ac8c8084fb31f464090db1fc63fdc24d87091e36071416388cf1dbe3b2c2a58f2318f618b46a98dc5193240dc2fb824b0e321c9c20890c7190e320c63b8f5b18be02047f5903f04fa412c2b685af08c630c4829823b1b1632a43a08393219e41d44ff439398f61b0447490e306c2086411485e721ea268c3eb8b8b21de43c459a8a091672315c628860f0742246c07b427d98f20d341ef8c8503b6077463c834d0a5609f437f8bc10906018c468438782ae10c463b83a304b631ec6418c8118fa119c63d8911190e1b0463e8c83190a12dc63c852b070e0e4a25bcc8118fa0ff463d44678cbe0ff44968c79134e1b24642439382461bfc4b78b8b0726120a1fec7e9175631741fe874d0c7d0e8e0ab8431190604ac643438798f61b0463c8387190904ae095825b190a0e8c4f4806718f10e1e0ed81dd190e145431d827d0a562c3c4f483870ea2155429f8b8b024d055e2338c810862321c6418c5d18ee31fc63e8c7b190a10ac49687d302621b044888af11bfe35b463c83d307b20f5c26e85c5115227a40c286290ae2068c0ab89fb03420d7c25b457198f631f43638b491a15119e2188467190631dc63d86c109a22db441c8c8517960d5c21583490b3e0f7a268cc831902321c4d18b53190a10ac5e58c7906921a640d486010b1e132426889d907be15c41c8847c8c071ccc4ff8739049118062e283a313d113be78d8ca31006176a233cc7d18f632044d18b348863320463e8431081a31ea218cc8718fa322464089a318f6327c65b434b8e9a12a2163c7090cf9093663c83510d6d046e20a85ac80cb3214300806501d610c4163824d18fe180c622846704e222b44998369040a046c570424d849a3224607806501d625d44f383d1079618f2163c06501d61804277834b058d13be2188c7b190209346448c0f1716019463f8ad1178625d4515841501c213bc63c462f8c5e31ea31ec8a9136518be48e80f68863320c2798c7880071d04218836721de43c410c8587000608a2301c26f188918060e981cf190a081468e8065190a03ac0e781d3040a180449987a31159180663d8b8b03ae07541268c89074e2e84640424d80ca2624642400b849a002a2fcc7d71a6d177688087008b9f1ecc4c745cd83aa075c37545c1934622fa2d9c5c11bad07865c581e08357431c0d5405b889a016a001c003096116a63c58abe88671ccc6a78438838307044a38a848357433c0d540878e62221439c808688631d042194249a19e09241ce88e906ce10c22b5c229043106ae8638c87073a23a438081c1043206ac27ec74107f60e6c86d44b193fe1c0486788e888e3433c1ce443b9fee32042fb872688731ce4573873d195210ce1b390f90863086438082288493092439f442d849243a21fdca5f0e7d0e7652f90e886f34164837436da0ae1cd2125c87504950d9e896870286c344b43834229a25a173a0e3d12f0e05070689785ce8353137434c400b838226e40e38ee90a96310479185f91a2232646b7905720da2b9c52f90e71e72317c7f5900119f640fc82990690352433c87190fb0bce0fec005824b0e32292420887310e721d040d5822906f245621aec4cf18d1044665f8110836f06dc64142e185c2321a017c02f18fd0cb66ab87f084eb0034530425f8c7a3222110c361191106fe00884fc836b10cc6424175938232120b7c7d71bd105963af8c8282a314c41ae414b8a2a0db2054cb850151) (ReplayFast.packedGroup 6 0x3b2c2a58b0d1b1204dc4c88fed198e14f42d78d8506da2b9c11d83fb17460d9c02a8219206a08a481f870120a643e41ce90cf13fe346c12e86ed092a07ca0a6cc83083a0f4c5d18bb8826f3c6c723854b0bbe057c63b40b5990a31e407a8c7d174602d422186e3177231ea05acc7d17462b443848f1b038a0b1c1548f5b03de06544678d1102da321463c80f5001631ec02a8c83206a104463e9101032a0aa401a8c7b0c5a391c78d800b00b230d43da8ba315a2056c7978709038a0b1c4678f5b1a22321463c80f51cbe13d483a8ff920963c8c76f8c771d96152c58685df1b12077c4c88fed0a7a0db40c19035009e107202acc8509ea1074027c3d3082d00d61548c8518f203d400584f5190e096c3ab8037069a030418c864b06420cac02a83a50cbe00d424581970a26013c28d819d05b60b8c2b74055832a3fe472387091e36071416388cf05523d6c6888f231dbe31e46428ecb0a9631f463d862d026e3624005910100b2321c12d80670fde0af444f8d4901ea0d3410880630c9600dc0f7816d1cbe13d483a90c718ee436c5688ba30b6e05dc0ad86a90b9220fc2ed858513223fb429e86f100aa195c22581ea80b31c240e282c71eb607bc4678d1102da321463c80f520ea3fe48638c871e463b7c63e8c7f1e620a9c24d825b0eae00dc1a68f3921b6317c63d8ecb06323624316854b06420cac2dd89911fda14f4378805900aa110c32b852c80b331fc63c88e5029a02d402c850085bf31746428ad112b2285c5cd804a857b31e407a834d0422018c42342a998ba31f43f58cc6854f31e428183a518fe096c32f82a9069a0304222864b0a69065664382a7001631f463c8c890c4e321422183af18fe13d407a804b196e219c0dc83d115ae2d046aa8cb9032a25044fb897f037a1e72153cc7d081a31ea12ec25d16be290a0c1d0db2096431c0c18c868257142c0c6400b98ee04ac00582a7190231ec0a88c890ec231e2153cc81001632246438c7d196e268c64f8c7a84930b7c1244077919201da129cc7d175a36d2127cc530ccd09262da872e83cb31ec765862d0a09060e2d7903f20a6060a02ad04b0b5e0db421c400b8016317463b8c81025631f463d89110fd23744528400b80aa31f463b81e5190204ac0058c0904922da43f387ed13aa2a944b285a118ea061a124cc7d049232040058ac50b29092663c8c810256002c0f28c8518f631dc0a88249054e015463d812b049231dc0058c85190205441e3824f01ea16f412942a7990231f407a8bc50f4a0f7c1ab8bab16d62db42bb4253981231ec0a883c70ff233c463e80f5178a1e941ef83570fae24ba124cc7d190204ac00581e5190a31ec63b8151049e094c07a8249178a1e941ef8357054e3204095800b190a31ec63b8151049e03d45e287a507be0f1c1ab85410b7a1fe402a8c7d130a30245d68abd186a1ed44e9834f0da6295c1b580d312fe1d6a153cb6d07a909f663e8bad0f6a0d3a129c3c70ff203d445d84f9186a25fc2028575123e1e9443d82bd07be20b4369879c84930d341168248849f04ac6428c771902002c63d815101ea31fc1a68537045a3412124cc7901ea14dc0cb422d83ba03ec1ef421783b6048a0f2c00b157a320463d816f18f9065e63c834d04b6197c27c8c3f006e030410289cd0ab213a416d819704a5060e39c8ae719521d0421c836721de43c410c8587167a08a452184b0801731f4640800b081a31ea049c39b0dde0de457388df012617fc3014093a09615b437687391a36092201bcc79069a03d4387400b990a002c07a8c78801731e402a8c85001631fc12d8c7d18f61f5c0958c8118ee0d340338df30b3e16742c887f903c9002e0498c8118fa2b4413e89790f6a31ec3eb8bab1572299472f8c791a0232145e58f1b1c8e0b1c7918edf1d96152c7ad862d161a30d458f904b20ea431c6438055206a04ac63b85f7171604842e484e5045a36ec7f68037207e414c4ff90cf00160f1c1538bc50a721674290820507de0f7c0c18a688017436c83a90c72096391c3848f1b038a0b1c7ad81ef119e344421d8055206a10447918edf1d96152c63e8c7b0c5a2c3410b836d0e7222145738ca90e8232146438ff7190231dc7f1839300162a1c797418380c61e72049cc79190e145464280550256320463e831518f6397c63b812b190e145404982a700aa40d482590751902060c8638f1b1c8e0b1c7918c7d0c5a3d6c76f8ecb0a962c34040903f20a627fc867839b1fee1c240e288cf1a2236247f18feb0b5e2b9c21688e9190a237c0f7843b0822085c1b6873907f60d8410c82290bce43d4379824f0dda334455289a310de2e2c36087d717562b4461a85db0b9204842db83830d610c5663f825b069a019c18c87ef0b3e164419f87f903cb31ec63b8aa50d822e2c4d18d2b13e2049c18a871d12e6040c366868f0722138a0c1cb8b0d822a9463e8bab0fae12442b484e51a5624bc48d8923126a043a049c12b190e145463b82a7190231f43eb8bab15a228d46288c5713462e2c63b86c102562a9461b8c8710de376440f83910306260c35881210af2024c23e872b0b2207941ef43158576278c0c642a7990a0f1c5e283990f4a0fa415c426b855a280a02acc7b00aa31f42068c8080ab015410e8c7880ab32040958c7700aa054463d405598f204ac2e28c870c76))) (q (ReplayFast.packedGroup 6 0x148a09bc1c50495049e64283cf024900d640c835e800732140058003006a0f3c63c812581ea13ec20e412184b614ac4f48066816b02d40aa8188806b000c64380351af503fe2278c26819b076c0ee885a806b3214641800318f203fc63d8c87006a04840058c7d18ee379c07a87d70d822a941e785cb074a1e9439d8445019a1e9407a8c7d0fae13ec1e78b8b1756268c4ed8a0f13d6106c02e8205115205140d0819b1b3a0d3a066c54f03fa0f3445480630346085c0a281a1024a31dc3608aa5122224b468783dd06be0332092c3df06ae211a090c00b190e000c01a80d38a2a034c0a540ff98fe000c00584df190d034e0ed83cf09ea1e941a4816b15b502d663c814f165d024e0a989d6806b024c0058003190e31ec01a8c7718f231f4568817718962e8c3eb87b5186a321427a83cf19062a546f380f509ba1e941ef8357069a384c2708a3911ae034c4fb871d0b06103c1c880528127002c0018c8718f600d463f825b18f201666428de7006f1e94033403598fa1f4c26f8c7f186a1ed443b892d01a22e8c5688ab0804324a41fa400398fa000c643800b009e31ea001c00318f1007e6468bb880070164643800311be3212001cc7d0016321407a84fb18f6049463e8c7b0016321427d80f5000640d45618ba31771000e63b8c7d18f6048c78d801f1e5e00841638f231e72000c01a8c37144600dc7ad8a370e120714467822f081a3fe46c4800b220201642ff824b048e1bec05a81211fc63fac80080ff0a7a3b2c3eb862d20ea32148638c871dbe40fc0498ad11746331c2118c9b1772315c4d58e5f06d604dc1de8b6e824b320c20e83d317462ee2091c7d7123620f407b41219ff2321427d80f520ea32841df84f105fa133c26a9035024a048c81f899119463d147a382f5138a2d7c090412387da321c1cd90c708660e940c1412185d6170a065cd6f132a008c00c82ef18bd016663c8c7d18ee000c02c826715a200d461b8ba30f6a2c7c6bb801f0016321407a84fb18f61f5c5c58bb91aea331c09083d315862f945e683351c0e296c1ab8df313e102e662e88af15e10166001803518fa2b4466a81f11a023fe43da8ba31302436c78d82c71e46007c7978f392202431c643800b0e1207144678edf190a41d416f80f509f63d6c0f78d1102da31ec31687d717720f4c4d58ac31cbe0dac64190351c0e17fc208835703ce3b2c0108137146e2644092903f086623942c280cb107e35ca00fcc870016007c63d8c7d1746016200fcc79003e320c63e80b90015007e63c8c7d001600d40018c7b18ee0d3464280f504b637cc36087d71716154c41e8d0b07b60ab40938c37144600dc5528ad1174602e46638c9b082e09ac62b801f1c2a158c5ff84cd12be25ec50889df1a120fa41f6853a81732e8c64280f509f62b0c5dc8c7a803f288c5d18ad1190a096c63b834d01ea019c18c8c7b0fde0cfc20b8cc701ee007c62b88f717fe25cc3b583a0806f317457889f91115000e78d82c71e463cc479c8c7f0936000c62f8f5b18ba31f43f58cc680433b7c0f28c7c803f0f4c3608b8b190a1f5c1a684fb01ea10746f98e1907b609aa001c00b18fa2e8c0018c7b18fe0164643400380163c6c1638f230e1207144678c190496091c37d8c7b18fa10347fc8d89016a00dc7ad862d1dbe056c2dd8fed132214f40c78c7d0c5a3c6c2dd8c85081a3fe463b86c117161f5c643800b0006008481f9041206a007c7f183bf099e12fc63c4021990e0e6c8639075006a17fc3998739190a31f42068c7f04b618b4880800b1a9e2b9c27a83fb15a22e8c1b3841704320f4c114870121f20e7486789ff017231fc32f8ff902be3f8c64284f518f200841f68ca081731bbc81a839f085601542628adb08de05fc09183011845000e01a8a2318fa10347fc87d700162b446198ba3198e105c64d8c5707a6000c81f9035190a10ac0258c78800731f45d1841707a6436c8639075006a17fc399873918ee2a94642862d18fe126c7989101190e002c78d8edf1c8e353c2198ae721de43c41ff8ca9163a161c73880031b4a065464284f521e243bc59d86c1136a26f45d98d4508c2251c47b86890172018c3e241959fc613b437790350856012c72e82451d95063e6418ad11746105c1e98c85001610ac0258c78803f321463f825b18ee13b4011801909d231e41a680f5003e07d46f9872f0a2605fc0c7855283070fa41f2855d0831057e78d85bb18fe096c276824918f1056e2a58eca806f317463e8c7b0fae331a010cc7f04b6197c63c80370506269c4d885b504ae156c170401f98fe0d3412d801f004216d466c82d8806b321c0058c7d006a31ec027cc89190a2e8c65b8ad70a4a149c56d804f1a8105368638c87190640d4092903f06da414c39c837915ce06ac65489ff0e82417c83084ab038e2a6c0e08218816b36f437886071325016612d8c850886195c46085250a4e2b6c6a083d3177100d60ca8ff92202002c78d82c71e461c240e288cf1dbe31f463c8e5f05523d6c0f78d1102da016401a8f2f18f618b405a8411206a2ecc7f18ecb1932152c09b86f1161a3fb205acc7d18f632140058c7901ea13d40a68c7d220206541548035016a31ec3eb862d190e321446f839b1e5e391c78d800b00b21c240e282c7119e3d6c6888c7901ea397c83a8ff92096431c7918edf18ee) (q (ReplayFast.packedGroup 6 0x13ec11c83510356101c0d980f283c330f42e78a528383013401281c10f9231ea0e0c04d004a31dc0e080ab011e1d342548ca718f9070649283bb190a31ec5c58c790dd606cc3eb823918f901360268c84836331ec360886f03c1013663c804d079e320c21b804a834331fc63b871b116a25aa0a0cc2918f502f663b8cad190e009463d891d1c3631f458c8d2118f10136642814118f62e2c0268e0d18fa02f463c419398f631dc360891d127e0adc63e81b3047231e20b6c9a3188d050663d802518ee2474641842f0282386c3eb8c870c4a2b8c3104141990a31f4641804d02be321c6598ad7028231e20afcc7d004a31dc63d891d056e06cc11c8c78829f31dc360891d18f20a4c4848925136d052e49c818c828308e40a58c7a81cb0f2463d402f811e31f45c1802e809b320c6428437004a31dc4868c7b16a20bdc36087e1171622342ec86eb135227ec3ca8696805f2aec072402989ea31fc32b802f050a01840c98c67143e05046e7804d0052171c16e413792d2320a07bc7cf14aa1072078cb2b19d90276641898b02c9024e37f809d1b19021e41d87930fa636ba012c0250342000c63d8c77010e320c286815107a60a2c6404087804a0684315842f1a4900960d08c7718f61b04001802505ee32143c68725190610dc3e78087159a27ec63c895b0946070419a8c810b361f52043c1a1004a32140018c7b18ee0bdc3c6872519061f3c21b8093010e1f54640870d0f29024e012800318f631dc17b878d0e4a320c315818b0fc2244407b86c10d261a5c05680a7169a0a9418183ba804b31e463b8c7b00060094642850d07a603d42a0402598f2320c0128003190a31ec0498437124a2aec5c986e30bf231f446c81b3039e038464080b91761024e4928c79007b049c4a1800a804b00f419f8c83034232143e78c791a4631642e28024807b320c0018abb034231dc63d803d190a1f3c0498c83007a321421b8c77155a2c0c63c40939902002c043819d036608e463c4087990a14c4299859b15b60cd201ecc8300062aec0d08c7b172631dc3608293190a0eac331816d0342320c64280030756198c01e8c7d20ea3b2c770854b0f9e3f8c3848f1b026e07142b288cf0e323d6c6888a49206e104431584e721b63c8c63d80870342320c64280030756198c01e8c7d0c56053c6174087a09613d421f84631e5e3ce40af85a30126440404380f1218905b664089a3174206c40b9811314dd024e298853315b605b201ecabb18f61f5c63d8b9318ee1b0401e8961012506860d08c7b03ce000c63d820f0fb21c341dd41e78eb232020d0c00318f631dc63c81eb190a31e40f88003190a31e40f38c7b086e012c1e581a083e332040ca800a83d7320c28683d31a4507a62fc8c7c834310dc07a86e30b8a17e40d08c7c83cf31e46428b61001610dc6f341e5955e0d92015c78d0055077e19f891116b1071e641850d12ca2a9460485a1191903361e780cc83831b8c3ca87ca8357113422781a193de08e20cecb8b01c1000e001810718f21d84644403f8c4e00fc4b6407380e628820cdc3850a3e0ae20bfc17f04c61a02015c7dd00dd000e001802b0eb231ea001cc790056000c642819596c2268c5d0814c830331dc5528c5d0d8224443f087470302268c5b98b8b07c1063e43b892d07f905360ca8c7a82670f4c1a4410b8a3a1852040c0810299041e01581071346321c0018c8518f2063c0cb8c8918ee31ec1ee86c112221f845c580e11b422b5456989fb09422a9464182671965041e63b819b154a063c6448c85190e000c0158c79032e31ec3608911097a268c17b83dd0fc22e2c1e284a105e225cc24080cf0e9e27ec0998107021623c42008657061d066e0c78c89190e321464182671959065e644862704ce31ec46c8b8b03ae074c0e78da1046d063e0c7802b13462e840018c79032e2dcc63d419798f606565c580ed03ae0e9a0c7c02b18f2000c6428b610eb231ea0c4cc7718f61b0454541838d822082079cc7b18ee2a943718df301e603ba09fc13f191105b61e7841c82d7133c598415f98be271478d8b0d18be22e4082403f8c0a00fc224844f15b611920adc7f3065905564d482ec818b3214062804a81df31ec5c58d2b078900ae64080ef005632245508c8481df32040158003190e32140aa8c81000631e464280c518f631dc281802b1912321c078891101de320c5528d5707ba2e2c38683490ea60eec1e58527078a03cc2a4415598f2031463d850301e2055406280ee82ab320c02f87e117160cec5f340f38eda25ca077c50319120b0c07783490ea60f44559826d094903be64480ef01e609b46aa40f1991231e41a8826701721f3407881d307bd054e63b82f718f603dc3ff8437158606a44048b4c82972e2c0a5414f890e12142b0402b9902000c63c802b18fe32140608c2e81db236464240bd97162b440a58238805700ac63d8c3518f2320405e887715a231745ee8c8509f630aa05ec003190231e41a880b9017a31e407a8c84817b0f7c64281cf13de22b439d40b998f20d4407680bc805700ac6408c85000631e41a8806101ea13ec62e83df03a6073c15883491b8222b2015cc7b0006320463c806118ee099c1a88c8501ea13ec5c58ad1049a052c11c80b907862fd40f48223093e0124015414b81ea074c0e7895705621b8a0a2c87d10fe) (ReplayFast.packedGroup 6 0x58c05f845f091d01360128c7f00da22cc0268027005a2f545ef8be518ee0fe428e80ad009a021463c40ad990231ec48e86c10f22084c64185d508f6186c078866f0d4a31e45c681b3050e0cda04ecc7b190e1a845c983b880db01b40138b6b009901b60568c8118ee31ec3608025123a01340368c7918fe009c0168bd517ca32140a38d2101ea13e42218c7d035206841b882bb13b62d240bd8c7d190224745ea8bdf17ca2f8c5e6809d031a23dc24886d10d121fdc41686830ee21c4c0be8672815b01340428c78813b35dc0b38c830e4209fa042cc8501ea37f2036c04d004e2dac63b802718f200940168c8700da02f463f8bdf17ca2f34042802d18f2013463b8025190e01b42178de6810b32040b98c7b123a29743cb896109b1013663d8b8b18ee1b04012891d005a009c6428c7f17aa2f7c63c809d190e237c0268d2b07721eb45ad8b1e809b31dc013802d190a009463d891d18f203d41dd8b8b088606d4556886f17be01341ab8313036620240ce83a7031a32045d1814f18f9013663b8027005a2f94642802518f631e463f892118ae1b0407a83bb1716110c0da8aad13b607b45ea86ad135a030c63e83510472075c0f183a6805b00b4026802518ee31ec48e8027190a32b46418721084e02c463c8881010a0d5c189859f1a4502166428c7d195a320c5528c7b123a2db45b580ef019e1b3c69e404d804a31dc0168027190e2db4072402d98f231ec63b8025123a00b44d18c8501ea0274643804d015a00b40268983174231dc0128c79190a02746438c7b17161b0448e8b51047206ac0eb83db1b4232cc3068c830ac61c8455287c90b820784157828f010a29ac19340ad98fa1f5c49d8c9f1966320c3908aa5084e03bc41380cf016d013601680ad1742436c63b802518f2321404e8c8701ea41d47ad8fe31c8e1c24765856512e2092c6708c7b0d8224745a889a32202412c2218caf09f234f463f88550352198c688886f149201340168c77190a31e4012809d032e321a026cc7d1dbe06c420b862d1276327c3da81a11cbe0a4c4848ad30b9232cc43180e3206a2ebc208845503720132056cc77004a31e4642809d190e145c574409d82820394017c1eb18f900b66428c7b18ee00940168437013a3204017802c813b31f40a08c87196610c464f86e318f100be0178c87196610c42938d41017222b2017c02518ee05040af402d804a31ec63b8c811906078463e8141009e321a013cc85005e009c640802518ee027463d802d02820bfc643851d115e2bc43e48c7f06c6320a016cc77013a0f7463b802f004e320404e802518fa023c63d86c110d6243407b802f004a027463b8c7d023231ec0138c81005a023c09d8c87028e1e040b380ac81ef007407b88af028e1f24641843703020b040e087131462190c34b8c7905762ab433882bf01ea11ca0e0c7810f36061a0c0cc81138e2d245aa88a682db31ec3dd89a315562e2c3be8afa815b31ec63b890d190600cc3908aa50156303c21389ed015a16a209dc57307d50466047886b0e9a28c451f880d18f2030c6ae402d811e31ec4358c77121a17cc0c0874713461f846438c8317d227e4483802d155631fc54483f281ef023c6198c811346023c63b890d003a22bc4c1816d17422b4408c409d805e02742218c7b18f203d427c8133166902f655681568067320c5528032813b31f404e8d2118f102760138c81005e05b45c58c7a80db320c390809c805f32140368c0b18ee0094643802f163102063e7859b01ed01b6040802f004e32040128c7713ca04ec6388caf0ca231fc036801d18fa332405e406d99022e844c18c7f10be31c433189a318ee243403688a7064e0d142eb8a6b19062bf43918ae311da04645bc413b805e009c64087d5190d02060408025005e023c0138c8118ee31f43f489e518e232bc331865118fe02f46568c81011e31f463f87b510be24b406887b91346023c63b8c8318fa32043f480bd175a229463e892d0f6a1fac5a78ab0817b2434653834b07c50206012802f011e009c6408c7d190e1fac5e4402f990a02046bd802e816f31e469e84f9090e1b3c1ab813a810331ec0138c8105fe31f45c589a318f2173411c404d9fee0202017cc8518ee321c0138c8118f6054464180bd134625da013c027004a02dc02681c1005e162c0f3402f804a013463b8aa5016e262c3908c8715e6009c486802f190e259463b8aa50e42227404a82ac805f009463b804d016e262c643857d004e045c01741e7811e31f43f584df198d055663d86c116a22e2c0aa8186816f321405b8caf038102de0268c87004a009c0558c77121a02dc6438965183a31dc55287211706108c04a8abb0b121ddc5128d92816f083c0174027990a02dc63d804d004a31e40e08d0d036613ec63b80270f92249448e8aa503c22e2c6958c7d1a1600cc5618b34816f013401281c1195e196463d4027990a31dc01281c1009a31ec3e489250d2231f40a08c8718f20d34390891d084e140c05b86571162079c01341e1804a31ec63c87c9124a07840f5c1b30471079e4c58c0f12a907060e08c85079e348c63c41c1809a00940e087c918f507060e0892518f62e2c3eb83bb0dd5078627d8351035603cc20341c198ee079c642804d038231fc2608025015631fc63e88f3185e030c0f041e798fa2494642804d18f2)))) (q (q (ReplayFast.packedGroup 6 0x31dc6418c0f0e4202ac5498a230cc21b340e489f914c6203202cc86b18ba31ec5a887e1171612cc2ec89fb00b21d945188bf880b321ac62e8c7b16a21d946468aab07e501360108003004a01343ea8c8080ab31ec3c682f6809b31dc0038c89004a00840018c7918f60bdc026878d038d013664284fb0e1a31ec56187d8804331ec01280211902001c3ac8c88807b05244ee40218042041c0128007009a31e401e8c89190a13ec4968c85079e31dc4868c7b0db21b043e983b3083a0d241a08c831736303c39080ab00be343c366827f084e228c08187af0d8500f66428c7909f60f3c00380250042041c01e8035190501360108c7f09be321a01ecc8918fa023c5118c3318ba2bfa010c02118f500d664280f5083900262e88008806732246198abd1812288c21e4021990a31dc0108c8102a2320c2158c7909f200945c986c1006624941738323007900ce6428c77004232040a88c83085631e427c8025006624440438b9301ea00d2010cc77022e320c5528b930d8225944eb80071912302401289111a1e017c1278c85079e31e427c80330fa6021c02689250e9e279c63586fd0f12059421e815d066205a447b808b1436008414f404d98ee045c6418aa517261b044b289d7000e32246048025190a0f3c63c84f9006624440438c3b0f860cc41d98c6a807b32142158dff13f6068c04940358d82321434c813306b900ce01280331902001c3ac8c88806731f4012805f022e320a012c025006631fc01e8c85006a013463b8c7b00060544641812718f10136005886d18f100f60198c7f006a320402c8c78806b31ec01a80071912103463e8c851912065463c403599020094642800318f631dc0038c89007a013401a8c7d0bf20f4c0928c78806b31dc0038c89004a000c01e804d006631fc6408c85006a03d463c404d958a31ec5c986c11906071c5528a23181225946bf878d0fba228407e81c2807b32040198c7f190a31ec0128003000e322463b84f5007a31e407a8035158607a201ec4f5158a31ec5c986c11906071c5528c0912ca14340d1878d0fba0f4c45081c301fa1e2409b8b9b13ce2f3c2494035990a13d420e8d310796282a019cc85004a000c63d8c77000e322463c80f500662d8401e8c7d130a071a019cc8518f200940038c89006a31e4012800318f631dc0038033191100d66408195001500ce64284f901ea00ac0e385c515862ec42fc8c7d039e08e2016cc8509ea27f2013c36f03410096012800715a23222012c025004e3214003802d006631e403380f509f2167c49840339912320463d816f18ae31dc36089a31716282409187d70c5e21042f5891d124231fc432836f0cca2e6c63c80f509f206a40d081b0805b009c0128c81000e32242068c7a803f2e8c1fb801e804b009c012802d006631ec26f8c851746015407a8c78806731dc63d86c1123a32140038c8919062a9460780b118f21d5c03389090fde03bc5a88c8d0a5e1682016c027000e00b4642842b0066379c63c403398ee31ec3eb862f0d822474642842b191231e407a80bd0dc601540d8881d006900b663d8c83004e31dc48e8007191231fc166893b0f9232246078c77154a1c8463f8865186a25d40448c77123a1b040c18a830342052a013cc7d190a009c6908c78804f31ec0138c8118fa321463c823903ae0672013cc7d18f2321411c80c5039e02e44564025804a31dc6438140804b31f463b8c87004a321411c8c78804b075c072400798ee001c01683dc800f3214016802718ba01340038cad004a320c01987c918f500ce0168905004d001e026802d004e001c62e8c7917960202003c04d004e2d8c0168c87004a31dc641857d000e307422880330dce13e463c404d804e00b4026806d086e31743d0406d809a00b40138c5d195e31dc6418aa5004a1c84026802d004e355c62e890d190e2e0c11f857d183a25942bd808f08a202543238c7d15ae165410d803319021e3c04484f518f21de454d8a4e809b00b40138d5718ba31dc012890d18f62c643608b8b190e02746418cb31b42320405b8437004e00b462e86250ac2198c6ab8cb31b4232042928ad7004a31fc42f8c77124a23c43a68795009a203c6e1893d00da063205bcd5707e20ecc0a9409d98ee31ec360890d154a02ac25e815480db00b40138d57004a31fc42f843718ba18942b086631966145c56b88f1007e31e429385250c6e1b8c62d8c5509f62ec4030806d014e09d2036cc770d7a243449c8bd30d2a276c3b98b7f08a604f2026cc7f10be023c69e86630ca200fe63e8ba3100d00ce6438c77121a320c3908aa5043e18d42bd8d07065d00b6019804d004e00b45ea8bdf179a009463b8c8518f624743608791171624ec695809d02260ee463e8b5b007e2c7a019cc8500da00cc543804c80db31dc0138033004a321c5b680e48067009c0168bdf18f62e2c05b81b3017e31dc012802d190a01b463d8b8b0d8200cc05b8c85009a07840e78c8318f212bc092403398fa253c019843717462ee41e9804b18f102fe0708c80816f32140268d0d18f102b620a819c80db00b40138c85009a2f7c0128657088631ec0c98c8700da31ec6428443009a00940588c790eae383c1a680f280db320c1b1874500da14946408adb1c1e0672042c9bb13a20e9a036cc8509ea110c32b874505862b6c4178d41115a) (q (ReplayFast.packedGroup 6 0x2ecc640402f80b2000c63d8b85190a00a463f8abb000e098463c80b1180e32041e98ba1196a00ba014cc79190a01640018c830052322463b8aa512ca30242d08c7b00aa320400383bf018a013a02acba1118e2f0c20a402980b2000c05087d51902013c63c8061190631dc5528abb000e321401484fb077e108c63d805507ba1f8448886c113f617b468782930b1a1a742f284208143013c63f826118f201640018b831576001c64281ab047203d40eb857501c20be2014cc8509f2110c63f826119020efc1ad82770051013e63e80590006013c5d18abb093231ea027c0a100b2000c63e8c7b15762e8c19c87d70016001c63b804f1766320c60486c1137a26fc2d0858d05421e345f088a10f122ca447b8230814301640018c7d18f62aec3eb8ba30016001c63b8bb3190602841e98d2318f102866448c09159e26f44df85a10b19016605580a11912317402c886b02b62b446198c85000e162c64184cf02e2321c5ec849d071e11e42ec8a4508fe130a041c70501061aa2089cc77158e0eb44fd40af934a061a050cc790ec2001a046c08d0d0a02840574039944e0a3c3d88aa90cae00e202cc0ab022632140478c7d191231e427c8ad10fd6001c62e8a4501ea02f464180591bb5044e003876118f1042e0038c85099e055a017cabb093200bc2d340819912303c4ea897480e72aec03980808157001c64280ab0856133c0da8c78820f178437440ab8156320c00381071912303c4ba8b9b178a31e2079cc87218a139c0794107800e1d8463c40b995762b444588c868157001c0858c7d18fe321463c80b9015609bc07640ab990a31e405c8239039e03b2045cc831446303c63b891d0fae1c843458a05176e09fc051808b14f629fc0268b8d109e02ac0c681070f56232c33f829d05322cf429d40ab98ee1aec38289390155042e641810b1912303c63c8007190a03d408986db12e9044e0858c8918f6007c6428c7901ea31fc1a688d100c603046418c89181e2b4463b87d717461c840038a2b19ea21c40818c511136198c6128117153e16f41d088e70225045e6428c790cc6314407a8c7f069a234403180c10fae2e8c641868b04fe013412d811398fe0d34167820d00cd042e63c8761000d041e63b891d0f2220145c4818c81ef001c5538ca081e311c427e80f1043203dc11440f387f611c407880f30ad5040e6448ad118ae30b432a40f781e603dc1cd90db11a903fe50a8755014503f663d8b850fae300a07ccc7b170a31ec47b8df9031903de87d85dc81e743e42ee40f1a2020d9a077c41106d902d605a8c78804f317401340ed98263212072c1251909038e0858c88819f317407640cd819a321205fcc33122902f60b58c848173003c0df40b7802205d2058cc8509f62d9a04bc12b1905020e04b8082815b09cc1a6865301ea03fc18c829d167d02ae3b78688814731ec6418b85183a022a04ec523174902562ec806c81270e24051408b99061c840fb8d0b055d022663d8b85144630245cc89250e4224743cb825b1c1e285433688510eaa313452d895d17de0472043cc8501f2082201ecc7b123a00f2040cb85023501b65cd825880b31b6c63c404d907a2104209403d8fc61ad2013c0ed039e34140e980ec80430e1c64440078042096c00340218042099c003402180b20084013806d18f631dc0268c81004e31fc64480590042001c13486c1186e2434040874f120223cc482880f17160b041ed89a313f6088415d803c810301346408021004e31dc4868b8b134602044818189017a31e2040c04d190231dc00382690042009c02c8c7f191228fc0b68add0e29016602c80270042023c63e8c7b18ee1b040268c810fd22434644808701023212043cc83154a1c846078d0f07ee27b2040c021004e023c63e8c7b009a3204644840d08560204003831104de09c437f834909f231e2040c021004e023c63b8c8918f631f463f804d031e320202cc267000d009e00382670102322402c8c77154a01346408007134631ec12d80268103001c12d8c8900420164607804d190231fc0408bc315a225d451580ad18f5020663e81d501da31e202ccc8518f6001c12d8c830856322463b805918f203d427c80bd0266009e63b86c1009a32041b88c7f0042247400382691716248409181b11412009a02ccc7d009a3204644819518f10136003825b000e0134642886701ea31e2026cc89009a0084607800704d231fc61a8ad10cca2e6c6428c7900960f441e588a8809b3214003804d07a20f2c454404d990632140928c78804b198c01f402180423214001800704b60c44131826518fe009400380210622098c1328c850dfe096c63f800304d230441a484f918f10096335802500061f54010402591323202010cc8500423204003826304ca22b412d8c7f000609a4608804b18f10086010800704ce3224642802500162eb44d1804d029a31e2026cb6118f10096642800704c60994456825b18fe000c1348c11009631e2010cc7d000e098c64282650042320445680c518f1008601089a3000e099c6448c7d1742053463c402198fa32145b08c78800f009402680071912008462e8059011e233463e4059809a001c0108025191221ac62e805905e6320202cc007004a00846448c5d119a31f464280071912008463b804d004a31e427d806100b101b6644886b18ba) (ReplayFast.packedGroup 6 0x1646428c7f017203ac63c875709f20184029834907b20442030c4470f4a01c40334059990a320c37b8c7880af1c44054403798f631f447c8037125d00be6418c0f186a219445a802f116e1aba029cc7903ba03ac3d287570502030444989e91156042457c405183b60774075885701221bfa01ccc4301b627a201bc357153900ae6b8802a8063037c6448675014a099c6c3402f81ae31e2011cd4f08ae0de200dc01b021631e200dc01b0012001c641894d0ec231e200dcc7f001200a40038c85003600bc6448c79016e03d4090806d10d6008200dcc7f0062322400d802318f100be0038029190a0f1c043823501f60dfa011cc850045006e6448c830052321400383c704b631f40048c771902260c63c834d01ea13c4017803718ee00a463d891d17e200244c18c89190603fc01e8113144e0a3c01c80ad003500de643862705a6147405f80e3051211ac226844f13d20f7c15c874d13f61d3c1c8852303b100be63b802918f6247407a825b069a32046448c830e42001c1e38ba3001200bc02986270b560c3c28e80e30c9e1914144844d089e27a425685ef05720a6456f839100a2150c60e8abb0f2e2e1401b405398ee31ec5c78c89190600240148c870b020ab40298a27051e0eb432b80590c15014e6418c87183a31dc39086cc806f06dc5804031990a00c40148c8518fe014c0048c8318ee00dc01e8088806f31dc0048c831446303c5cc858b005231f402b803718f1015e0048c7718f600f407e80610c8601ca029ca87190d00c60048c830b1600c463c4037990a03346864035991200245688159084900c66418c89181e002451180f5000e00a41e38c7718f630cc4a6889b0332040c63f826918a20d34436831918fa022c27c8cfe805f0024640898318ee341c693808c804700a463b800918f6247463e87d7190603dc07a8007078213ec64e80a3190e14745d18721019a12fc05582b907ce0e444a580310d1e351460a885b080629ec53e88f7004600240038c77005214741e082b9071603d427d8c7d0fae03dc1a68d0d02f202d4159869511e61aec506402398fe1ed404186a7055a34540fb401b88d601645d34009803632040048c790052001c28183c10069002600d8c8118f2001c01483c1018a320c0178c890046014c0018c09157a31f43da8c350012006c6408c790a06001c01483c1190a14e46f380d3006e03d43fc84dd0f4a31ec2368ba318c62c7c1a78aed15ca2bac62780d914e5014e0178c89190630d46078865006f31e40038029003632041e0802f191232143fc8ad10cc9008e63f80290012006c26f8c80801300240178c89190a320c643801b190231e4281800700520f0429c8de701ea1fe426e87a5182209a463d8c63005e32246438abd18fa1ed4641801b190231e4281800700520f0405081770fae2e8c02984e1081d002663c8c7f01823214641802f1912321c6048abd00363204281800700520f0429c8de701ea0d343fc84cb0f4a002412d83df0c82192421e8321140e16fc331839700ad006e01b8023003600bc01484df18fe001c5d9868d190500de00d8007176600a401b8c7916c2321201bcc83006e31e463e80070052006c1e0802f191232140588de701ea1fe400187a51822023c631827d18f500de00d802918fe096c63c8027990a00dc6f340238036001c0118bb31905008e00d80270e1a31e4281802f1912321c55e800700520f046048023041631f410a843d18f62eb45208c7f0cc6096c1a6883310860d3c47a88eb1291009e00380271766006a013cc790052009c5b08c84804f321463e8027005e321c63c8c8318f6001c014801b0782322407a87f913a6023c13e835718c608b40ed80ec811f1b4c4f98c7506d5009e63f8c79190a0d34014800701ea14dc11680ec804700a402f8c7a8037027400d8c7918fa000c047802916c2321200dc02f1912009c61a8029000e31e408b887701c208cc64140198046006c00c85fa822f31e404e8c7d00522d8464240e1991200a40038c85123e0f1c3fc4027813a31f463c8027005231fc12d8003011e21b46424027813a31f463c80e1005200bc6448007190a08cc6418bc518f62e840138787028a102a070c09d005231fc63c8c7d04b621b4642409d813a00a40038c85054631e204ecc8318f2027463c80b119050276001800b005e322455e8029000e32141e38c7b16c22e1401387f9071a027443f8948816300bc6448c0f0052001c64283c701ea1fe45e287a515a205643328663186a31fc12d864101820d3414882d4815700a4003819b18ed015e02b84ea80a7321c0148c7715762e142c98053151e0e4406c83b680af320402b841e814331f45f8884880e700a40a38dde80c300a40a38bee80b314c4299859d03c90156003876118f1013e0038029078e16942d9402f800e1d8463c4029800e00a464283bf1902016400583d3000631e40178c790ec2001a017cc89004e378c63d402b9582116401540298052322463c8761000d00ae6108a368053321463c800709f2015463c8c7b005e013c062800718f231ec642802900b2000c0158abb18fa2e8c3eb8bc5182221ec2c64055817a320a027c029186a01640018abb000e3204005802700e621ec2b3402f8ec2001a00cc02300320bba014c04f18f200bc6448059000631ec0148007004e01544d18de280ab))) (q (q (ReplayFast.packedGroup 6 0x9464480eb06522b440238263039e05fc0fd831e808f3214102802d16862fd43d14045807200a4642804f004a322456b8045001a004402c8c7f186a159c13488770c25011601c802915ae321401280eb18f601145cd8047088a01640298c7e808b32145c58ad700523474499874b0b9a01147104059805203ac1948bba80ab07e4100831a809f2d746fd86191905012e6428025191203ac3fc828107b2291a01ccc85004a322402a800701d610d463f8c3500ae00946448055000e10d463f8c3501d6012c5cd8d1d18f62d746fd8c830072029416284d3098e321c23a8c8115321b94027405799122b442b3868d0dc9015602580550e22002202ac3c7004a32245cd8ef51de608f41218b5d1bf6288c64184cf035e02f404984f70c66337a025cb5d1bf6012c003800900062aec6428025164a29b42b18c83099e10ac049404b80aa3214012804a80ab31fc21a8c8480a7322461a865b00a61b92025cc8915a20d0c5098612807337ec6418b5d014a0ea464240199e36006201bc89700ed00be00680151b29009e0128c84801700040054019965a006401b402598f200943b08006804b009c22180f5005e31f41a88b4b039e26240128c870faa320402580db115900c6456804a805f009c2218025190e03d43e386e31a6d009e01380f50a81009e3c28025190e31ec5c98dcb18fa00bc221826701ea0f4c1ec83cf07ae320402b8c7f059624bc01380db0072143c43b82530ca2175430b8c830ac625944c5880b092d009e6f783cf19020f5c1ec8dcb004a321c221826701b6009c01c80310a1e258c57b81a31906158c4b2880b00a9015e36a896280ab31fc63e8bad0f6a155c155866312fe1f443bf85f5019202cc284402f8fde1f4c5fb4025804a00bc5fb81db01b6369a017c0251b9631f422182670a3a1aac460865100ae31fc43b80f50596189c3f5802e804b015c313844304ce03d457180590c4e099c2218ae3065203d4371802506a22d2c06d805480b3262463e8ba30dc6105c63d40258c4e099c5718c7f18fa245c3e38621059604fc63888fd0049015e313844304ce0ca407a859901ae1b545438ae30dc6015463e8ba3082e31ea02ac1d318f635544e1874a80a7322461a8a1c809f18ec6ee8488805704bc63e8edf0c5a00aa01fc7d718f500f612d831c806b321407584d704a9009e1ec83d711521bfc10280990afd00864ea8742803b0d5c496831880070004001401b80f601f404b400180520004492801d190631e400d8001124a00a40038c85078e150463c401b806a075400d401d800224940148b33000d00060008c850052006c5b08c78800300240008c890b16320c0008c8910d600240148007012a0082000c01b00a6320c0148009000214a42c58c79003a009c6408007005232140008c7b00a6320c004872d0592148c01f80e9190d007663f819f052d00060138c810052001c64283c7007a321c5d0851d18ee00740298c830012260c63d800100a6320c004803d190e162c63c8007005216ac28e8c85078e176413381d51ace12b4027855109e2174c56f400198fe1cb463c82c90a461a6c0a18507156a000416b81d117f500f60298c83004e32040048ac715762e8460e8c770e4200a4642890d000e0f1c63d803d0f2e1f845c2886911220a5450a85ed1a2e1b1417488b518f21b740808c7f06b2061c25382611ad6068c28c80bb00b5014e01480070bb208d2013c055004d00fe0048c77007a02ba013c007007e31e40048c8915a200a44a684250b1631fc1348026807f2ecc6414037968a041c2cb8b2c805f31fc69f8ae3007d007e00f8c8501d600dc433802e803f00dc63d801f00b100be017806518fa31ec3eb83330db23214075831906ae07fa01bc06518f631f401787d706662e2c02c87a9034e32140758c81175600dc49789a3145a0d5c705806300a6099c63c806518fa2eac64280eb19120e9c2ce859f09f204a44a087a503760a6a029c02f00ca31f463d80590fae320464280eb006e20ec029805704ce322202ccc7f00ca31f463d802f0fae32145d181ff0b6e0d5c031861c80af019463e87d706663214075889d10ba320a017cc7b190a03ac0328c7d005e015c00f83bb00b2320c32c8c9f196e2e8c4e48bb880b313d407585e8803f0b2464284f501d6019463e8c890bd2320c0408c0f00d225d400f83cf13cd015e0328c7d174600bc63d87d7190a03ac63f80b900ae2e2c1dd84b916e9015e642802f18fe015c641806518fa2e8c27a8c7b0fae03ac6448c0f00b200bc6428c7b00ae320c26f865880b3007c6638bb914561c5c6288c5707a61b34318827f18920134042805280af13d407585e880a731ec5c5884a805f31ec6408053005e01646428bcb00ae110c13c827b13e901661338058805f019463d8c7d1902268c5d587d700c2019463d8c7d190232144d1805318f21f5c5d5849100ae1e140178c85179603ac2f4402f99061964405851d112a2134641806518fa262c394802e80c3169c6438059081a327c426405980ca31f42068c8880af32040328c79059231f464287d7179603ac02b8c8301021a340c886d305021e7451e405781d617a2029cc7f04b6321463f80b900ca31ec63e8c810fae06740298c7b00b231fc6428061190a015c5438c8680c322c432c4053990a31fc05c806518f631f464087d7033a) (ReplayFast.packedGroup 6 0x402787b51746008c017802d00be1f1c18c83570d4e212400c803b0096062c01083bd1136274c2b18c87044e0a945c38c7b056a029c1d08a8d00ed006602c80630d1a003c011805f0052321407587c706520c641ab884917461ed4353802d005e00640278ac9005600d402083bd18f6105c1d08ac30072035c63c40398086365c03b403580c62b245d18c8d082e31ea015c06315922e8c01c8c8d082e31ea011c06315922e8c3e3861e80332f2c642400f801e3204031804518f5003e64284f5007e018c56480590d1a011c642802901d6099413188ad067a135c7f184bb088222a402d903504d237244e990c7077a41d412d8f2f005a00bc0008f1b0652003c7ad8ba318f2397c02e8beb18f63b2c0e28049025e3fe4517882500aa344464c80cb00ca030c54b804301de24ac70584550e7217f44f781151dbe00ac04d80d511c200642768023006a2ea402b406584c6099458a8135021a0c145334063804a3212030cd9f1909017e01486131909016e642802901d6107202ccc79005213cc64140518652014425a404784ce011a028c0511909006e03a801a80af03c40794055919e07bc2a6404993462e2c024401f93d22df2000c01f0001007600e8c8880a7007464440218042322201ec03d1911013e61a8c88809b245c644404b80de3222024c3a7191101162068c8880870dcc64440419456322201dc879191100e643d8c88805f3144644402d98ae322200ec00518ba1f8400e89a31b210076640803900663014002868d18fe2b4462e8329190a2fd448b8c7d17221e0c0e9802c800b00e40198c85003a00143ac8c80803b31f421a868d18fd00163e98c5d003a010c017803b085232141d980390066007c02f836909be13d463f830b186a24b43da80c31746225c115807700c6001463c8139051a0c24020403b807200cc642887718fe10d463e804309be32045e1803a8087007462e80390066321c55e8c09147618e463f8c8501d610d41b48c7d122625943e98a4d004225242a3861111d630b40268b04803b321463c83b307a6317401c803306520f3c1eb83c707b232044548a47178631f43e9803b003a32045e18039006601ac034877f18fe1b2c4b1401d808631fc1858c350f6a097c063801d02621edc103830d01a2200447140438d96258a01dc8fb0c4500ce0048033000500e60128c84806b1bbc1284021804200e464089a3145228ac01a8c7d037a2eac1d38b8b18f500e6010803518fa288c0048dc907a631ec5d18bb8806f026457a4035804228ac514803518ba072c01b82e5190100de0108a29145600d40e58c5d144600246e483d318f62e2c37540358042288c0048c8501d628ac5148b9b0c261e8c1318b431a3a31ec6408b8b082a2e841d34021990a288c004802101d6082c63c402f9446002464280eb041631e2010c59f006a32141ec83d7144600247108b9b126e32045158a290f320084017403598fa288c004804b18f100be1ec83d711520ca4075831f1c4200bc5d68357186a21dc3da8c7906a20d3401b402f98fe190463c402180fe01e45118009173624dc6408e0100fa32141e980eb18f6225426e888f0d31003e0078c7d0c5a31ea007c02f18f20d446428025191200e4075800f065200840228c5d13861e8c51e803b0bc500be63c8c85004a32240678020801f31e401c8021001e00bc62e8c850c26098c07587a31b0a31ec19486f9008a075c1028b43033a3202017cc89004a3212007c00f19120094642400f804231740ea8ef51de608f41218859006a00e4010802f0086003c00880e70a220f7c133820104060d4c6448c8507b2299c5a98b6b18a2315c11280491906207c0278369035a2a9c0878a19039901263de80388087075401c8043002e38846424043806a31ec0218c871726008401c8329133a31fc0ea802f1dea321401280eb0dfe3224372885716d62d8c61a8c83064a30243fe889b16162e6c26e83b4808707540248ef303aa014c01c80211b2a01541018201065200bc63d8035060e2e2c5b58c850dfe215c64180570085012660580390092008202bc057034a01641c0824080b3069412082050729015e63d8c1f1dea3bcc2d885f1020a0aec26e809f023e207a02ac0390652075418b80eb1909014e01c8ef304c605fc0fd8a74805f00e4009802e809331746964035807200d40248c89004a3212024c03900423174642861318fa18b463d404583a6182463e4039804200a463d862d18fa075401c80cf18f100f66418c09173100e66448025190900860108c7d0c5a31ea010c039005231ec60f8c85004a03ac6448045190e2e140298039190a00946448045190e2b1463d8b8500522d746fd8ef51de6015c0128c89190e2b145c2802901d60ca4023803d0b5a2dc46fb8c8107a613d40248acf096626ac02a83750041015e64180a509a60b142158477178e0e446e987f50b5a2dc464084f512cd014e12087db034a014c014809f1912321c5628c7b170a2d746fd8ef509a60b142158bc702c21fd42d68b71190213d446140539336320a01ecc890fc61f7401e89d516ae31fa027cc8506d20b4426d4045808a320401c8c85004a322463d8ad11742268c5de4047991209a412d8567186a31fa022c045007200a463d8ef3008e00e40148c85009e009464480eb065200340088bbb18fe30d402b4047990a)) (q (ReplayFast.packedGroup 4 0x1c19486f903ae31ec5d0801c8013000c45480370309001e0048c85000e076c00180df09f20a04102800b13ea22a46d1400b9ab2000a003c00301be0a0464280070012000c63d802d1c410026001800903ba32141ec800b00123214096822d000e00b463d400b8cf604341cc4009990a001c27c800b1902000c63f800d002200240ee80df065231ec0168b610a8a31f41ab802318c209f2005c00309f231fc0068011001207741948c7b005a2d842a28c7d06ae008c06180188013000c1348021003d001e0018c8301be0182001c007190a00a463c800318fa2d84017821d1905000e019802918f232145b0800b0012001c1e3800301ca320c0138b6d0052001c64283c7006631e45b0800b01ca002463b897d000600ac54a84dd003600d40148007190a0f1c0198c7916c2002c0728c83001231dc001802504d2379c63d87a503bd00d62dc80f8806700a40038c85078e00cc63c802f1906133c28c4033990a00bc2158c82803b00740244005803a0014644402f803a00ca016c01d00a500ae00e803c804f00745364025803a2bba011c01d0085008617d801d804a321200cc0dd156d003e642802500b2007463d4001804e000463f801904b6003a00cc3290051003e026800118fe00a44cb8c78800300a402c80630d1a3214075800f0652) (ReplayFast.packedGroup 2 0xc0038c8504b6002400280010c2631f2004c00f000b000c0038c7901ae166463d81dd000a0144641400798f2000c00880090016320419480070df227bc0068c84800f001c0074011800e000463e400d802e11040084009801a004c00a8009190900460188c848017002c003800118f9002e003800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88004002000000000004000000004000000008000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88004002000000000004000000004000000008000000820100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88004002000000000004000000004000000008000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 122, 158, 205, 218, 231, 235] 0x88004002000000000004000000004000000008000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
