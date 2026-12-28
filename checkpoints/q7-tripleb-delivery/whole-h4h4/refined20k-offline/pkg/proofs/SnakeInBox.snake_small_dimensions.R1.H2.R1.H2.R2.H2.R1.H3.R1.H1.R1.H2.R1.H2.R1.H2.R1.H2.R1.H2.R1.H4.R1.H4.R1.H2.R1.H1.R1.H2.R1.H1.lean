import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe619c31823) (leaf 0x138840))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac738e3)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe7dc8250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x122814)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4207c0e81b)) (.fork (leaf 0x14622c41803) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1318b2)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e639c718a3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x6604c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf75e725a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b3364)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc32863)) (.fork (leaf 0x16224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x110619430)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x116a2b)) (.fork (leaf 0x1ca19422825) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb7d68236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea1d432835) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b826)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xda19426845)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e41a)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xe21a432849) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1322240c809)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1e61dc39863) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe2dbe37a)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x17a2ec568ab)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x115623444)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xea1a432825) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a804)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee39c5b877)) (.fork (leaf 0xea1cc32835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeb5cf252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x123816)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee19c1b827)) (.fork (leaf 0x19226444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x108e0a264)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3b472865)) (.fork (leaf 0xd219c32829) (leaf 0x13065927a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfb5ef25c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bd))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11361f26a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d6394718a3)) (.fork (leaf 0xde1a433847) (leaf 0x128649276))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xbcd722e2)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7)) (.fork (leaf 0xee1cc33857) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12c8a8)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x114a27)) (.fork (leaf 0xde1ac3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10de14266)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1021fc3d83f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x101dfc260)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e61ec39833) (leaf 0x14c691520))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1288a0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c668cb)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3546685d)) (.fork (leaf 0xca18c22825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21d439835) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe95cb252)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd1d9c244)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x14227c1081f)) (.fork (leaf 0x18628c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x106605262)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13d84a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc2d7e23c)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x79072)) (.fork (leaf 0x1021e43a839) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf95eb25a)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e638c69873)) (.fork (leaf 0x1021c436851) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023e440879)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b5))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11161b434)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce394718c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x126645274))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb9d6c236)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023c460881)) (.fork (leaf 0xf21dc33857) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf15db256)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd8daa248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xee19c2b847)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ce12266)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21e434865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc9d8c240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1021f43a83d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf83ee)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61cc31833) (leaf 0x14585a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe3dc037e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc5b8b3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11762726c)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ca1a432825) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb5d64234)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x110a1f)) (.fork (leaf 0xf21d42a835) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xed5d3254)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1b435865) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd55a3246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xee1cc1b833)) (.fork (leaf 0x13623c45883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x109e0c416)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21a433849) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12620c09803)) (.fork (leaf 0xfe1ec3986b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61d439833) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12781e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c4e89b)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x114621440)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11d88a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5602c)) (.fork (leaf 0xfe1dc33837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2023c4778b1)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xdc5b1360)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xee1cc2b853)) (.fork (leaf 0x11518f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x134838)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcdd94242)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2022043c861) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x102dfe3fa)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe61ac31843) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x129822)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d61ec35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd0d9a244)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14624c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105e04262)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11e80c)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x6a054)) (.fork (leaf 0x1021e43b859) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021c437869) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61cc35863)) (.fork (leaf 0x1a22c448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x110e1a432)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d639c728e3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643484))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb8d6a236)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023e478881)) (.fork (leaf 0xf21dc39857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf05d9256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3ac738cf)) (.fork (leaf 0xe21bc35867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2b44680d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1338b6)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21a432849) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120810)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x19222424809)) (.fork (leaf 0x104a07) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61dc39853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe35bf37c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1368bc)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 4 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xd219422825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xb4d62234)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xea1cc2a835) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12a8a4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0xe21b435865) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x11e23445883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10960b414)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea39462865)) (.fork (leaf 0xe21a433849) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfbdf025c)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722644a889) (leaf 0x63e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x113e2043e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ce1a433827) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbdd742e6)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4e01c)) (.fork (leaf 0xee1cc2b837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf45e1258)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c4778ed)) (.fork (leaf 0xfe1bc3582f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb215c2a853)) (.fork (leaf 0x10d18f) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10e615266)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf61b43584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0x121892)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1025fd3f8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe65c5250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3ac678cb)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xda1a432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfa1d439835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea5cd252)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd259d338)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7e0dc17827)) (.fork (leaf 0x15224444809) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x107607262)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d239462865)) (.fork (leaf 0xf21a433865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc357f2fc)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x1021e434839) (leaf 0x14c868))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12e8ac)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e634c59873)) (.fork (leaf 0x1021c434831) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b846))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbbd702de)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x5)) (.fork (leaf 0xfe1dc39857) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf25dd256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xe21bc2782f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd9dac248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xda1ac2684b)) (.fork (leaf 0x10f18d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10d613266)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21a432829) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcad8e240)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x130830)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf61cc29833) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe45c1380)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da394668c5)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x117e2826c)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ca1b432845) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb6d66234)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xea1942a835) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee5d53a8)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1b43584d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20230440841)) (.fork (leaf 0x19a2744888d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10a60d418)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d21a433849) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x18620c21803)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61dc39833) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe25bd24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c4f89b)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x114e22442)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d639c71863)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbfd782ee)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5b036)) (.fork (leaf 0xee19c2b837) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xde19c2782f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb2362)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x20238440861)) (.fork (leaf 0x16224447889) (leaf 0x15787e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10fe18268)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d61b43582b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xced96242)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x20220438841) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x103e003fe)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe75c7250)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728e3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11be3026e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1c61cc33863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe7dc838e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x140850))) (.fork (.fork (leaf 0xb613425843) (leaf 0x122894)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x105603262)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc157b2f4)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6704e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1de1bc2782f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12681c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee1cc33863)) (.fork (leaf 0x1a224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb8569236)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023f478881)) (.fork (leaf 0xf21dc39867) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12b8a6)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xea1942a845)) (.fork (leaf 0x15a2744680d) (leaf 0x154878))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x133836)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21c434865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc8589310)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15222414809)) (.fork (leaf 0x10317b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xee1cc29833) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf24e)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac568ab)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13683c)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ca1d434865) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4561234)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea1d439865) (leaf 0x148860))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12a824)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x123896)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde1ac1782b)) (.fork (leaf 0x1922a444809) (leaf 0x152874))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10960b264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da39452865)) (.fork (leaf 0x1d21a433865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc4d82302)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfa1ec3986b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfb5ef3dc)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61dc3a873) (leaf 0x144858))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x113e2026a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1a433827) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbd5732e4)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x87)) (.fork (leaf 0xee1cc33837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf3de0258)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1161ef)) (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1a233c2884f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10de14426)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d61b435863) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121812)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xba1540e815)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1025fd260)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe5dc4250)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac668cb)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13783e)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3544e85d)) (.fork (leaf 0xea1b434865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb255d2b8)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d439865) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe9dcc252)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61ac2582b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c336)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1941a825)) (.fork (leaf 0x13224444809) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x106e06262)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21a433865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc357f23c)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2102202402803004)) (.fork (leaf 0x1021e434859) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12e82c)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e638c59873)) (.fork (leaf 0x1021c434851) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1aa2744a815) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x111e1c268)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa611421803) (leaf 0xba56d236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x20238460881)) (.fork (leaf 0xfe1dc39867) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf1ddc256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd95ab248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xa213c2684b)) (.fork (leaf 0x10e18d) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ce12422)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d21a432849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xca58d240)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1021f43685d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1005f93f0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61ec39863) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11762744c)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xda19422825) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb6565234)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfa1d432835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeddd4254)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xda1ac3284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd5da4246)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2b44688b) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10a60d264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21a433829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc6d8623e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x14620c11803)) (.fork (leaf 0xfe1ec3985b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfcdf225c)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61dc39853) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12789e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x114e2226a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ce19c23827) (leaf 0x13c848))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbf57723a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5702e)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdcdb224a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf61cc2d853)) (.fork (leaf 0x12223c46889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1348b8)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xce595242)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe15c0f817)) (.fork (leaf 0x2022043c841) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14685c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe6dc638a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728e3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3546689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb155b2b4)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf21d439865) (leaf 0x14785e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1298a2)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d61ac3184b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd159b244)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1422741081d)) (.fork (leaf 0x18624c41803) (leaf 0x151872))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11e88c)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x73066)) (.fork (leaf 0x1021e43b839) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf8dea25a)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021c437851) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11161b268)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125e44274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb956b236)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023e460881)) (.fork (leaf 0xf21dc39837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf0dda256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3ac7386f)) (.fork (leaf 0xe21bc3584f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xde19c27847)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10c611266)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21a432829) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x120890)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xba1340e80d)) (.fork (leaf 0x1021f43d83d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e61dc39833) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe3dc024e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17e2ec5b8b3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x116e2626c)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ca1a432845) (leaf 0x12263d272))) (.fork (.fork (leaf 0x10413f) (leaf 0xb5563234)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10ea1b)) (.fork (leaf 0xf21d432835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xecdd2254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21b43584d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd4da2246)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1cc1a833)) (.fork (leaf 0x13623445883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x109e0c264)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca31452865)) (.fork (leaf 0xe21a433829) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11f88e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11620c05803)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfbdf03de)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61d439853) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba372)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2ec4e89b)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11462126a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce19c31827) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11d80a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x4f01e)) (.fork (leaf 0xfe1dc33857) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf4de2258)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xea1cc2a853)) (.fork (leaf 0x11018f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615428)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf61b43582b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcd593242)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xea1541a815)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x102dfe260)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e61cc29833) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe65c5388)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1a432825) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb355f2bc)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xea1cc32855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xeadce252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd2d9e33a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde19c17827)) (.fork (leaf 0x15226444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1328b4)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xd219c32849) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc3d802fe)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x1021e42c839) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xfadee25c)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021c428831) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13583a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbc5712e0)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x85)) (.fork (leaf 0xfe1dc39837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12c828)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1101ef)) (.fork (leaf 0xfe1bc35867) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12581a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xde1ac2784b)) (.fork (leaf 0x19e27c4780f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c64869)) (.fork (leaf 0xf61bc3686b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcb58f240)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde13c1780f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1308b0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1e61ec39853) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x128820)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c678c7)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ca1b432825) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11b806)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023fc78881)) (.fork (leaf 0x1ea1d432855) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xe21b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xba15426845)) (.fork (leaf 0x19a2b44888d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x10ae0e264)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1d21a433829) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc758730c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12222408809)) (.fork (leaf 0xf61cc3585b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe24e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c5b8a7)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11562326a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc05792f0)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5d03a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d8aa)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdd5b324a)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd219c32863)) (.fork (leaf 0x1a224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x110619268)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcf597242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x12622c41803) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x131832)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe75c738c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728e3)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25240c9843a887f09d4442443d927e18e4362443b8a22140221cc79710261fba21bc93d0d06242434e44358f3e088a161c2c3128510ce12b8550881b1a0c206441192721b3c31c8410886313f44a444138bc624d2208c9390b42223c329427b850209ec11043eb85160faa206c93d12161a72205c8eb11a1102611786130c6a1832201c36d06d2089a200c17712750ffe00488ab120224721fec8d512910fee41f884104450fe63ba876f04510fb6407881512a90fae142822087d303fc080822687cf0c34185822087cb1da44a143e186020bfc11043df85920b3c11343dd9b8a375216ac2d518350f6e16a8c1887b30b5460b43cb85aa30521e2c2d51825097e12f8b3a8777097c59c43b984be2cda1cec25f16690e5612f8b3284c7098c596439184c62caa1c7c26316510e361318b268713098c592426584ca2c421c3c265161d0e161328b0c87070994585437f84ca2c221a7c00b16010d2e13b8aaa869309dc554434384ee2a9a1a0c27715490cee0f58a8884e309c453c433184e229da139c27314d50a261398a6884cf296c144826714990cb61448a48865324bc2d343118e16218a187c937011e0c261e780f085fb0c1c11042f981ea24da16ccc2d185e0986386826112850b56607800118210ae60b9893a809f24dc078804f01ed0ade452893b056b01244a1428380de019a13ac843108a088a137c9410552015c158426d927219644e7865684d32a04541807d8b9601f44a240938ba6024c49e4265960a08bc583426396422c8c0a3c93b028e24f4311894684bf2cbc1198b3084bb179449f40eb95e22bbc56189871589039656c80e515b5002e0058aeb15b22b6c0f6800b04d609dc57580eb15362aac55d800b04ee07ac57580eb15da2b445698ac3158a2adc55482b5153107b64c28aae81d72b6c56c8a9112fa2a4a005c2b701d609dc556826b153e09d4547827114fe07b412f826304ca09a412e800b1ba63744507400b8016287212ec25d145509a61368a3484cb09a4521426384ca294a12fc25f14c507b61378a7081d709dc13581eb04e209cc55f8ac1155e2aac54d8a9d15222a4c5458a7914d603ac1338263149629345238a3b03da28e2075ca5b14aa295c0758282856f09dc13581eb15aa2b5c5618ac505262aec5558a9d056b2a24540897515050a4e5628ac313062aba144c289146e08ac51c428984c628ea141c5fd126d09de5508231154509ae0f58275151907ae13b828304d6099c1318a5d14be295c5258a4d148e28ec0f58a38850709cc536427784e229ea13ac27504e609bc537427584e229f2139ca650006299a138ca73045a29d2137c25f04d6298212fc26504be2942132c26904ca2902134c26d04d228ca136c26d04de37446e78a0c84df002c50d426d84ba28a2135c25f04ce293a12fc26504be28fa132c26904ca28c2134c26904d6373c6e68a0a84d7002c50c426984ba289a133c25f04c628f212fc26504be28ba132c26504ce37346e58a0884cf002c50b426584ba2892131c25f145a098c1328dc91b8e2812132c00b1425098e12e8a2084bf097c1318dcb1b92281a131c00b1429097e511825d9262287a005c92d1421002600489cd0015096e00489cb0015095e00489c90015095600489c7001508e600489bd0015001e004899d001500160028965000d08ce0028963000d08c60028961000d000e002895f000d0006000895d000508be000895b000508b60008959000508ae0008957000508a6499892f12a1089e498892d129d088e49789331299088649689311295087e00589210011087645c800a843722dc00542198e22001a10bc6e700050856372800a841f18c4003420d8c5a001a103c629000d07fe2e2800683eb170400341ef8b7e001a0f6c597000507ae2ca800283bf001c2c9800483a3001c2c880048393001c2c780048377001c2c680048373001c2c58004836f000c2c480008363000c2c38000835f000c2c280008357000c2c180008353000c2c08000834f000c2bf8000834700242be800a834315d400441718ae600220b6c54f001105ae2a6800882bf152c004415d8a8e00220adc54500110566267800882af132c0044155899200220a9c4c7001105462628008829f0f7c004414d87b600220a5c3d90011052613b8004828b09d4002414384e600120a0c271000904f61378004827709b4002413784d60012092c2690009048e133800482430994002411f844e000208ec2230011046e10f800882330874004411784360022089c219001104460ae8004821f056c002410b82b20012084c157000903460aa8004818b054c00240c382a2001205cc14f000902d60a68004814f052c00240a5824a0002051c1230001028608f8000813f0474000409d8236000204dc0a7000902660528004812f02840024095813e0012040c09b000901de04c800480cb025c0024061812a001202fc06500010176030800480b7017c002405980ba001202bc05b0009015602c800480a7015c002405180a60012027c051000900ae0278004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x35c49a40d981b224d206ec0dd12690aa6154894089a308ac016417982f224ea153c2a7128109e6002827884ab0954268417582ea24ea031c00300c517160a389330c490896117860c83af075c49e41d983b224f20eac1d51279001e003822483b7076c49e42bd857a250a158c2b112810abe157894085570aac4a045c38ca224e22e0c659127116fe32989388b7b1cec4a045bb8e7e2502162c2c512850aee15d89428b5f23544a445a5919e25222bbc6c5127d13ee46b8948870b234c4a4434391a22522079c0f3126d03c6078893684e713ec4a44009801215da01ac0351282169449c41ed870a07b457c8afb15e22bbc075834303da2be40758aef15e22bec3018adb15be2b24139825d155d0d0e49a8107126e2b6456f8ac904e617b455741ed8b5e0d0c56d8ad903da0d0c56c85bd0b5e16ec1398acb15620d040b9826906620a242be832d148a25a452345bd86862b642d78935158a2b242dd827283db2b0c56481ed04e516ee0588aae8b730a3c14a82208b6f252448486830ab902de05d80b7044116d649d8161027e0ae22d9c9370416010c07843f387e6088207bc0f7126d0afe4a182bb057e094c02d82268afb15f452c434386862b8a227c44f1b3116c62278d968b5f0d0c572426984d22a120b9c173152916ae44e88808b5324f4047820b03a5169e39e89408b3b070c4c581c68b3335cc4538d7485a3320c1688c848b2f2ee43588bba8b2b334c3eb8cd48b271d0c44c89388b232fd41098bf28b1f2f1c5e48bb917762eb44cd8ba48b1b320c3bb8c848b171a7449e42ad855a25022c4c93501ae260406a45879282161615889670559160e04f809d0571012e02585af126d160644585648acf0fe42b3822882f705ec49d457f848e1474212445b8fa61f3c4aa434f926a037c4b380da8693091c28784248677166c39d42c18c6a18f41114293922e16aa109c93f0526084c49d42938dba24da13bc45b129109ae09881c484cb185449c42638582250a12fc63f0c82088a0f5c3ef0936109207dc78d0f12088a072c93705f225ec07d40e386d60d9c4a940bd99060b74642400b8afe160412f826304e22c7c13283490676002c0f5826b04ee2c045778b03155e0a4c0718aaf15e22bbc5408a83017a17d449a40e395122a740728aaf15e22bbc5488a9301c617e449b40e595562a645548abd15a20394573433b86762adc1a780eb15990d261a780eb06922b44574800b160516062b78b488aff2d2c5ad43878ade2d1a138c3870afe0d0c574827106922b4a2bfcaff06862b8c56c8adb15fa2bc44c48aee868709c45678acd052609ce1338ab284e3099c19d8ab884cf0d0c2bf858104e209cc2be82668b0309a4543457f82e62a5a2bec57f0afa24dc52a85af14ad15fe4a1893b14ae013452a457d94aa012c52b457b9802001c60145799876001461e457598921ccc62545738ae624dc68483d51a0d15ce68383d11a11144e6b484a31ad5113e2278d950a26364a227c44f129115c66da825b1b6d0d2e6de80091b7d0d2619d8abd069605cc1358a9a86770d242b88269067515c60b98a9884d32a04134893500f62a0a2b7cb3d127e190c59f42d985b2251a0e9c1d3127905de21a88ce82e72a440488a92816b24ec0b980b502ed15ae1148231044d15a612c828f0469159e37b87428acb22044fa887a88c735342318d4e85d70bac3bb89408ac70bb417182268ac324f42858087044d15764a488cf13ee235217ec30305f907760ee893c8aaf018403b81c08aa3026c04b81c089ff13fc4a4454f9292241c41b88ce8a9b0d64092835e8a9720bc41882228a93195449c454792860f3c02282ba8a8b18ec49f4541831e0644110453d92820ac4137842d084a051429e453f8066036229ec109044d14ee24b849d12a514e606d86cf127114de1f482270066038228cc51903ce070a299c19100cd14c6393872d0445012e025893a8a57101c20282208a531df43c082288a4700140b6816b04f1147e1ef82aa8a371eec4a245178a1e0fbc282450b83a6076405c84f983ca089a279cd4d10da353a272c7db0fbe08a20e2c1c112e20712251c4a31122250222bc2f308ad138e408881912a913764a288cf05e60c8a226c5350899135e49d894308be12dc22882bb02e6048c05a8226886b1e8421a44d38d0219fc267c71b044513366cd85431b39113e6c98d95089e23b44a244cb8de6147418e44c9907620e411144c7857e250a262cb73170907a65dc81e9177512ee37787be81f303e449b402f805e12ea25fc7c1128912f61f7843a8977104c49f446988d2254a25cc94712120fec43289ef10d112ce31984b18c2a1832257cd7d04aa35fa256c3ef0a050dbe669836f19a912ae49b820b01f503d607d8936812724dc4bc80f4812302440498936894b329c65d44919a2608e468a445d9b3e1172244c6a7127912161f784fa88e7178c49f445f928612dc15f444b889636a222ec44b1b4d0c8e191894487a3207c1e8894288b7140c4cb84f888b3219c4a344578a1e13f222ac943096e0b02229c515032613fa191c32113460c8a228c93b096e1002227cd930a3e3652226c1930a09112e6d182571b491126346868b044510361fd88ce839f051c0e7840c888f1c5421c417d82fa24ea222c7710ee62552221c261128d1036206893c888310a44d1842a8877)) (q (ReplayFast.packedGroup 6 0x33f2357cc1d0496307a307c60f04491aa635486ae8dff274c2e746fd844a088a37cc18904a91abe35789548def332c670406980d2171a379c15112a507d62df81f50b811bae160887a8dd31c2c45285ca8dcf1c04378882f0bb11ab635682288dcb2e5c5d646df9282167c44785498b4e27ac2dd41ff83fe152236ec9410b4222642de46d9894e124a369c5a9028e1752124c24b049225120ecc1d7131a0762366c945048a0da419241dd927a078c09c81dc8997132c4a246c7878e02bc1d0469f8c6e18cc1114307907a251a059c30701661a7a362c2ab13420aba043c93d03ca021c0eb46c38c6612c235dc8291056088a35bc6f10bb1159e2b38940891312244ef85e48d6b1bbc2ff43f390520fca02cc05500b20372359c17f030a100a03ec07d1269077649e81db12fe0772358c639111622121f9c6f50bfd0fc61f883f28d4f251c484893c88a7114c4a4419b833a066c11046a5847e08d2351c07906391a8631c888f0ac91a7e046806d0a65160631c85808d3b00c40b184d08d370ed440489448d3320cc41a82228d271c042ec46898d121fec1d889448d1320044a0424b84961bf44a0468799c2338c1b78cc7195232ca28dc9450fea146a33ecd2d1a8519be6968d3e8773348c67f83b88cd7336467543c5878a3322333ccaf199118b66578cc28c57322464f42d985b231ca314cc5d18e515ee62e8c788aeb15ec2ba4627977e2f4a312cbbf17b115be2b78ba88c472e4c5d4461d97262eba1cac395170918465a88b6686ff0dfc5b0460d96a22d822c8c5790c5a336a2bcc3c50c5633121e2c3c50c5232c21e2c3830c4a32821c1c32d0b22322a196c2d90af231d216cc2d9065a0e0c1e28c2485b30b6462f432d8c160cb43118bea8c17182430e8bd48c1315c43088bc08ae315bc3068baa8adf15bc3058b948adf0e543048b86872b0a0c2b78b7485070dfc1ca8b62845b08b400983e105050dfe1c4837f16a500b6007800d0456011413d802c8ad70bb43bc877b05c615aa259c22f106a1a2c25941cf8122084c0e745139162189a257c919115d0e1e48b866e84cf099c1c3426984ce2b7c134857115ed0e2613383890a262b82227c4af089d18d625786348c5f18bc31a46659a92356a330cd4b1ab1197e6a48d588cbb34a469c465b9a5234da32cccf707b1195e6688ce68cab333c673465399a23392328cccf19c919366538cbc8c9731fc64a464999023252323cc81192d19161ce8c6885ab2f7c16a464397c20b52320cbb7179518f65da8bca87772edc5e64391971a2e7a005c00b16f90e1e56f838884cf0e1c1338ab4870f2ac4565434b9b5a0d2a144cdad1b6107b60f68b68801707b40058b6a84e30a245aa41ed8c7a0e1c1dd839103da09c458e463d85122d6231dc28916ad0d2e6d7834a88973684225444f9b22113a31acd8f089d16c66c685b08c63362c2d844af9ace12ba317cd65095d15f66b1857c8ae735842be43db9abe0f6a1eccd0507b10f2e68183ca8923340424885731a1912462488d188c5b3304315ccad0c533274312cc870b2331c42bcc2d918b50e76615839c871f30a41c7438d984e0e322bacc2307050b661e285750af2308416c8c308af315e461f45758aea313216acbf105a90d065f7834086632fb4198457b97d20cb21e2c623078a15ec5f3859117ed15ee2bd8c048c472f4430ecbbd0c232e9c306cb910c172e0c304cb710adf2d7c1cac37f169d0e2657a826886ff15c42b7839507122c5c579837e8adf15bc5a0457195ba144e5588ac682e7291c0b943dd948a05ca1a5c3dd069615c46dd434b8696370a1eec3dd0a2615c46dc451386963702257c4af1af6144c6b844af895e36122bec57d1af2144c6b7457d895e360a1edc3db1aee144c6b643db895e36021ecc3d90ae634421ecc4911a390f2e1e585731a1d0f2e2488d1a87730ee42b98d0a8773124468b439d873a0ee416c8c38877315e4623439d8aea31521c7c38f073a0b6461b439d8af231121c7c57518a50e361c6838f05b230d21c7c57918850e362ba8c5087070e0c1c682d918650e362bc8c40870715d462742d585aa0e0c2c88bfe870715ec606434187b60d042c88bfc868315ec605433187b20cc42c88bfa866315ec604432d87960cb42c88bf8865b15ec603428985120ee40f68b1b071d0a262b78b4484d309a41ce838d07062c62134c56f168505ce1a0817304d20cc4144832d0af9168e2d1803512690f5667e8cfb07aa33ec1d88cfc87ab1fec4a243d187a20f5449b450b8a1624f2093c22f02c204fc09345ff80021c9438186ea80cf08b403680668ad300042b445fd845a02ac0448066895b252428784ac88af115c4a444b1845e12c22fdc22d011a019a299c22d0a6517e610986de80cb019404c835c8bef0d8c4bd835c8a0327743f744fd929214044dd84fc8127024c07c40a9846202a22fac5011291140e28189488bd31a9449e45e78d4224f22f2c6a31279178634f893c8bbb196c49c431d863a25122ecc0010dd5175e435894684af095c48a45d590c6251a2b6c7631285096e12d856c81b7036c49a45d38f7e25121ffc81907fd08d600082348ba31d0c4a045cf8e8225022e5c76d12850f8e117812686370c6c4a2431f863e2512190c32112890c961928944847308e41f145c7845a019a06ac0d51269037e06f893481af) (q (ReplayFast.packedGroup 6 0x135427584f109de1f0c028802b09021f04089893f0be208bc2f785eb126e1f0402941139282202420187fd022604ac1f1417d9282091c29e41158e0e1762089c09d08061f1c061842a80a708bc111871b127612dc2548943128e1c0c1fd88030f020f74216831d084a05240af814d013a04244a98227030a013e49d803d041205f201fc8e911b100ae02887c30abe24fc2a9855909aa13ac26f84f109de045424587c90806202c3e48403127e00ac2f188048057045449c87c9009e100c399822f127e1f042f885ef04460ccc2f589370bc624d420187390bde17c42f9836911321bc43578443007e1f4c02980dd006a00ac02b85bd02261fd412a84170f450cce4068313049a17ac49b87390bde17c42f985e301ba00ac02b894707f617fc2ec894308860cca406c12d0849202e404894086670f3c15e403f8d120e2c3f785d10e8e250c01f82dd0579013e201893f067e0ccc2f985eb0e72013c49b80f912d624ea404c5e3100b17cc39c87ce900720cc3f348018e0e251a0edc93d03b625e40eb47ff809224da0bdc93b02f225ac0bd47fd82520f8c05c81c08f9324fc3e483e3018a17ac49d817902f625ac49b47fb8092135a3fbc12d08491fce12486f506391f9e38d86b68f9f24d401983af01b905561d787b8822b24fc3f3809d022a1a0c49e81271275045649f85e3126a05544a38939127e17c411785ef04461cbc42185eb126e178c49a85f306d218e43e4843d08060fa410987cf01ca045415b82aa8fcf1f9c0b0893a8fcf04b41f142ab911e22120aac09d127e04643658938823308140df411592820ba41d780330555014649f85530ab213ac278847708de04541f1836b02aa068c2f185f30bd624d449b87b30fce031408c840300a203923f3c17b041224ea0aac49501c5015602a802b02f1053e0a7815512a504563e484030fce125408a47e98e0e251a3f3c413127d1f8e34487f506391f762f885ef099d1f6611183fb0e0e1f5e38d85d88fa7178c2f980588f9304cc49d47c7927e19ec47487c711b2100c3e447d18bc617cc39c80de8d4f027409386a6822b038c08a87cf927e17cc2f5893701c61f3c01e893a8f9f0394104893a8f9717ac49b47c9826a1a9a3e3c827128d1ce62f185eb0e7224d2089c0e50226038a3e2c12b03d51f0e3e1807912691f0e2f1893e8f8317c421a45ed8f76013c2a68226816302c42f689368f7f31b44a18c8d191e163462c86288f7b24242d247bb926e03fc04280f68db3125436c47b99282091c24d82a88f6f06fc06881c28f6b250412082b08f67040c08289528f63052411344859272186c44585be809b252428784848097013402589428f53126c2bf440d9292242420643b5874a0ebc1da87ef0e2a25023d3c0eb0712041c56c42a792820a9c4d682ae8f4725143d1831a8edb251403c876d0a3a1e8e4da831c8f3b145418e438b8d120f441c587ee8e1b08cc11446af8d321ada32cc24912810f76126870d0bb10ec61d8865887731abc1d883b887b70f741ed44918762124231dc5990c7515d61ea8574871b0f541c646098b3205cc3048bd8871f0f541c7464587aa1912138c59904e107b62cc81ec865b16641ea817306590b660b9859907aa0b622b7c59902e615ba2b8c59902e615c22bcc17307aa16642bc438382e616641ea8383193d0dfe0b9859906fd182e2cc81730c151e6e0b985990c122f4a1cac59902e60e52141c59902e60a0a1c4c59902e60e22075c59902e603aa1c8c00b07210f162cc83d502e60f12317c3dd0c5d113e1ee844e8c6b0f7431a457d87ba15f22b9c3dd0ae51976357865c8cb71abc32d43cb87620f2a1ecc3b119f20f623c9c6af1a491e463578d26849b092c12689448f1b07a45e34787926e0f3c07b82f90116011411047818e061cb23bec13d044d1dd60ba899302f915ae641856b19091dce4a080310d891dc65dc81fd17750de6341843c86e30dc41bc89528edb251403c851d0635180e578860315dd09a64a28cab06de09a23b5c1730b322d741ca42cb85960b344a940d9926a03644b880dc8ed331bc4a18c9119261d9e1688c7718ae31823b2c44b0c6211743b3471984be21e2386c7130e32088a375c88f0dd51c2636780791269002e2cc8b4b0eca002a357cd1f060e34822cccb1302622c521eec599128d05ce49c81730b460f721eac6af0e1a25121d8ccfd19f60ec41ea870912810ec61d889348ecf36cc1a5476584e207b21fec949121220dc1fe403b807600bc26846cd86461b34113410795e2041c5774763874a0e82204c22309921884204475f9272088c160861303e900e6017803909a11d764a088910b4d0ec63ae880d076225023aec80b12891bfe37f85d085a70b4c113475b892a254a3abcd571a763502376c6ed0bb11d465b6818b16dd1ae65dc86b917751d365ae860c84d332cc133ccc719b903ae13380eb04d1035e01a85a101ad1d26646866398c231da032cb6d0cc62dba029c0db01ae019402982268dd3036c02980d68647251403a836d06450df6669837d19a91b7e374894283ff167c0ff86de8e8734bc6a04741926e023c078473f8122162a39ecb8f172d0d8e13083628e7714442824739820224da39bcbb90d7a2eea272ccd309ca335239ac88f10f51cb637785d88e23020c054470f807a05d2386cc1d049a307a384ccfb0d36) (ReplayFast.packedGroup 6 0x326c64c82f70f1e25120c2cd4d030a353a261c4c3128622944a346fd8d321bf2303c52111ce0c82302c6050c0e08a208dc1bf023607021d4c3a107520e8c4a948558fea1a241ae813d063908b625d822c897b12f44a44843928601241e482ba8f23220c4f188788f031bbc07d85d88dab124432eccdd19be165465f862c83130bdc3c58944830306040c484028cb72ee40fc8bba8c83252428887c2877719041dd8bb917762ec45d2899b17450bf6008801705fa09641e1835887b30f6432e438d87b2196a198c331071907b60f68b7a8cbb1e4432e439d8f2234d21c7c38f07aa0e746354659871e319a26bc38f18c90f2e67a83ca8987130c49d42059272081436a893480fb01f426b4531836e210c29883dd0cb21762389c935020212ec06e42f18b7208841f882f081a31e2c06846e78d122152188c311128d1a8e4a2851d0d45075e29081d682571bd409546a781461a9a1bcc379127d159638987808a671c7437344cb8936128c49c86390ac90bd637784ca80e30bd43418071011a24f2038c683127a01c4299469d85161a722c9c593128108b6006822c835f06dc0d748698ef2158c3bd870c90071e7c401418588da06123bac775127515262a4894090cf19dc309863304491b16362894087e71e241f946118c761842432c937010603da431c7310e5e088a1c2c8eb0709215e33d834290ab1fd43fc884d1281214e37d894090a333cc1e54047808e1342426c93500620372423c2750b49185e30b8224907b06bc11143f587ea0fdc110440987920e820d7c1af035219cc204425d84ba178c49f425d93ba24dc058893b07a2008400f893507d2021441a40b18162097449a46dd8df61b7241ac93701ee25ac07c43b18762196a419c71f12811ff6279894685cf0b9c3fe895290470fa406d404b809624ea410c93701ee25b407a406180c201dc0e1481f926a01cc1a7481d904a2294358479399ba12463c98cef092107660108019127a13e404181d890332db40c68b6e901b076449e480b812e026c0e148058d0219fc111420f841e08a2357c021003e006427c86ae8ffb320c16d8c8485cf321464182d705ce1fee4a1858d12810bae64189b319090b6e17582db128519ae33583b88f9324dc1e7804901f11f1e3c782f312891f16397825e899f1c8426747c3929209cc4dc85f48f4f17c42f784c886232294188475b8286089a396c93d1746165c388cbad17851c1649a8ac50f4d1bce3fa89408d7327643f746b584ea1cbc2ec46af87d21c4227cc1e309f11a963ca8799044517ce01882a88ba712643ad458f9792163c5d18bac8b0b0bcc29a85168a3f250c13189a5098d0bc612c82f10d4911a635c87370451118e6a68d4f08c611a228dc47708de1002027c9410936013a25fc08b0b8d12ee05580ad044106162358947044e21bc0c24481875a254a22fc7911a65105e4cf832086f717c42f7822286e72514122824a80f701e403d851a81e703c44c080f286bb1a243fa832084c317c449f402b805620dc4a3402b805608bc49f84d509be13bc3e085eb0be217bc49b826106b90d8e341890b11b10d76117822306ba1cbc2ec435d90020cce22185f6855b1c942ec87010e0a17da130c5f1045e17bc11185e3126a093412586f5025a04aa12ac35f134a0d72125c945064a25cc18f42498e0e0d8a0ebc945075e01e41904153879e250a0a8c04908bd0536047835e826b24ec3fd807d928624ec02084b7098e0174228407b80f601f2089c5a91275034633d88eb11b1014e341890911b1000e0018377044d013e4a0827f0a3d00ae01589450f1608bc49f84d509be13c427785e30be617ac2f885ef126a24dc111804f128e0fec0688113128605340a3809d038a02e4029893d0d06242446c88e70e5e04ac2ec870704c20f3c49d83590092024415e84370286084c09a414d89e213ac09683e302c224ea09ac3e901c904ae377824b03d62502089c3f30bfe1ad41258941025a07aa068c9370f1624fc33d88eb11b2242449e80530b5224ea029c13f1275014601980d8809f24fc01585530ab2135427584df09e213bc240847f08de013c02885f1045e17bc11189450f161a6437a89470bfe0952028c9470bc624d403d85f1045e17bc11189450f160fec02885f10bde0fec1178223128a1e2c1998585128a1e2c2f585f1045e17bc111837706e60dec1fd85e3126a17cc49d8937096e12a44a187b312a617fc104805304921bd43e24053882e0392028c4bb1282174c344853d049617fc4a184b71275013e49f85f10bde17ac49b89450f161abc02789450f1624fc2f885ef0bd6014c49b404f927e17ac49b85ef0be225143c5804f0ffa19ec475894707f62364484893d026a023c1f180d103ad013e49f85e3126a01442f8822f0bde088c2f589370be625143c5822707d200cc1a780dd029a1a24027837b0226129c0a98943128e0fec2ff82490559044e1008952809f24fc2f18935006617c411785ef044617ac49b89450f1604ac08988eb097e09242168425055a057c0a8809d00ba013c4a946af80a625022e9c5d3049204b421244bb928a1fd425d458592821c6c3964417807a089a199c703128612dc49d4255928612dc49d4185800608a2089c201022504ae4a286f511ce12fa089c12d038210ac0b686f280a304f40a18584805708bc49f85530ab2)))) (q (q (ReplayFast.packedGroup 6 0x1fc03545758dc617e2266c4cd0ae9255e4ab8d4c930f1ca443c495f97861892304c95f09f10cc63048330930b204c36f49838a6a07724c0c50f0f8525fe262861c92fb1fd438f87ee92f735441edc57307b5099e13383ca924708240034811991e248a2d8c2130aed11762f78862889f2b6c075410d95e2043457743db889e0f6c22585b1051211741a5430d879e0c323f8c7f110221fba187c30f126d25e6079893691e323c449b40f3811e082c0794977844e00f417c492d873a3512339c6731259164662c8941128631bc16888be8a1b320c642850d0b2125d66a283cb08bd1efe292843085d7248c17587be92e731dc4b24917922e07a45e1496d89e213540df496997b60d0217bc2f70c19259e02e875a8f6b2ddc48f435985921ed2186c30d06b125966468922861f082c187496380e60f7a4b0c9370a4a0d443d9883492bf0b7c43a495d832e0664110425580ee026c12a439787a20e5c3f744e9832e13b4274435981160d624adc99503a9256649e818f027e16a24abc46b1a9d25462628b9892271314311470d99a633541be870c90d3244c4a4462b8c5221a431547df98c631da386c7df0e19253e6468923196511a64a1825305920b0a002c6ad000a11a248bcb99122d25361988b9917ae245e5d1872d175a245a4a5ccc70f25171e5eb833080d701ac2e34933811e16ca274c19909d20884498c25904691d263a489228c17182c2ba492f8326233a235c46b08da089a2b4ccb5198e19742b48cdc925b188430b492b810a20d2494c043015a1a72493c837124b18e415548f584120be2293c527044100b6018802c91e3023c07943b790261ca43f7425b84060edc12d47f78a221fda196c8f511e2255216cc2d9065a18ac47cc2d118ad22fe314862a90d71bbc08a485781e624da2bcc94911d6215a2b0c71f110905ce0b98579197e165433541dd83ba15823cdc8f909f51c5e09683e28d8f0c141d386c685571c5c155474998de250c4a08c5905a21d22318c631128d1a4e37a86928f1b15f43b2477986fa089c1bbccd306ee3352001ccd319aa0df400184e486b7050c1ad47058dea1c0c2ec46ad977207f45dd4631921e0c422fac231045112c631084b08b3300bc35645918ef208a22b4c36f1951149e1f3856889e7251c69d8d4109e5141e318845c87ab252428385270be90ee629088e708490bde45f870482e70bdc45f878d10d60ee41ea81730b321644675476b8f1a22fc3b5462b85ee18aa304c8bf0f1a1822326c2f70c99129617b84a485b322fc3c682d88adf22fc3c6856e8ae322fc3c685708af30bdc3c688bf10d615e21bfc8bf06fd182e45f878d0c15133645f878d0f350a0e45f828281d722fc07544c58f1a13121c8c78d0721002e3c6800b171a2e821e2c2f70f1a22fc43583c488971334225445d899a1172491c2f7194524863c68b8a923f1e345c4491d85ee329248dc5210a220d0a281c9490a0e149428146ad806e1342355c9490a06266413943838d561ab2196c78d05ee22fc196862b0d660e0a3b2c4cd0c6a1d9248cc1e91745245e5e28b8f0c452456445863910f50e563c688bf16960e52312c6250661206e40d8896922720dc2db477b825a1dea486c8971281242e0a48111044d241604c805b0eb5240e1e68008870b25243c583848d6731b41758c6e899b13344a38d9b12223672266c4cd1279163e5d9858e82a305444a141818d66060407141fd83fa23fe0fc82268f1b2dfc0ca8b808d0b24f45d28bb10f19065649f8685032a24f2214c42d131610a234dc69b128123f666388b39a82337445948bb8a6a22ea47dc45f1a891cae392872b044523ce4a4853508ad17ce1d785f291df100c18f48df875e237a476c24703d5189e3138574809f25041138033009d2396123850f0859238612382b091bf00cc15948db8c5a19aa46ac40305e60c9a469c3af0ed923164a183cf00922312468c2230d4a1762467c5350b5123164a184b704fe0aea461c12d024d0e2645f83890e0922fe0588aae917b135c63d47d78f2a1f5a391c71d0e46088a229c53505e6145421889c508a522ee1f7855f060a1cea33cc6770cf2088a301c3ef0c8107ce1ef81f305950e261c480eb0c062b6a45cc449127d1f6e31f82248edb2514123876c8e1b0ddc3ed870c916f320c2b18c84916b0cc45e18bd690d3320c4348c849167124469748b1863a025c192433190d60cc22bac86b0ae90d0643583408c8721ac32142d590d60b52196c86b06590b6643582d8870721ac1c1470d8e1a089a128c251046922be1f8849b092502ee05d804309a122ae1f3843089a71c8426948a7886a08bc178440b92921e2c20548a192921e5c2d2489f9062185a44dc199061a022c033473d8b2a32fa2cfcbc70b1e165c39e4567926e012407243f992820fe42b3859f0a911dee28e81be8cd32db43348b6e8a1b320c3bd8c84841f07d410785c084b7143412d48978fea1c543f744f39aa2354c2798d2b0cdd06166a68d4f10e2061205ecc83190a02f416945dd8bba274c2e048938d921b444aa4891800a08a2441c1eb093621fe084842c90ef08143db46af80e61aba43ac1e703c2254a439c0831041098e4a182c512da098a294cc830a52321240fc93501fe207a240c3b7090121be310822490db148428785ae90d72f941028be283db07b45ae8b6485ef) (q (ReplayFast.packedGroup 6 0x273c4478947088616f42d184d1044208bc3d388ae939f058c4e749db92820aec16387150eee1bfa4e5c0c3021e05ea37fc6ff1281260e0a382b892070894361813108550a963658118853b1b2c2bb429b85360a7406c42a385460a9406c48ff825e0fa20fdc1fb03ee089a478c7f50e3e1fba0bfcb4b02fd0b6e49b804905b60b5c47a48af8be217bc1bd80fb10c61762455c9370092082c478481d903a2502003c1f1000e0b2a11cc105047114e649a83e901b2168c01985bf044e01cc29c487383061dd22f0c5e10bce279c49e481d85760b1c38a87770ba11d362f885ef0d751d2e221874b05751d16394881c8e2314b44a946e38a5a240a368c197033216e2364c983127912765cb87110b8d096e24e825a82ff18443a68910800f05fc003464f83261444461861f8a6a22aa02ac3ef0c7201522eac937016a1b8a14fc7f5039f133c1cb4061926e1114371405580aa178c0e78941126a17ac13f8060843704bc0e281110855073e10d85eb126e1e2c3fa81cf0e661fbc1e8829f0426082c2ea429f84361fd43c581cf0e661fbc1e885eb0bc624d449b804901620be43c584b70d4e16e4117816106f6251c4e380b5053d17562f18935126e12dc35385b902c2065c4a3822f06f6178c49a80b1126e01243c589c713ae1c5c0a38133086e0fa404887c8853f275c1f441cf928e086c2f58937079e073c34185d5042615dc36486d10fea17bc2f880490f16093425b83fb00a6237414f84430d6a0dec38f888f0efe21bc32787448bab178c49a80b10bd624dc02484b7079e1a9c3dd8567088a0fa425b8947016a058446789ca888b048409d82c6839f178c49a85eb126e012449e820b11e1019e49b80ff10e5018649b8929096e1a9c45740558bd624dc2f180b1126a276c30f86830436178c49a80b109e2135427785eb126e01243c584b70fea17541098577040a1b2c36886c911fe264c02a893701fe018441a871f072d015601584450e66122c2dc839700da019c4eb87b7039e039c113805501bd276e4a08929047a276649b86a7044200ac07f80850f9123fe2f1893509e2135426f84ef0bd624dc35388ff005616e422248ff84aa01cc07f8085101602a2222c21b0bc624d42f589370d4e0f3c2ea820b0426187c27884d5009200ac4a386830bde17c43c584b707f6242402988dd053e04842f189350be202c4221811f0d6a08841bd81630c4221bc01d85e911fe09aa14fc7f50f16093415d82c7112e1c541ff8445053e138c44a85d08bab086c30f85e3126a17bc2f880b10bd617524ebc12102760af24eac1e31399175649b83cf0d4e1eec01589470b720f3c024878b096e0fec48489cb112e271c3b0875906f618842ea461f8bc624d42f58937009224f410588f08c1f187c30749d3824204ec13149d1810a0f7a4e5c9cb057523c649b83cf11e10bf602082cf0a3d086e10d85e3126902de49b80490a6a0c3c04782fd016d22be11e88af139f0584110421b860a086c4a083a70522157c20485eb126d273609781c484370c1440b893d0e3e223c3fa82910abe1e2c12685eb126e0f2420482a30ba2086c4a3484380920f244218777058d255649b8505038a057447a821105f2033c06481be8eff1c7c2f589370437223c31c883700a6233c44288e311ba054410d88a30efe255444986d706f1272e08f822102c601f24e4c67b0d9627024e3c83f0ac9219649b80ff10c9270e49b80af126e082c04783c70bd927064ed857691372f0c1a047bf81d60e2456d889b1589142628487be933b135c4ce4489891224f24dfcc910c9926ee313859705c915be172856f137526f62c68c589377165c313485390a616f2227c44f0c19212642485bc851b0a34498474b92821c543a585d0936f250c636858d117d1b1e14386c6846302f41188528936b06e4272434b928631bc168897285130a241a549b3810a03e24d8c3fb00a5102605784088bfb196463d419d833a17f24d6c3e7097d26a62f7854a8d771aec3f38222934f239c413497b8a2a0bcc226414d8a6a05322a6c5250a991a4e2f885ef0d321a4c11140ab926e02ac4bd4691816217ac40f8936870719c41c18690934b239c029472d8e5a171a302caf10c0a2bba4d1c1310fb5267e075860c933b31ec4cdcc91123d266628a8079038525d64ba8d54932b1a9c29346d58cce1b52413c82700a5264e409889692f7022c07c4917971e2e5c30e8916923b33346704757816e16ca304c45f1a5e35143ab8d4112f50b965c785710c4e246426641f390ea0b9430441f183e607c416547818042020c285422d8026005411646b58e3606dc3c04643835606c435a438f8c860e3a16ac2d5071d1916321864488970b54322428988960a22326c91d0c99248648e8cb8923f247465b41ed83da24821a0cbdd068124465bc891e8a87251c4888543127914e61028538924f17ac49f48cf914a249a382c8290e091a4e3c286929177233c49e45f38be62502229c4531291205e0c988ba8fff204c4a183d1102e1ffc2634531836214c21eec1b1036e0f7244dc5db127d19ce4158672805b02b401646a78156226a052c0a50d4d15a633f882b0c421b0a134c56904d1242e04d890a9323119423383e891eb24dc3d988f512a5263e03685fc9317084c17c49898a2209ca127c24f04691b8e1f482f88c63251c310863080d7) (ReplayFast.packedGroup 6 0x168416b85590a1216c41b08091010a02c438a87f5096e0fbc44789370a220124274803b0d3a279c2d185a70eee0b1c1298227025e11e42124509816214e2281c941093624a43fb899480d701ac11044e987de24c445585530ab2144449b8049132a13a44ec85030fee1c5c2848543092a051c3d9898b0b150d8649b8049096e02c421f825306c2050c1634539896e17ac49b80490b42048c16b8559083e144403d83ef009e10fc29c8429084a1fdc08480850e42265229cc47905ad140e49889d909d210c221fc93710ae20d4104810502020fa40978425084e14e42e942d78b421fd425b841f07de223c05d85eb126e012403d804f0c721b64249871f093612642a680b10b9224c416b878b11e217bc2f88761087d0b5e49b8049100e09dc28189e70a5a0d4447a85a3058e0b5c2d345c9896e17ac49b80490b420aec027807b01760fbc20f86d9092612642a6849b0e3e1fd428888ab12620d4449e89470a0a09dc4ae878b13ce1dfc2d1875c8a9b24dc28883ef10ae0844058883502021ecc29c8427025e0fa4091854d0b631e0c4c94123824605422d0c5eb079e24da29cc46702d6057c23283e913be089a20fc5eb126e0fbc027816302c226521d4c3fb10dd0e8e207816b03890a3649b881f040a0862035c95d097601aa05dc5eb126e012431c83c9015e02ec3658219074617ac49b8639079202ec36583ef0092013c14682a0874722bc073830507de157c25b84930936250436c8937020603fc05783c900921b8c1d489470a06233c03e43838c320e0a05dc3050abe12dc20f83ef0926126c4a0871f0fea126425186d90bd624dc05783c90092013c20488ab127a0e8c05d85a3019a169c17c8843042225843f589470efe09da1d1c3ef051a0e8c2888937015e0f242af8049132a25740968954883f17ac49b83ef009e058c0b08994867721041124219926e01242d882f88247048c15d407b8c7201ea107c5ef067501ee02784b700f61b2c2bb89c10bc624dc49a80490432258c29c84b700f61b2c10789c1126e01242bb821912c6157c2f782610a96107a29cc9410936161c44f82c906f6000414d441f8bde1b0c07d833b8fce0dea10cc07b0bc624d436589c1126e0fbc027816102c62652107c33b00f6186c25b83ef11161b2c2df88f70bd6083c02783ef0bd624dc0b081631329083e249849b12821bec3fa859b0e3e174420f81f50432083c2e48383115624f220fc8590bde152a19dc5e3126901ee03d882f10620dea03dc88b0bd601ec2f18935115624f44d3894680f701ec2af85530ab217ac49b80490a22013c25b86dd0a7201ec2a985590bd624dc288804f040a1b3c49a841f0d9e24d4102807b0abe154c2ac85eb126e14443fa833b0e3e2214003878f09da23c41cb87610d22214c0a8433b8d9e24d42f5833a883f250424d892909d2107a29cc0b10aee084c2f185ef0be224d44b186c306f603ec3f3872f1282126c49485870b420b240f885d504d602d41c585388fcf1fd426787e70fde0e5c3acc4430eb20aea4b1c2131305214e1ef81f11399001e49b89290aa6156402483ef009e12dc27489470a121d14003851e86771bec3fa833b126e012425b83cf11561d2c49e86b5128e15a41bd46dd809e0fbc2f5893702c605842f18995126916860c9895d127a00041bd8569128d107e4a0858703e207142ce812f12c501ee2f58937009214441f7804f096e1b74473878b11b216843c588e7009214441f7804f096e0814367893500f6239c46c85430a220fbc0b1816113e60f9c282407b8926126c20f89410df61fd438f807b10a606fc2d1819713ce27ca2d0c9f50926126c4a086fb0fea1c7c2d08853126a168c4f3857704260ae405289948dbb17ac49b804907de12dc36e83ef02c627c432046dd8926126c4a087f50e3e1b7442989350b46279c4f8864093eb239c46c854302c605844f983e70a0927ce0cc852693e3064c4ae893d00020dec2b4894693cf02b42684873827221ca146c3030519274616489e6934f1e2c4d342cb894a1942003c2cd126e0f3c02482cb0f660804104800713a2215a12dc55304b507c616482cf03e127be28a8079075e0f84193481d80920f3c40e49eb914a24924f4c6cb0c3617020f8c1fb03e1279e12982c48b6b082c2da46f38e6609fc37987ee900f25744c446dd9282201c36e894093cb176c562411f8dde047a4f1c62110cd022649b80490416278442b80890b71075609c81e303a9102e4a4867b08151aee4a087f511320cec35d404f809e17ac45585e3126927860c788c293bf01cc0544903844215044614861920618544308858809f013c4a4893d128e20dc2db473f84261cfa0b7c183044d059e0b3816f00c51c8601d82268b4325042d0888f0e3e16f219dc9410e420cea4eec95310ea08040e149db821206f20fbc1f7038922be2d880f090ef21dc2bb4445819e1eda051c0a30b710a8649b8577139e084c0458856853724dc1e780490d9612dc2f18577016224d410988570116273c2ea4169910e221208fc115128d01562e9842a809f178c05883ef00aa013c368848d0c81013e2f58937126a1a9c1e783ef009212dc222811f047a24a44e7895d04421c5c099806107d205a43e482a30536021402782270542018a08fc93512821c7c25b89410bd624dc353824d00920f3c3fa89db023e))) (q (ReplayFast.packedGroup 6 0x8bc37940c1927e1c1449f85e3126a1354373893b0dde1b0c47f893b0d86105449d86c3025e04c449b893f127223343cf87a10d3e178c49a878b128a01e438a84ef09aa13c42a985590832108418e81f704961a241d783e90806060401e86cf040a2664060811701c61f4425480570df110564e289391192233449d893f0f3e1e8434f85e3126a1e2c4a28079126e04c409786dd025a13c42d184ef09aa0ba411f842d0496100c01e86cf0dc624dc49d84150496242c01e80b101c91c162f589368de708fc06782e88ddf17ac49f46e78f16251412281f68dc708140e142e9926e12ec17446dd927e1e7c3d0869f041624f43e0886f128d030649d8937007a22643ba80e5028e030437e80630b361ddc2d346cf8aee02c410980e48d8713c43c58945127e24e4466879f0f421a7c2f18935126e168c03c88c909aa137c4e281190aee02c43e08213045e050436181470b5215a44a34141926e086c2158425028208fc1f482e98442010c07241f383c607ca170c0b902f507ce0f281f305c20ba411346bb93a6092c0a18263824a098a34ec46f02f51a4627784df127e16d4156837a8d0b012c2b646818be217bc33fc3fb044610d42ff45f7824217da312c7970fb101fe10981230ba901a603f80688c3323a434c88d88c03021404585a08bdb24dc07f89b28ba3022c11645c9927e17c42f786990bd624dc3c584ef09be08bc015837b01361bd415645b589e2168c1b685a08b47022c116453d916214f22d0c02b0441153e2fb835d088d13ce49b893d011e082c16e85ec87b734ec6988d4109e6355c1ed454d806212ec1d787f90dce1c4c1f4824111a9152649d84b7009216d215ec94309860adc15d89ab057914e6500887a87f3250438a83f8882f251420b831e8a5f2e5c3428bb30b3d142600f8019010a100c1af45039286204c394870b0ad9025604d8095063d13f60c1893a89d30db404280ff0151134e1238326899b15cc3b244c58abe1572233c9490f160d0a204c3a5081102ce05983a2887f24dc07f892a883f2e9426643d5808608821bfc93715b6041c1bf43a387e2240a1b0cc57136d0d6e4a182bd135e0b0a1a3c7030d6d05be5b68b6f12761d440b743318122180407842dd927a04e42d442a192921a0c3de4273814e03140bd425b92921e5c2a7420f9292241c45041f783120da412541558806092a063c155128102363f7872506f502265628935126e2b6c08382e480f70e2431d8b650f6a18342628917171e15c419889190c49013e03d827f009e0a444a084130e661fd40468501115624f414786cb0de602c433880890dde1bfc31c874f115624f4338893700920f4425b8219054222bc07f80e7016a175416980c6823f23ac4d840c784a60af2046c413011a01ec3c4804f0d9619c4044408d927a17ac45540898bd602242f58937009217bc058869f06f622bc117811e81130f3c49b404f80f60a4414a85eb0bc624dc49a8049009e0c1c4a3808900f6178c49a85eb126e0a54353852a811325242db878b127a1bcc10583d1011a0fc2027c07b052217ac49b80490bc624d42f885ef016209fc4a087f5051e0a54399804f096e031c3c586f307a2251c1fd8089127a1a0c4d385b7123625744ca89d9045e04b43fb837b0256109c24c85ff0bb21bfc1d18443057a0b6c10886e2823f022c2dc40c780f60a442f589370092178c49a85f1016209fc4a087f5051e0a54399804f096e25244ae80c70de60f444a385110c82265423a85590aa608bc09687f706f61d34095842f038a1c1422186ff02d60b6c15e408d811a215a063c0fb045e2652057c0c7019604bc0de407b816217ac49b8049061e01ec4a4893d128e20dc2db407b800e178c49a400780f617ac0038671115624f2003c5eb000e22ac49e40078bd624dc288834700f606541f7804f096e047c03d867f0d0602bc28885eb126e01240ca83ef009e12dc3fa84d3000e1e3c3f780b106f61bbc12d85590aa607dc24d892907ce251c3fb87a7041d07de1e88511126e012412e86ff0e9e131c16982db025e07da12dc3ef0f85001e03d86830a2217ac49b819507de013c139825b093624a400387f71329096e03d81950d0614444a385eb07de09cc2ac8431111e1a0433f8937079e1fd4024804f096e02c42f8837b01f61bbc40e874b0d76094c1a8843e823f250424d892904b6161c249855903e207140968994816f04b40e240af8a2217ac49b8049068e01ec0ca83ef096e157c05783c90db2124c24d8499128202dc2af83ef0a2201ec0ca86830f8502de49e89e1016e024c3c18103020a17c408f84fd07aa14bc4a942d385ba0b4a08fc68b0d1a232c45c8723023d0d1e0b0816307de013c2f58995126d01ee03d85e312690b5e49b83e9044e01fc41042c790fe1092146c103020a0fa405dc12f084a109c23385d280f717ac49b807b07de013c2888361051a02c405d84b7083e0fbc447836105ae17ac49b804900f6013c1a382bb058e1c543bb835b0fea0fbc25b822f0fee0dec24d86ef10390d6e4ca869d06b6279a146c9410936220c31c858707be178c07f80b105190d6e2d1854881770d8416b85eb126e144405d804900f60fbc02784b710ae0844058843f024616c44dc825306b60b1a1b0c5eb079e24da16bc5eb126e01ec1f7804f0a06107c2f589370a2202ec03d83ef009e) (q (ReplayFast.packedGroup 6 0x3dc33d868d0d06112449e80011186275410584bb0bd60c5a07bc509126a04844a08939113216fc01a80c1127e27042bb80b104260ad407f80dd09d201dc07b882108310ad62bb893f0162270409089411276033406084ef09aa137c278802b0666084c2f78939113216fc2cd836312761c6c18b810b0172251c3ba834705690d8e2f7837b0dfa0d8c0a3893b0d2e16a21b1c93d0ad2251a199c1c111d207cc4138946862f251c0f0c80308861bc438d8001036e0d1c3128943066601241e78787120a0d6a01bc02f006e11dc23a89e68243142449a84df09e2048403c81e1029a24ec0f9c93d011e20320f0c509126a0ebc26a84ef03c2026c26941e189e2142449a81210ba213bc2a98559138a00ac1f5814d127a07840f181e703e60954008823b046a27bc09284f90936237a120c9350476090425d822707d21f3a12ac3eb126a0ebc25d8221109a00c408283e90a760904159414d9212251a090c509126a0ebc26a80cd11da030427784f1127e00fc0e28079000e046c4a1814d11b2239c18e823b024224ea0a6c93500f213bc26a893f0aa61564346868b0d061cac49e819d03c607cc0f2802b07d6106c349814d062e100c071849711bd0536277819d075e030426a814d064e0e5c11d854d0441001e278893509aa24fc06088ed007e07141d784ef09be01e4003855103ca095430383631279001e015893500f209fc26a893909de24fc003893500f20ebc26a88ed018213bc49f868311b2239c18e823b024224ea003c93d03c6106c003893a807f19ec01f441b926a0ebc18e823b083514262f1893e87b719846a283da887309141b4824a88370674190831d044204f4113802f0e2510661e883b512850c661058066862b24d403a80c109de13541da836d06410ac62d182210b32100c11385f70495070e123888281af24f449d854903b2273c11085b90b32089a066c1c301ae0ac449f893b019a04842f18934842f029c0628774824313bc26a8079125216d420b40cd83860ac44a080cd1276006401584f1127e178c05889350b46273c110848d0071033615880d70386085c18a893b018224e427784d509be13c449f85530ab20334104896b0bc602c449a80790b46273c090893b0806038c254827282430c7c090824d0bde1a0c156837b0d3e21bc4a3412192860f3c25b843f04e60d92066c93f1276030427784d50aa6156418c87150bc624d403c80cd072e0d740c084030b6a029c0218774819b13c449f85e3126a168c49d8419127613c42af893f0bc624d42d189cf09de135426f85530ab20214300802b00860ba4081812108fe12a44f380e3019a0c82090c0ad1276010c13985d508060c7c090854e8833215c0218221005602c43dd436593ae089a18cc93b12860f3c25b80490b0603c4042808b139e16e403e40f19286012405880f0862b24ec27784d509be13c449f855f127a0b74047820b101a06d418c893b127a082c4ac82dd003a178c49a898f06290c663648403063e04842a7815306c90c561f482e8842f17ac49f41c3927e17ac49b40d7856224e449f81c301ae250c027893a81af24fc341868b06f624f4277893f0bc624d42f5893700f2067426f84f10356035c0d981db042e027435a8221128200c414583af0f71070e06084ef09aa137c278893f0abe271418c8935038606ac20c85eb0e4a24dc2e882170d6a17644a086f50f5e0ebc21c8397025a126c2848314883324e449f8943009e24ea18ac3eb02f9085e381894681af24fc060855f0bd624dc3928935127213bc26f841b042e0e0415680ad08320c544a080d70fea225c3a385ce883724fc06085eb126e1c940d5893509de135435a85d9128209341d784190b6a0c9a1c0c93f018217ac49b81b7042e1a4218cc5e3127d070e49c84df09e224fc2f180b10bd617bc1bd89370d3e08940a381c30d9603442bb8695042624f404781d2838708940a3822f126e24d415880c11272135426f84f1127e154c2ac855f138a1a9c11081c30366076c4378946838724d403c89370f6e10644a081c3048a0c620e1c93500f2070c3db8937083624d403c8937070224f428c851b020a040c4ee85d308c210b447386fb1132236443089468a37037c012809307a225f220dc3e901be00bc27c893d10de251a18cc3191045106649a83af006216221c0c86f128d0ac649c800109be13c449f85f10bd617bc1bd89370002112434f8225028e24ec4a386210b51044e4d3811284a3005c0088251126e24d403c83e9056224dc44b85b107a214244bb42b192820ebc24d834f13de23940be82b10402057c1c0815712a5105619b88348537005c00880150a4d07de11f842481831e2c4a280c1128224fc2f18935075e1db2060c93f127223343cf87a10d3e178c49a878b128a24ec03c879709de135426f84f10182250c25b81f70bd624fa0fbc93700920f3c2d18509005616e435d82bb04b212ec14d89cf0442175401d821310ee089a060c93b127e24e4466879f0f421a7c46484df09e2030413089c9086a24dc3098867028e16a44378946818324fc49c88cd0f3e1e8434f85e3126a1e2c4a280791276232427784d509e2154c2ac80c1092a07dc2f5893e83ef24dc2d181f7127e178c49a878b128a24ec098812f08361b741258403030200f428d41f7837e046c08c80e30aee1f0418f83210426) (ReplayFast.packedGroup 6 0x30449f85e3126a135401f813109de137c08280ef06da157c49f84d509de03040038941019a08844e2803f0262063401b85e3126a01841bd4037927e178c49a80ad018224fc2f18935007e04c427784d509be27140088093084a109c034846f006e272c1bd812b08060ab2077c0ef055904161bd893e819b00041bd4093818224fc1bd824d0bfe251a03bc93f00f2104a034c02b09de135426f84f1138a1094213847508de272c158406192760184380847507ba1092030c5b101620dec000870104420f7401c8425084e092c23789cb0f61016666f8490800f24fc2f180611286016449b8939007e135409888ed0c3613c449a800700f209ac08d80690ab2154c0f884f1126a174403c89c503ce07940f1802b04820a6c12a4069927a0532030c06100b224dc49f84d5127200fc09888ed0c2a0304277893b0bc60dec49a8001075e24a43f9869080c324fc03c85e3126901662f5893e807f24fc01f85eb126d00fe284893500f204844a08509126a030427784df09e224fc2af893b01260ccc05880770e2a00fc06887f50b620e5c2798909128d00fe090894100ee1c5449f84f109aa24e40668509126a0a9401f8059092a11bc23b80b101820ccc49d84ef0aa615644e2815109aa13bc49c805908de024c49f867b0a1224d421c8121128201dc38a84a308ee17bc058833309e20334152893b047e01a4126893f127225ac0308681128d01a60b5803d0086041434f837b0b8208bc1128221028e01a40a7817a82d711bc23b80b109aa24ec06084ef0aa615642ea8401071606041904151884e092c18e815f07560e2c47a803d0302100c061817a829f13f4113410581820ad41ee407780b211bc23a8477127e17bc0588939018204844a080930cf60ccc27884d5019a142449a82a5007e24ec27785530ab227144a1804f009210e4030837b099e0f3c15d85d502a2110c10485d9049a03bc213815f029d018649f8633044a258c2bb4059816224e449f80930cf60ccc27884d5019a142449a82a5007e24ec4e284250856091411f80610d1201dc4a184b70092041431982250aee051c109896302ea273c0878058820b24ec03b8943096e04844a084ef09aa01841ae87e5127e13c449c80cd0a1224d4152803f138a109411f824d01820dec2ec8443128616d414a854680b3016416b407789aa24fc2788939019a142449a82a5007e2714212824d00ee04844a084ef09aa01841ae87e10fea1a2449f84f1127203342848935054a00fc4e28425048a10ac05880930cf624ec26f8633044a15dc0a38213020a00f448581db13c6251a082c775021e016418a822680ef1a044a34061927e13c426a8939019a142449a82a5007e2714212824d0abe17bc05880c102422504049867b066624ec27784df00c21c5422383970fde1bfc3a384f30bb21a7c1bd886f128d018649f84f109aa24e40668509126a0a9401f89c5084a093421580b1018204844a080930cf60ccc49d84ef09be154c2ac8943096e01240828633044a15dc0a3821312c605d4245810f00ee0182082c9430bde02c44a0837b099e17641cb86ff08860d6c16d815f0492251a07bc93b128603c4024808100f903a6088810b01721a74215409389aa0334278811b0a1224d40e2893f12720a9401f893b0242250406084ef09be154c2ac89c5016217ac049893f0162135406684f10236142449a81c512720a9401f893b024225042a98559138a03a4082805501ee05b42128313047e037401785b4820b033428489350242250449d80e909aa13c408d896d038a24fc49c82a5007e13bc2ac89c502d6040408280cf064e091411381fb0ba6086a0b5c121128224fc26a8939019a142449a85ef09de0d7403b893b01d200ac060816b0c661a7c26780ef0bb20c320b5c93b127e17ac0588121128213c426a8939019a142449a82a509de0d7403b88350d0615dc10982f900861804000837b10de251a049c93d033a079c0c68093084a174c1d5816d064d035e2128427063a12540b583ab12a5024e49e81e31276082c0ec8245047e13e41f480d7007a250c0498715062d063623b81f7139d05b624a80e281ef242c213842b048a11dc237822702160b8202ac16d02020414485805481df0934095824a80ef030403b40e9927e17ac05884f109aa030427780ff0aa2155c1ae883500ef0e5c38a83cf128500fe0908941127224ec2848935018213bc26a893f01ee18cc01f80ff09d2026c03b835d066602c42f781cf106900fe49f893b019a030426a84df09e207cc49f893901ee18cc090894111320304074803f11d20dec378880310b2217c4a340e9927e17bc26a80cd09e2046c015893f127203dc31986370a8a04844a088991276142449a80c109de137c2a985590d3e133c00086f1100612ec15a80e90bd624fa074c1e1061a03bc074838b072e0a7c116832101ba2154110816d029600d401789530b86089c254818d05c1078618b81e083e7070447481f3104e251a199c5eb127d0c3615a84df127e0c343408946861b110c4a184b7057616e41868800862f24ec1c5839706ba21540b6814b12a612a420080b50fa6089a0f0c001097624ec18b802303c2251a18bc2f9020224ec2ea81fb09521eca15ac0010092010c1c0894281ef04844a08939113224ec2848935018213bc26a84df09e224fc4e285bf0b36))))) (q (q (q (ReplayFast.packedGroup 6 0xc5e4c887b2862b152c35841b5905a06d2189c8130f0625f2107c3fb041d0c363db88ee836b23a40da42fd807a039217cc93d0c4221bc34785e885df128c24d80d685c3013c49c42db906e229443c42d792b6074a162c837114a1c62161c49106de337215ec2ef0ec50ab62af829105590ad60a38621127a24bc49d42b192721a7c2df42ad85f61022152c5250e210a7e21f8226853726244a4428d83a207240838605126d09be0f48737127909b612585e312690956003851684a307b45a58270849324d401a83288483193c4a441a983520ea211dc807129108b630f8948842f1e2c4d2402b8d1600aa0fbc319126d0156414805483e7229415e41f193a2250a0f5c9c9127d079e439893a83c7178c49f41e18bc624fa0ecc2fd1285073e3c2886a8383130c45641b5929216bc4fc83428367235c4a440c1860203020cec213066106361e887588303270449f416d8f3e190a0b5c01d003205ba0a8c023003e05ba0a7c933126d053610587ca8283126c137410382062512095c65d079504861ef811b92860b0c4b782c4822735446c3878c820b251412386a2820708ec18e40f7844e062c13640f1847e109a077c5db127d03b641b809281d322943d3898681af14e443e40cd86da0c82065c04f07e6250a060c06f033902fe4a0849b11c1029649e86a90ce2122204bc6390e69024e45287290f2101de10b81bd021602e43ba40558de20452015c6330675001e49f80070bd624da003c93b018224e427784d509be13c449f855f0ab227140038945009e250c2f189350056250403b881b0b6202c41e884f3128e1a0c1e885ef016217c44a0804f1286269c4d883fb138e23ac1bd869f10de04c413580550c4225044e3869f0122023c04b4055812620d40818054812f1a0c4a087f513620fec4f189090752183c21b88dd11c6179c13586d709c61af444a83f881270f44409835e807f022431380378ee205ba015c93f138a24e42f1893509de135426f84f10ab200ac0008285007e024c0038945127200ac49f84df09e200da049c061093608f4097842d046a04dc14680b10bd617bc34f809300020dec2f785f102620ea44a34093927a07641058227007a039201fc68b06f500de000837b0966051c08989468057001c4a2803f127e24e402789430bc624d449480370d4e088401580ff00e618042e480a8807f24fc2f18935125213540498947007e093449f8007128a24e402789430bc624d449484ef00d608bc340409383d604b43538220807f00ac49f85e3126a24a43538220806f24fc2f18935125200fc04b802b014a08f44e284ef050a08d401f80970abe24fc00389451272178c49a80c109aa137c27885530ab225c406583ad019202fc2f5803700c2220c24d81b5085a057c049858702ae259c4918952819700fc49f8007128a27142f1893512e213bc1428235024a025c06084d509be13c42ac80b1006e220c146853f044d02960368220812701dc1e88414806f0a14473803680d304c4030c23d03d500fe49f85e3126a24a427784df09e217c405884bf007e1a0c22481d90002168201fc4f109de001c4a289c5127224fc05884bf0bc624d449484d509be156401f88c111ce23ac03080b10bde24d40008285047a1a7c1bd823503d60494098828d044a0d3c0a381b303b621bc4a34061844200ac0968550807f13c427780c1138a24fc05884bf0bc624d449484df007e24fc2f785f10136020440689b1128d00fe015822107d600de2f785eb016217c411e8235065e0ce44a389b109e5001e27784d5127e271401b8941000e17c42f185ef126a1a641d780790386202420184d2806f00dc278893f0bc6168c49a4037927e00dc015806901fe17c42f180b10bd617bc030812d127e19ec0158161018213c44e2812707c624f44a38147014a0fec4d8803f01a21a3c2f485e704260244410883512860f4418a4061845e133c49f802b00c2030427784d509e204b42ab8551106a0d741cb4069882624fa030c075082500de49f85f10bde018401b83fb128d018649f85e3126a17bc2f880690d320182034c0c1127224fc2af83d100d201dc4a28093108a01a2049c03f0c2a00da03bc04f112e250a034c93f06f601a441f894680d324fc06085ef053e251403483cf128501a626a803f00ee24e401b8615000e250406084ef127e157c38a806907a20e2c44b85ef063a17c4126867f128d01a601b893f0bc624d4030c03f127218540038941127e0dec378830d100500de03b8007128200fc09880c109de135426f84f1127e154c2ac89c5031a01a44e284d5007e04c40c68077018224e427784df09e224fc2af85530ab217ac2f18935054a00dc34586330c2602c42bb826b0236084c0748093138a135401f8131031a13c449f85e3126a24e401b861300ee0a9434586330aee084c4b680b10bd6010c367814101960182049c221047e109406b847504a101a64a185b9009201a4049867b0d1a1a2c34181c10236133c49e81d904160c5c03e4093928624e449f804f00ee00fc09884ef09aa13c44e280cd12720ccc49f807709de13543658093042610f2049c943127e013c049824501de250c25b8049016a0214113807d01da00e2077c3cf01e103360e0896d01d2250c05884730072011c49a80d30d99024e4a1831f079e03da034c2f11285018623a84d0806f) (ReplayFast.packedGroup 6 0x125405d826b037a139c10282010aee084c00480e3050a1bcc19040cf86d20dca066c5eb01621ce401e88350e7e039205dc1f9022217a42f380f107aa067203ec2f3029e037201cc18b016201a44a2805706f61884117830f00f21a9c28a85ef0be20fec2f5810312821a0c0b389430b7224ec21f82e9009212dc09182590442273c01c8939044e278c09a8273040a1afc0de81f90bd1015e1878069128a02c403c86a70a2a17bc2f883fb0bc6040c4a082f303161a0c0b380010f3e1c6c18b8057016201a40818941128a17ac2f785f107f60c3c18b89430e361e7c00086a70a2a0bcc34483a507561fbc49d843f139e012425b807d0162059c0c580690206250400389450bd617bc2f8830f062e250c49d84b70092000435389cf087e0ecc1d5879f00f21454179868309c2139c292852d11ea068c05d8739019e0c3430c85d30db216e409483650fed02ee4a184b700920ba43e4856701220d44109858b06b6051c0ac817a80fb095427a895d0da201f401c8123031a082410882270d6e176412680ba80af137417a80cd06d21764221893b1286273c02484b706b60aec2dc86d10252089c1f4805701b10c364a2830d0f6e0d9218bc8cf12710c3e081894112720f3c4678942826b010c0b1800f001a0f3c2dc843f119e18e409a821901ce22ba170c2090422174a162c9410b76169c12687e2820701a449d8929128a0ebc17986a700f2040c4ae89cf044220241eb8129080501a62f1893512760b140c586a70f1624a44d385ef0be226c4295852105c2126c49c8943061e08bc310802b00d20882187c37b0d020bae000824d0fee0882004c4b500110b1649c82c51282233c49c42c59286013c49d411f8bde17c408f418b92760b1449e808f02ce02c42f585ef0bc617c41fd893505d60d1c187818b058a0bac49e853505e609520c5c9450f161a9c11085b3078e062a187c93d0a6a17c400380150002004418584050892141429088d90f1603744a242eb832624f2162c93b05d6250c4528837127a14d40b385ef0e520b1438181930da50bae2f580b1127a0ba449d416782ce178c49a42e9926e01241874167927224ec2f589370d4e242449e819305d2150c455895912860dec000822102ce03b4494894082cf242449e88c714061a842b2816712890ba62f58909127a18fc17580b1121224f42f588c7045e001c1f7831705d20c141f3818b12750ba6484893d0a860ba218bc3ef000e242449e897b12890bae0748943115624ea0c5c9371156053c494818b12850ba60c9873a83170f4448641339276062c09941eb8c7207aa099c93b04161c3a094c1290266101c1f14155928a0bcc0aa424f806a16fa0d4c24f0ad905ce1a582eb12c9059e003858481bb001c29585150899030e3e38189129102b63c183b6807f259440886b30c5100b649f85ef0fda1c7c3988729127e2f3c2058ce9032a1ccc43182750f8a249c0b38939005a18540d4402d926a24dc4a0893b125235745a58939005a02b40188011001a2b141c4810715b605fc5ae8395080208bc27b84f509b20654695894710de06bc0988193020a2e8c01f8ca900f20ebc12380dd0afe2134213801f093e1284061831682cf218c38f8733128208bc0cc8332807f24d449b8107158a2b6c1ca8b8f0c4634ec3a483890c7607b40bf8b9d1732163c4b48447124231bc4a082d118b2002c1dd844b0c9619340248cb3199a195c1d883cf08d210fc01f816f0b22059c333865d0036196c671849112ae05cc42883da82cf24dc1f483df044e059c17443db873a0f6a21bc627000b05ac334800481bb24d44a0803100f20ebc26980dd120a1dca082c945075e041221ac945086a2572205c5e3127d0e16027893a8563148428781b28437178c49f411f8f16047a0d5c9490816280c1c241a7927206ac0d388990b360ac20f8c5eb126e178c49a87ed0fd617bc2f8839f04fa0f0c341846f128e2424206811f134e131427584f110f221ec16d84c3056e128c49d81f10bda086c21b446f8a421354233444798de196463d8768886b0ebc08141a990c606a44a3428f886a103212cc94304b20a3c15d44398a5e25a2218c4ff138a10c20bbc9090cea20dc0d78176844b0894098844108d612e221bc1d9044d106e12f887888331c1c46844178c8e19243598c7a882b012425b82ba88270e2430640fd81fe021407e435d86ba164a204cb650f6910060c98bcf12990a164a280e3049508d6142823487f3250414585f2827724141f4813b063504864a18021004604820a0c14112810fce5d88bc687bb250c636858d12e5043e334810e87af25141798515082d04861e1812082a722940a981f2879724542b4886284f3158c13c43ad91121582127c1ef0b9508de11b824e8207251403c851502050ea64a18c6f017a192a1cbc87909860ae21c0c63f0ce506d60da89488243250c13e812085b71ca416d436d93022522198c88f06610d8e24d84b709250b8e3bb82e312810d7e26188a50a3d03364a2807501990d764f685a6868f24f409f88ba868717ac49f433b91a62512199c3f504420f9c11e8930826b04d44a141cf9072073a198c71f06310cbe2e687d50f99030e4a1893b0422030a194c5eb127d0c6631c80d6853b0b04264888082eb19c414e410f80ca17d40b740c39276130402483d7098e0f7c08780c302e9)) (q (ReplayFast.packedGroup 6 0x223406b42c78c7203a212fc261135216020f0cc6d128617f41fd40ed84be03b449c82c703c224d2163c67b0c721b2c0c088aa8243094c09040ed9286251c076893885431ca43f8425f927a0b1c49c894705b620dc2f589370092097c00382a085b7086c49a42c79286251c41b88a512721ca43c8417398c631dc0b9425f8c7220dc0c489370cf61e2c3d082db066225144a18941079e22ac49e825f121206bc42b88630f2221b412381f3066e092a12fc93d12121e7c3d0825f106e19ec10982c70f820be41fe434f8046008405e41df837206ec1a741d183a2077c1a744018032006c05e43fb933626f40a041b5929219ec0da43e7912205ba15fc945032e0f8421a42b9928a32ac1b788da814724dc1e784b704b2065421f8219115e017c07389cf0572028c15f43e3930a250a1c1c1bb03be0e0a079c0f3126d0f6e01f8cb2862324dc1058740841b251c38588a50bae08341884333969607aa119c94104fa0b3c19941838466060c33643d792ca0a121eac8a50992221210ec8890a9621ea0b4c63902d1070610e81c08787091c28788b080df25141d7806f07290d062fe8378828331841a040cf8f0a033a05fc9451282091c19280bf028222c43ad43b592a225fa1a0c25106810e961fd85b6864b2514123850f06490e864158616873f064c2294395928a091c287831c865b1b6c36b832c810724dc04180ff01e90e4634483a50fdd0e2649e80190f010ade15b894886f3266c3b382b086d707a424e436983d222d21b3c81307690d962ca8cbf198d0d8e03c879c86c32294281421798c2085a1aec22304be21ba12ac2f307de095422b4127801e066c093435b98c615ea1acc1910bf5044608889da82cb059449d434f8a5214344a082d1128502f605e88b70ff50d2e4a0822707be0cce1d38332868f043c489434193360ac4164c6b318ed053e4a082c9029d0bf649b810105f90afe26180b5057d07660ec891116ba104a199c0330d890c5e4bf88b5041e0c3e0f482d4861b2d2c0f84309898612dc44042f593d224e2174c04906110b565d18912859b10ac4d08426858f001c49f42bb91ca0b1c3d842b792ba068a075c0eb12222d744cf40ef82da075c56d80ef158905ee1c8817a8563324c48f428599262482140cc930c9909b6648892084d7196420b42518cb231f2112c4d7082d085e26b8c7c84232f141a0420f978a171a104c251173507b60f68b9a83fb07b45ce400b83da002a0fcc76b0c3907c63b5862283d71dac5cc41d9871218420ebc3890c7503ae0758610839f083c4a4417582ea24fa067c839019d06ce1ae894083630d644a041a38c062522094c129129106760f5893e831b10c44a4418b8e3a073a02ac71b0f2a01520bfc55f0d8d048e4f28ada82332f3c128893d174604643df82d502fe048a079c3c701e505ee1dd843905a9048e091896882db03ac31d4135979e112c1288135124e2b6c075817e82cf2b6c075817e82b324f45d1859707e5053e1218586826b002c5ce83ba825320dc1504123973a2ec42cf40e187d2038208fc251171e002c5cd83ba82332e8c49e800b0c7a0eec2cb8b8f1735040e29085110365018e2b8806281c70d844a040dd8bba24e206cc935069e1a6c06d40d187a220d2067c727022903362f7837b10c60452064c19313a902ee20a8942814b09fc4e78362812f0fdc3fb407d8e6609ec04b894080c726ec20f405387d20324222402d9282091c2f9402b910e16aa004c6d70149001e00385eb126d001e2f180530056250c1e78c6f001220dc6ae818b0d06059c0588935158a041c49d8389009218ec0f6800b005a251465485eb0bde0dec10b80d115b60ba421f825f045e18846958b8f174603343538b9b02fe255c1dd852f172e2eb403189430fda01f42f1893501620c1413e83a70742251c0f889450bd624dc2f189350fda1fac2f785f1073e09f41e18683081a26c4003855b0aaa075c43c82db06d60d9c26182b7127623d416684c680fb21ec4a0888f1271018e6748063066224e2031c94118b20b4413d84690c8a192c35684a51a762f0c5e78b4b0682171c3b584470e92188c48f8cb30c4e33342c886570cce19741d88ce30922197c4288608805b00ac4a180091276014c1e7883703161a0c0b380b10bd617bc1bd82e904be08bc31087db019a01f40988943009220dc10b80d10f160ac435380bb09ea00b4031887a817701e40988943079e1a0c135811912720de4198819d1282179c13d846903f901f619d89410e3e1bac49c406389460d244a0888f1271014e02986391271015e031822680a7002441b8053036206dc39180971271014e49d8057098600ac4a18049036206dc1e78009106e062c34180b11282054c22182530bd6178c3e0886300a605b449a887b0a420934427843f094601f408f894505e60ebc13687a3066e22bc384893880fb250c353807d058e04bc27a8069084501f611381d9050209ec1fa87f680d304440e24057836206dc4318009106e1e4449c4039819e2512015c009106e229401c8727005500e60048837114a17bc394841a80571e4449c40098012178c49a4009927600e40c580b100d2251402b837b0c420c3c35385150bde17c41fd85eb05e61a0c0b3807d1272278c2b483ef0d3e00ac06680cf02622514353807d087e08bc03c851505e6001c11282270932) (q (ReplayFast.packedGroup 6 0x2514287804d007a250c0b38946807b25041d7849b048e23b4192806f03d614f415d847f07d6122c01e8033013a0a9c02e8178809b01fc4a18813128e2524063802b128a143c026872900fa25041d782471162015a03ec94702ce250a02bc9450a1e23b405083ef128a143c1d7849b048e0c9403783eb05761b7c17688de805717ac31c89451292143c3658937128e0cc44a083af048e00ac03a80ff063603a404089430092035c338893d016212aa015c945128e0cc44a083af126e18e44a480c7060e24f406080e91286027c399805707ea01f43b9802b07bd035e31c80b1062a03d202bc7330662031c4a08247075e18e428786cb02fa128c01583df055e093c309845c8057128c36587310e5e19e40588331126e18e401185770bde1e9c22e829d0ebe00ac30988a30b7e015c2e0409f926e0124105894501820cc44a083af0c72143c06b84a300fa05f41a4827b027e027c3d38396860f25144a383310c7225240d78307060203a44a183330946117406b4333928a031c4a083af0a1e01f40be8349025a09ea183c331020a250203ec941048e0c1c1fb83f500fa17ca0efccc703be253a194cb4b01d50c56109857685f3199469d426d9a5e09b217acc6d1286192c4de822485d72d9448842d78cde354a15bc39d0cc10ad61ce8d468527117c330426d88be351a12fcccd19c509266658654846f332c671400b80160eea111cd870c69087e6c38506843b362431742159b1218d2041cd890a0d019e03380828307060c4a04009843e0022103c419044507fe264835c83f300344d641f7874a252203ec5b900f907d600882f883d70f0c4a241e78d960e0a0e0c363128904860908942836b0e7c4a441ad85ae24f20d3c1a703f106ae1a081e0834f07640f5408390ca020c1e886848307223c0ff4181926e040401e80e482ef01b429b41758bde218a0a6c4a50ca504ce4a08c5702e903de1b0894281bb113c48940c792721b2c30d80c70c721c7c0d38183035624e43658181018e186c0d3807f128e015433c814d0c7203740bb804f128a121401a81b50182152407b852b0b7208841f0823702660dea0d5c5eb126d060e2f7821c82ef18e403f871f0d96250c2f78177062a19dc44f88a90aee081c4a187450d2e08542e285eb0a2615d20c0c0c700fe24f44a3838100aa0dea0bbc6a50a66088a099c04903ce02c425b83a1028e04cc0c081f7044d03de0248163052a279a063c0c70e52250c0bb893d0bd622aa02bc215006a012449e820b1282019c2fc86e105260e1c124818301ee0fa41ef8056818f031c49c8915105e20c41bd4177818e24e431c888b02ee0e0422e80d682ef031c10d89390d96222c30d863903ea0bd4242867104be09842bb82490bde1b6c2d6854b095e070444040c7818e251a066c5f10d4a0332063c94102ee24e402789450c361b2c13f888b0c72093c063417782ee24e20cec2b5126d05de3a289428013002449e41599282091c1fc41278bc624d207ec3cf009203f207dcadb16ba267a051cac503b101fe03f80a3033a24e2076c407024d028e051815900fe19ec4a380ed03560cea076c00700fd028e03f8939014605644558943128e233c4a040cb98ae25044a18c6d0b1a2672051c93d00fe251c49c826102ee01fc003894680ff17ac4a480ed07de01fc05185350875028e03f80ed04da25240ac8937128e24e405180fb1272251c49e80a3019603b207dc94505e60ebc1348325066a1d1446240a381da09b40ac8937125201fc4a481a30a220adc0d6806080ff03b4136894902b224dc49483ef04822524076826d02b2028c4a38939127a01fc19980ed1272251c136894902b224dc49e80cb00fe0984494849b07de1a9c0d780fb06f60bac1944333928a0bcc3a28949128a0ebc287824709360fbc246853c86531e9c2ff837a8197032c2b4837a82cf09840b342c7926e041c56d830c8147028c49c894704c2059a051c2c7129203b41f7894712721b2c0ac8943009e25142f580a306d90b1e2f582c701da25241f7815904da24dc4948240858f251c49c893d04c2059c03fc0ed12720d0c49b815912860f3c03f426d8bd624e44a3894104da0564455894304c2059a136c5eb128e0b1c13689391282251c1308166858f250c4a0893904c2059a136c159129224e413682c7128a03b41f7836d1282251c36580a285d30d1c31340a3926e012431c888f0e3e028a164c7a711090b1e49c8941128e03b4027894304c2059a136c26d128e24e41308167128109b64a18937079e03b449e893902b201fe247807e82eb31841ee40a381621e9c051888482cf1c540b3407f926e250c02484b70c721234058807f02e9059e2f7816684730efc11c426992920bcc25641678c72223c1ea41598bc624d2077c2e9126d03b64a383fb01da03bc19488aa8233019433483e681df178c49a40ed927224f40d780ef0ce22e8c5e78b5d0c721b2c1fd80ed1b12357465f8331058e086c2f585770232250462c8c6f126a2b1449b8adb01621e9c2f7845d04260b440b382fd00920f3c08380fd07961e44174864b03fa0ccc69d8d2b02a60564396895704a60cdc4b487490bfa31840b78cd304da26fc3288b4b071a15bc32f8591099a09a44ba426d997e1a1c665826d05920a121fec8250b010fee4a38943058e24e217cc937011e0f1c3ab42db8c72) (ReplayFast.packedGroup 6 0x1b9444d838f06de32ac65f8151003e006c49c8b4b0ad207c4695895f12ae04141358c57059605041d8813f10a223ec03f8743049206745ae860a818f1fac2068946818b031406341099212251a01bc1ed0a5e0fcc01b8408818f042c0de409d971e226c063809c81ff01cc07f80da80d3042403440758f4e01d20a5c15b02e2052a128c3ef053506ee47d81ba846f1f7c11b424f83561acc4cd423787ae23e401f41e78bde17c41bd854b0de21f5a0ddc1e70e8606ea0ffc1e7037707fc0dd400398da250c6a68d4f10e211b4001856b117e07220efc13f017d074e0a6891d0762214432f88fb035e07740dd41c9998e1e4c13682f90c5a19ac0e981ef03920a220ddc083051102fe3318cbf017d00b64a083af093600b2004c009127505f63ef819d11f2253a0a5c14b12a502fe0ef81bb017d00b6287817d005a0fd205fccbf1952251437b8237017e1c320efcca90282198c65489450dee08dc0ef84e481bb03743134249997e0dbc4a54231923a0d9412f41c9810607240f5418398da17f40c141d1869e074410e82e88453253c10e862680b332a402e8cc700b1001645a8005041d088e3fe8d2a841f0ed41b482d5041d08761a784010d5900ae428802a80b332a402c420d841a08a2015c3d90055060e63689430306062c108c9bd0cc507e663689430fbe0842015c1f9005506761ad83da805734ac015418183021cf40ce41c99a760b5a02cc21d03920162015c26d05f206bc015828880bb31b402e421d995225143c989b500b331b402c8942842b220443e8731099100ae041802b1a761d0a108c3d7137a00fa103c173137a05d20ffcd5103d507e64968665035e0a2404187fd03b907d66ab822283df355c10a402b9aae00aa0f5cd570af9079e6aa821483bb355401541db9a6235020e9cd2f0cf906c66318250835f357410e41a7937e09220cec2810491066e2528248831726fc3284183850219420c0c2810ca500fe01f828482eb00fc65a417392ca32d2066c7a7019905a60c1893882cf20140ff40a1814225220b2c5eb127d004e00981f881db003c0fa4017802e03b20b0c96902f60bd20a9c5e3126904fe65f836f0ded04ce65f82b8824f049c49f40f3869e03ca031cadb126e05ac0314113851e2522086ccbf06de099a07ec667058503de1b7891c818f1dc40634087870a250a032cb4b1272315c4a082d9117e054403282308033006404340f5971e2d2c5d181f1127a24e421b82e4810f24f40108087131a0772079c40103f60b9a077c7530b4d035e44e8168819f2e3c5a581d9172e24e40d38283116a1dc45c78317116a031e1378118817f331c200894e814b086c49a40a191ba1e6a04fc99b06f20d3c20086ad1169027644d830f0421017602e8cb280c70434031407f9aaa01fa048cd310569022e425884880b31e4c02c837d0c5618b2040c85112ca23ec6598d55198e22cc03fc29302250026004893e80fb32a40654075914a159416082aa80df0b3c46f4067926e2b6c08381a680bb05cc099401d8f06007202bc83b0c610076487801c805735742b9401d8e16204c19740098bd6002400e80751272002449b801d00de01fc18989411252251c3d3872901620174105870b114a019c063802b07de013c02b80f7009601f40ce886680fb01fc18989410f4e132c452870b126e082c015837b019a0004126819b0a6a023c0e984ab028e1ce422c846b085101d64a1804f127101be004805d00fe00744a38939009e03dc02580f280bb00244a3801d127a017449c805780fe243c3c1804f00ae06bc4a183e301ee0dec409870b076e07bc06788390dda0cbc3d587ad03ce08a202ec939126e251c03f893d001200ac00e81af00ba05fc4a040098bd6002202fc50f09a501760c5837a807b084c2bb4009807a22ac00440578e621cbc2f7883c8013251c49b803d009224e431c86cb003a01fc49e86710bde243c0d780b102ea0b6c18c888700ae01741e8880f102a22bc35480910bc21794004832d07da116c12b885d10b61e4202ec0b1121e24dc02487830fde17c43d3837b040e1c1c3d287cd079e024445740579272251c03f81af02ea18e43658671016224dc01e8049079222bc198894106aa054c3d38790807b24e431c894301d2251a015c9490cf6096a00ec939003a19ec03f8947000e096a00ec5eb1292031c01583ef128a143c3658937007a012400e8941075e126c12388ed038624a413f81b1017e05f41f4830105fe0f8403a80a5013a028418d84db0136020406b867103b5007601e88ab00ba0f4400e80b1087d00764a4894505e624f433886cb003a084c31c8576803b031c03f8937007a012401584b700ba017c40983d112920fbc4a2850f126e02c402b801d0ba9017e1e8893d0ce224dc01e804900562514365816302c2059405888af01160bc202ec93d00fe19c44a489450d96017402f82130aee098431985ef099e1a941c882f30645017e02e803d126e02c407e405d92922514179893d0ce21b2c02e82130c7215da02ec05d0162060202ec02b129224dc01e8049096e2514287805d128a2524287802b007a24dc024807f00de00ac058816102c600f44a282f100be03ba037c04d0319017605a8039044d015e4a280b5044e09141b986bb029211ec216404d926e0f3c1ab8856807b25244a282f3126e2524063802b07de)))) (q (q (ReplayFast.packedGroup 6 0x66c4a1894707fa24e20cdc93b127a02942f588aa832324e431c894701d217ac052893b128624dc02483cf016217b20c6c0f503c62b120c1c1bd132e071a00cc0a3003224e20b0c331127105661eb818082ab198c4a781ab032105360cd873d0299034628087ef01620342076c5eb126d001e31c800681c317ac49f4059927e250c2f58937128e229405287a701c224e2028c8510005001e02880ec800734ec47d8665195201744a38ce91282316402c81a3000e000a091ccab128a0dbc0a6411b927a2e941b540c78826048c4cf40a3814a028c19d894081471c7c49c888f127e0c644a3406b818e2e3c0d38b4b0a5e086c0514045926e251428a83cf00720554113823f0bda011403540e18bd618e449d88ab1286261c4928941125206d205bc27108122f3c107899f124e2b6a059cbcf1169026e18c84a31116090c04b407b926e2b6c083807a8133038449b408d8c7224e2016c0a51272229439485eb01d21e9c49b83ef110a0aac06084a3128200b41a4812d07d501ce0ac83e080a3250c40980f903261e0c2f180a5015a073c0588689128214d402880730132026c426894701d214441f780b7016501464a180b10bc602b434485eb126e204c3c181cf12820144052808d128d03b64a185eb126e204c39487ef0d1202c435c89350d5e03b429a85150326250c179810301d2251a076c945039e250402889470a6a02364a08943102603e40c9872901d21b7c1778511011a275424680ed044d020e0ed818d0106088c16b81ea80470f5c0b086631956013c63640218046008408d410982120c72041c083030607d20bbc4bb02ed019603280e2805b00b405241b587de001c120406980d20292028c051126903fe07f8934835f20ac25841ad846e07e20bec17d00b903be3aa80ee82e3197c0b881dd0107020c144411f818e047a0d3c0c7171e0822004c0090149020e10f80070105012e003804a803300644a440018002252200fc01f1291068e00381ba8343001c0e44191800e074a0c6c00703fd00ae003802a8307001c0f74171800e06ba0a3c00704d104e600381b48207001c0c640d7800e068a05fc6e7129102ce003822c8143233c4a44093800e23ca047c0070d55023600384bc810f001c3204081800e09da03fc007095901c63c58948809709444a440198f1600060498001119e021a000c941000e21a449e88370af207a45c780a10342024c5d28bcf014a31640258543120e32fc05885eb016617c456d8ce902da0ca40f6852f0dca25a445a80010126013c49d400192861ca43a282a101ae34ac4498019127a07a45c78ba50bd624dc56d85e3158a0ca437288b518da198c4a1816d03da14bc4b48217026a089404780b319d202c400382130d8206b449d8147027224a417e82c70ef234ec313818303f20ec437b885111f601c40038467093606442a083f1000208f41bd89a3077101c62858389069e255c45f807f040e23f200cc43d0892000449d819518da198c10b8135044a24dc65f893d000e24a410582dd05fa00641d18d3b0ef202f44ab807103060f5c65480bf07620202025c0930096013c49d404b800e029441b85790bd624dc434893d012602cc2ae868b06f60004058817110c6065408189d509f6250c45287030bfe14c43d5808d07a224ec494820b05fa10fc1d186d30622175c113806d06b20d14195804b08d609e41f241a1800e20dc480855d0342024c027893a8343250c36083fe812717ac0038869127a029441b8093128622ac49d41219282250c090834a82ef0884035817681c312ec070413d827a0c820c7c3af12821f741c841098f6e0682003c947000e24fa07cc009014901d603a8195016624f449f86831292157c0d140b3816617ac49f40ed9282090c1718586816724fc2f88075127603b40598817000211244a4407580ea24f407c407580ea150c08489490abe0c141f7827681f302c40c78393060624fc2f580f91275063e03a8543102e25240848947120e24fc2f58937011e24ec10581d5138503e649b808f0b6602ca057c9370bda279c07c80af044d02de0c780b680a30404028412b8cce04aa0bfc663031101d63f580b1127224fc2f585ef0be224dc0d382110abe08e40bf83c7057a251c4a08075128908e649c8943127e17ac49b87eb0bde17c40d382ad128a013c49d4211927e17bc2f88939050e0a641cc829707360a4424389411286084449288a5128d084613a823a834f211c4a4418b95b60ca203ec941128616346368c57197e22f40c581a706de01f20fdc07903ef0ebc46a413d827a07020f8c3af10660e420aec95309020b7c11c411b8a22090c39987291286094c1ef811b079a0ef4152895308ca0dd429184328153128c447815d1281021649b8b6f16da061c40c815102d605bc1f4843f07a601cc49b843f06e202141df80a903f6254a0e7c7f50e2a1fba05dc943079e02ea0c4cb8f0311068619086e910161df20c4c94f03a205f20aec27d029d01a6034812f0599045e08b815d0342254a0b8c9490f421a342d2416193360ac43598210822714bc0b0401f803e24ea053c0b9014e06f200fc01f018f0024052401f818e007c0038946818f178c49a401f82ca24dc083804915b61a0c2f185ef0be22b140638ce9128e073c089840d03ee06241e78979174634ec5c7816d03da0ca4297800b0cb6) (q (ReplayFast.packedGroup 6 0x2d74046818d06b6004c004893b00ba015c428803d12821c7c0588d2b00160e3c11280410762013c3fa81691286038c0568cbf05fa1c340d0406b9272018449f800912762504655804f128601a64a380658f4e27aa02ecc5706b606740ba8cab009e038a02bc23101ee2512020cc57042e0104655824f024501064a08009009e250c2d8807c8033006c0208065014a24fc03089410b6232fc5e78205000603e449c8b5d032a064c49e8165126e041c56d8019158a03d449d8009009e038c6748b8f169609c40f6819f17722e8c1f9896901f603ac3728005036207e402b8ca900ba08c44288d2b00160e3c1358c6d0fbe06041d881a507de144404680b108f2123c241803d0856272c17e877903410186052800302ca24dc49d81a5127e002428880611252257202bc003127224fc0048041034a0fbc3d489410e2a015a032c041014a000c49c893f09da04144a0871500af251c046888f114a0b22020c0a5179e006c07c8b8f169609c40f68003033e2ee40c98ba307e625a449e8939032a24fc102816501f62b6c07586e5000a2d7449b810700322b1407a81b100160e3c135893b09da00242ac8201040614446958ce9128631bc36884b7009e01243ef81ad128a32ac08286bb0312048c03280f701fa0ec4428826d05f20234058848f007a17541e084631a76068a00cc5e3127d000e00c80031282250c38a893f1272251c046888f114a0b22015cba301ea00fa011cb8f0dca00140bf4019927e17ac0208945000625040118019127e002449b848d128e00ac49d825506a602ea020c93f001224e4027893a807f315c5c788bf043a019200cc03f014a24fc00480230ab2000c1f789390402080c0208255012614945d182e70032013c49d4019814a2f3c00d80f9169609c45c78c5706de0bcc65f851119d232ac01c893b16ba00dc4b488bd133604fc42880a5179e006c07c8b4b04e22e3c6958ce903da002c225864b05960ec449c893f0406086c05885eb018e02141758019011222fc0d04041927e002449c8945009e24ea01fcc6f000625044a3802b927e24e445287a71249008e49f800907de021a009cb8f07ae074401f40038162029449f800909360fbc07c8003047a10a42888013020608d409b806906a20d3407683e901c220d449d400780361e0c4a38943000e0dec02b893c80270c2c001c0f9014a24fc00483ef0a2201a424d8971008224fc2f5893f001224e4001804f1275000e49d801b01f22e3c56d80a51696018c5628937020e24fc004894700d60fbc288806907d2035c02c8ba3179e033c13881ed03b214bc4b48c6d0bfa250c2ac8971002605ec135849b127208041018d2b19d224a4110822f025a025c0e28349049a0a8c0798ca918b2008c015814d04620ec44288003014a041c5628bcf01f22d7407a40038006033465f4041928a04141d787a9048e0c04098812d063608841f5803105662414020406b926e029449f800909360fbc121842908c2052423282010406035c2ac815c80c7178c49f4041851600c44268411055100ae5c7830d019e198c114817c803724fc00d800880431994041401b80ea029200ccb8f041e05fa004c947001224e431c80e880132f3c0c880a502c2316409a801b075231bc4a1819b003234ec5ae80bd00122e3c5a58d2b014601ac4b488bd008200846378b5d02c231640048b8f169609c40c8895702d610240158663041e086c17b402b8bd6028c637816118b201ac4b488bd0322006c05e80a5026a0ea40ac83d71286255c1198ce91a9a353c43881850372139449d816b001209bc14680191a762d745a585e300550086010806316ba01ec2f18ac480c7198c0ac83d70bc62b14036823319d20ec40b888fb10a208c40b985eb00c61642036c93902c2316463784a3032202944a0813500360ea44a1819b003234ec28880bd1a56089c1bb814f048602a404d8ce904f6055403681f7195101ee49c8009171e2d2c05281d90826046c00285eb00cd00ae56d8c6f128631645c780a3014a2b14044859102e608c4015879311562e8c1e2404198de24e40b08c590c7201ac4b488bd1282064400d894307be029409a83a9003234ec5ae893b017a00245c78b4b01460c64399802112ae05ac0198041046602dc3628ce90cc60ebc0ac83d71952253c118802b0daa0d7c2f58591042a177c0444021814a250c49d80210e6631bc49c816118b201ac4b488bd0322029409a801b0752066c00c8d3b16ba24ec05e80091696028c137811904360594562808900f60d6c2c881ad02b202ca010c0211746059445540218e6605840c880a51282250c00c893b01922db45b7881902de061c0a784a1004103263998c6f02c231640358969117a064400d81350752066c00c8d3b16ba24ec05e8009171e2d2c05180b70cc605641eb80b30b22189c0638912816702f469580a3014a05cc118838d02e223ec428812119d1006e49c816118b202944a081350012196c5c78b4b04e207b40a8894716ba1024297819b003214440648ba30dca226c1128d3b0322006c4ab86391a56028c2f185eb0f4e03a4562893715b6250c63780b3020e0b4445e86630c1622fc0ac83d702e608c41c6817111f621440958ce919520e9c3f683c9048e01e417d810d064e1e4419c81f282c305844a3419b833624e44a385ef111615a443183188337) (ReplayFast.packedGroup 6 0x2c24d8247057e09fc1d7839500de00141f0400b8022006c49f85eb126e041c49c893b023e315c5e7844b16962d7406380f9171e069c13882eb0a5e178c5628067013a089456d80cf008232ac0a0800b0d4e001c008894505e2028a005c01b127e17ac56d8bcf01f2178c56280cf128224e400880a3128a000c3fe8b5d127633a4117812d002e0dec4a38d3b01ea015402e813f049221441ec800b056e24b46378083005604ca003c011014624ec006800f02c6001c00a85b90162011a00ac943000624fc49c8745128d001e00380310149001e012802f0052009c00880a31276058c0078939128a03e4288812700f200d449f8007002a250c49f893900061d144a3400785e600e43568007096e00840ca8165126e01141e78273016a0074057818301ce081431c8218800f00444a2836f195632fc08f8c5701462f3c2258b5d169609c400d80f9171e04e45d182f3024e144401c803712d2089416580791272000c4a0889919d2250c63680cb0b1a1c5409f82c510a20f643b7810f08121b9445a8663129e0924003813301c6059406e40158022028c49d8029004e03e44a28127127e12dc00c8015004625042f5893709da00d403c802f1272144400186390bc600b449c8003113208142df826506f61fa40f3402d837e1edc07f80db0842251c113813b06361d14131402389da030c49d8011014612dc0938035128a03e403c89410a22000c34480d30f6e1c7c0f881b30ffe0974169401592720044051893b02c600a40178025127e00844a086390029008649d8011014612dc4a280f9024e01e42888003004224ec00880a3024e00d44a280f900f224e400189411132144434480d3037e26643db8421012a092c38f8639044e022c0928143075a03bc22a4021863a0c8409e84210aa20714113801d821602e40bc40198022028c1f7893f045624e428880030032030c3ca87990d4a023c30a893d02ce251a00cc0031276004405184b707de058c0148493083a250438f8027128a049c49f8079004a14442f589370032004417989448033092c18e808102b60eac1b3838b05c21aec2ea4015832624f40ca89390006251c02a81af06f5004e19d80a4802324e449f80091276013c4a180030e8a251a005c0030e8a251a003c003012200843a28d3c800b0c6c09681c5121610ba001c9390006002449f4003927624fc0028003128a02940278943002224dc56d8107125206d449e8729000e32fc695801b19d2000c4a28bcf01f22e3c0b681ed169603ac0898ca90a5e25a44a38063158a033c0f0814d076231b44a1893f00ca31645ae81df01ea0142003c947128622943c1881300161c2c00e800703521e9c376820c802317ac49f400b921e016449e4005927e2504002894300ca251a002c00900062514027893a8007251c0028003127e250c0328940800b24fc0048005009e24ea001c93f00120fbc3d4812d048e126c2148511038602941d780790006002c008828b00620acc2f581450131002e49f800907de1ea40968247093610a428881c3014a0ebc03c800307c2017c0a4800b002a05dc076400b814a0ebc03c893f00120fbc3d4812d048e14440e1849b00060fac0fd803311be016c03180d4800b24fc4a38d2b003633a4002836f197e32ac07c8b8f0bc62b140eb80a50bd6062c0fe80a3179e05ec29789690676315c11282cb076204e45d186e5127a250449b810715b601945ae894318de0dfc45e8023013e015c0158851034100164a38013127a029400580f90a22000c05880790bc60bcc08483ab0146040c02585530ef600140df81310f6e16742f589370bde17c41f7871f08f2120c24680650f4e059c49d89430d7606dc3ca811500920fa4072818f049a045c3ff81570851004e2f185eb014a03e40058937000601e42ce80a30a220bcc08180b102120eac02585530ab21dec0f280c1039a072c43a894700b2208425385b900a61aec31c802c80170bcc2f185eb014a24dc0588197000a01e400185110026215406c800b07d1004e00d8197000a223c31c80a50bd624dc49d8193001600640e083ab076601e4288831f002624f42f785f10162028c1f7803f02920fa44a380650f4e250c184803d084a04c40b38795067e034201fc0a500f2144418f80a307de10b423c833d00fd00f649b893b0092057c0a480a501f201e40018511092a11e423e840f05c201fc2ea8451037a04740a5400b927603e40cc80a501460fbc03c80030a2204bc05380c50222002c078844112d6273c23881788033178c05285eb020a24dc0098197000a02c403c8003049a09141f480df006a223c2de4013832e1c7c002400b92760fbc05280f900f2000c288812f022201dc078804312b9001605180a51282126c039810480070064052801b01f22d2c1388b8f03da002c5e78003033e2ee40c98ba307e625a41c7893d032a24fc0048939040a34ac674816500c224ec5ae893715b603ec4a08c57020e03ac11286e5000a085c02083b1011a086c01e818d158a0d6c009805d00ae2144035806d128a01a4024894700ca31bc01f804d00da0dbc4a2404d834232fc026814680d324e4030893f1282250c034406d80d6006c67480f9014a2f3c49c806118ae2e3c5a5827103da000c0cf8bb903262e8c1f98969127a065449f820502ca03ec56d80eb0dca001410b8937020e))) (q (ReplayFast.packedGroup 2 0x2ac4e7800d016217c400382950075000e49c8001128200444a34001802600144a389390006000200ac153127d004600180a0801f000c00f400d800604a2005c003017d001e00188a7129100160388003927e000c2f18934800700144a18939000624fc3a28946800b00444a280f900f2001c05183ef0a22) (q (ReplayFast.packedGroup 1 0x251c0018943127200240278945001e14742f58937079e0034058800b053d001600a8947127200240018943009e25142f58937079e12dc02482590202) (ReplayFast.packedGroup 0 0x24fc49d89470002250449c8011002a000c49e89430bd622aa001c015000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008000000000040000800000000000060008000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008000000000040000800000000000060008000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008000000000040000800000000000060008000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 87, 101, 102, 155, 174, 219, 235, 250] 0x400080008000000000040000800000000000060008000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
