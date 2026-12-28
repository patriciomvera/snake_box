import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c23817) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1d439865) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d63346588b)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x10e1ed)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xe21b43282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa33462845)) (.fork (leaf 0xba16c2981b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c460881)) (.fork (leaf 0x1422744c821) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de33c6588f)) (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11218f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0xee1d439833) (leaf 0x131832))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2e45a835) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe17c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1181c7)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23646a859)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1a432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a899) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bd)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1d432855) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d636c6588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2b44682d) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf617c2d81b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b43582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0xd219431845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b21642b819) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc33857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de344678c7)) (.fork (leaf 0xce19431843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde19c17827)) (.fork (leaf 0x1762dc59833) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21b43584d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10d197) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc4c839) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b5)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b633c6588b)) (.fork (leaf 0xc217c2b81f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1151c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e42c839) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf61b43584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21642b849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd219c32829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842c851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda19416825)) (.fork (leaf 0x1e62d459893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a232462889)) (.fork (leaf 0xfa1742d855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1ca1a432825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da39471865)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b899) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3446684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1f61ec3985b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1b434865) (leaf 0x124818))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca31461845)) (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239464869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3446788f)) (.fork (leaf 0xd619431843) (leaf 0x122814))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1101df)) (.fork (leaf 0x1021c434851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220438841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b634c6589b)) (.fork (leaf 0xda1ac3282d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234466851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18ff1862e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee15c23817) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d439835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d633c658c3)) (.fork (leaf 0xc217c2d857) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1942682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b45588d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf61742d84b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021e434859) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d61bc3686b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e32c4784f)) (.fork (leaf 0xd619c31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11518f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429845) (leaf 0xba15426845)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a631461883)) (.fork (leaf 0xc21642b819) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc39867) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842e859) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2744680d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a232463889)) (.fork (leaf 0xc21742d81d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021f43a83d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646a859)) (.fork (leaf 0xf61ac2582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219422825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x133836))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da344668c5)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13623445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xb614c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61bc3584b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0xca18c22825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0xee1cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a31461845)) (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23a472869)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc78881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1c619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d633c668cb)) (.fork (leaf 0xc21742681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfa1b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12222408809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x114197) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d44c839) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b9)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762744d893) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d633c6584b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15226444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2b45288d) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf617c2d84b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xe61ac31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61dc39853) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xde19c27847)) (.fork (leaf 0x16e29c4b837) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a324628c3)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba35462895)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10614b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619c32863) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1941a825)) (.fork (leaf 0x1762dc59893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d234464889)) (.fork (leaf 0xba16c2681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432845) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc54839) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xf21642b855) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3346288d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778ed)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x73066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1a432825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2744a815) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d639c71863)) (.fork (leaf 0xf61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3b4758ab)) (.fork (leaf 0x106a0b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21e434865) (leaf 0x129822))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e478881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3446788f)) (.fork (leaf 0xe619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c428831) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5589b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18c7112ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d439855) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1101d1)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x112a23)) (.fork (leaf 0x1722844c889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b633c658c3)) (.fork (leaf 0x10815d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1161ed)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1b61742d853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021e43a839) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x20238460881)) (.fork (leaf 0x15629c51883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c6584f)) (.fork (leaf 0xd619c31843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11318f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61d439853) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xc21642b849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a433865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842f851) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459893) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19231c62889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021f43d83d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235464859)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc53827) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bf)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b635469853)) (.fork (leaf 0x1ce19c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762744d81b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xbe16c2781f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c6786f)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1541a815)) (.fork (leaf 0x1da2f45682d) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c61847)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6784f)) (.fork (leaf 0xda19431845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13625c49883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xc21642a849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d81f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6388f)) (.fork (leaf 0xce19431823) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c437869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21742a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b43582d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x111197) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d454839) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b7)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d633c6588b)) (.fork (leaf 0xc217c2781f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x420740c815)) (.fork (leaf 0x17a2c45688d) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b617c2d853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61b43582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x87)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1c61cc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc33857) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744681d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3d479873)) (.fork (leaf 0x10e18d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xb615429843) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a453889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d436865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xb215c2a849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da374668c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1161ef)) (.fork (leaf 0x19a2744688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b616c2981b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1a432845) (leaf 0x124898))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61cc31853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0xf617c2e85b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023f478881)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3446784f)) (.fork (leaf 0xd619431823) (leaf 0x122894))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x116a2b)) (.fork (leaf 0x1021c434831) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234466891)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12681c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3a473867)) (.fork (leaf 0xf21d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5989b) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b3)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ae15c23817) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d636c678cb)) (.fork (leaf 0xc217c2d81f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1da1b43284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10e1c5)) (.fork (leaf 0x1b61742d84b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1021e434839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de37c678c7)) (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x11718f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c631461883)) (.fork (leaf 0x1b21842c857) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd219c32849) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021842e851) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2744680d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xde19c2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232463889)) (.fork (leaf 0xba16c2a84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43685d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1111a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ca1a432845) (leaf 0x12581a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce31c53867)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1101ef)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ae31c61847)) (.fork (leaf 0x1b616c2984b) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca19431845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61dc39853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc70881)) (.fork (leaf 0x1be27c4d897) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0xe61ac32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e638c69873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021c436869) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19e3346588b)) (.fork (leaf 0xba1542681d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2022043c871) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bb)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c63867)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba1540e815)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61b43584b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c6384f)) (.fork (leaf 0xe61ac31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61dc39833) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239c72869)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be344678c7)) (.fork (leaf 0xe619c32863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742d81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3d83f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12620c09803)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1b432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b899) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x118a2f)) (.fork (leaf 0xb215c2a819) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3346284d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2744888d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x107151) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1111c7)) (.fork (leaf 0x1b616c2581b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021f43d86d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61ec35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x79072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1b434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xf61742d853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4e821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3446784f)) (.fork (leaf 0xe619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1742681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c63867)) (.fork (leaf 0xf21d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762cc5589b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0455d43bf96ae239c53b88a4877b2bd45b543b78f6a1ecc0d741eb83d62d421d9c8e511ce2daa126c24d16b90ec627d8bc909f90eb60bc859b03d90eae1ce8b5e874b2d5458c877910010e7e28d8bcf0a390e7648c89a713050e5e49081ae872721d452c436d86da2d62188c7af16bd0c2e188830b03550e3e27b84ff0172149c0d8438d96a205e42cd81e0870f2d4c57d87d086ff05e428a436b96be1e9c1b1cad915790d860dc874d0eea1d1a1aec41f083606c20f2c1e516a10d6e0048b1515222bc4599435996be2b34574835086ab236c60f88de86a32d7c5618c2f157d0d064ef89e1035d0cfe5ac888d1516235a19ec98b130a2daa19dc6df0db62d3407c8339824a049c0d8433791ba2d6219ac3af075606aa199cb4d08ee021c078432f86e60de40d84307a00a405211fc23f1cbd0c1611f8e5c860708fc72d4301847e396217fc23f1cad081e1038d7485fb081c6b942fb840e35c217cc2071add0bde1038d6c82fb05f46b342f582fa3592178c17d1ac50bb60be8d6085bb05f46af42138426352216cc2131a8d0b061098d44857f084c6a142bb8426350215cc00b1a710ade1188ce2856b08c467042b38462337a158c23119b90abe0c28cc08443088465842ad844232ba112c225194508de1128ca08423324c11b821119090aae11b8c8085532d2417842a7969e02ac14fc499022d0a5e1dc81aa850f2d642cc827d85d60d9204cc099035509de08d8b4e849f39c4739824d90b60bb45ac423f9ca6000472a41e183c22d4211ecb4f022e009408e423b95162d4402a8b58846b278c4f281ae845b2c5c52a421996ae0d1c02d834e842f32e465d80978dba025c5ad40af8dda02bc5a942139a7a06e469f417d9ab635740bdcb5102f605f45a9876316b908366a58bab1a99081e6b481bd1ad508163898b54821734a46938cfb174633f207fcd1101fe344a005c00b1a4634446898201001608541188d230216334c6718cf3001608c40c28d23021634946848d0b19f633f46778ce104763342100cba119cd042e6898d1119922e64665400b847a042c1188ce5042a335c1168cc7044232dc1038205041a084c10b82010016404c8088c468017002c62a42018402318a10bc21718d9084e1098c7a841b08346454205840a326a103c2191951042e1188215030a08841128cf719f2339c6718cd319aa33246658cc31962328c0858211040e320c6428c7f18e6061c638410b99263234647810b046908f61188215030a34346878cfb19fa08e46798ce319aa08ee6608cb9172232ea11cccfd19f62e7c6734237846e31bc0da8c70846f081c63942358e6a2d3a118ccd90376336a10ac185045a33120c2c231046a08541088207192a325c6478c83190a31fc639818518e108d61128ca484630884659422d845a089410c8ca6845b088465a4225993a000c64f4221995606dc6564219840a085464c4205841a0814644420d8426083463c4213842e084c6354217842e0864808900f188908660058c52842f08046304215840a08446434205841a081463b420d84260834634421384260854807900d188508560058c508427080462f4211840a081c63a4205841a0814633420d841a0844806900b188108460058c4e841b080462e4207840a3194103820d2012401c61e420d8016312a103c20118b1081610282072016402461f420780163132102cc5b04032d2462b400b968a3122004c00917e6002a0fdc00917e2002a0efc00917de002a0ecc00917da002a0e7c00917c6002a003c0091786002a002c00516f6001a0dec00516f2001a0ddc00516ee001a001c00516ea001a000c00116e6000a0dcc00116e2000a0dbc00116de000a0dac00116da000a0d9cb4b168e2d9a0d8cb49168a2d920d7cb4716962d8a0d5cb4516922d820d4c00b168600220d2c00b167e00220c8ca9d0015063e4de800a831b208c001418b8d32000a0c4c6970005061e34a8002830b1a4c0014183800e1a440024181800e1a3c002417f800e1a24002416b800e1a1c002416980061a14000416780061a0c000415380061a040004151800619fc000414d800619f4000414b800619ec00041498ce600220a3c671001105163378008828719b400441418cca002209fc65f001104ee32e80088273190c00441358b6a0022099c5b3001104c6253800882270c1c0024111860a0012084c3030009041e180800482070bfc002410185fa0012076c2fb000903a617c800481cb0bdc00240e385ea001206fc2bb0001037615c800081870acc00040c18556002205fc191000902f60c780048177063400240b98316001205bc187000902d60c280048167060c00240b18302001204dc17f000902660a68000812b052c000408382920002040c145000101f609f800080f7030c00240798182001203bc0bf000901d605e800480e702e40024071816e0012036c0b5000901ae059800480d302c4002406780fa0002032c0770001018e038800080c301b4002405f80d6001202ec0690009016e033800480870194002402b80c60012014c0610009009e02f8004804b0174002402380b60012010c02b0001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb20f3c1e716a10c261a28b56800b001418445cb8a2e2d7228fc51f16b9147628e8b5c8a37146c5ae45c9837a064a0f1c1e316a101be001806e8b8f06e43a3425b84b62d4a12ec25d16a5096612c8b5284bf097c5a9436786ce2d621a7c34f16ad0d361a68b5686930d245ab45c591422d5a2e1c8a316ad17060fd8b2c8b7f229c5ab436f86de2d621b2c36516b116f655f8b5e8b772b0c5af458995762d7a298c80116a914b65628b5e85832b045af42b3957a2d7a08cc119169d045e08b8b4e8013002433a42258a5a14c45b44201858208046988d331a52349c08582b3040234c40858d271a5234cc39f8d131a2e3404112820519cd0ace5a6812d169e344468b8d01044a1c7c67342018b120acc6898d1104020acc68885bd0b1216ec1128d0319d20ac42768217055a08dc29082ab18fa2e0463f45bd856634442c48b4d19fa34042dd8224840333ec6808201044916ee0668ce68b730c7c19281aa8b6f2d7c57c87af09ad16d606a80d3035516ce5a8816d03de07aa2d8cb4f053a013c08b45a987420d741ed45a3897606aa1d6c06100520eb208ec11d169d167602f81b08b2329746118a548a43148464842b38566346a1e3c3c71fb116361e38fd68b130acc68e4217842e32f2276c4ed1999161e5a980ab053a095a2c0c8a516ad15ee5338a71077915ce1238bad049515c67d98a8d1f6915960b080bf04910dee763837b1d91155e6fd87e51bf9155678b895b1e31152e11e81b08a932d5c1a381010691150e71c82131c6d14f67048e0b1bf637f46f78bc11bcd14ee76388eb1d9114e63e88b528a6f2d7c5218a4515790d2e1a58b5681df2d340788b9d01dd14d6175851e8a6705e428e452f96ae0d3c5bf834a8a570b445ad405780ae1acc5a7451994da13720f4c1e916a1133e109881916a22d3c2d3805503c10e1e0ba8b5085732b6456e8b5b05a213da15ac2d10c2e13da157cb4d01f22dfc07a42a58c6a095a11ccac112122d6a118cb530dd60e1a10ac7750efa06ba109cb5504260a945a84213903a2d3a106c77f0f0206ba103c51916b906162d384ce82fb14941d84121922224340d740ff969e09dc5cb812081fb107420c8b6881af3b1c1c58ec880170834295820702fa08846ac8213056a0abc0058185042a08c469c8d271a76339c11c80fd19ce34a46938cb91976035c3938b4c81fb330466a80ff19ce34a46938cc9199603f43988b4e81ff338c6688ce119ea342407f8d1e855f0abc67782b90216341215ac2b902160ad46848d21001634ea295c5011b0508366ca8d930a5608346c2452b8442355417a82fd05b314046c0422185b214ac1598d2104420ad4685452b9a6e0acc68d8d111a2634d46948ba51a4d0ace1108d071a0a08e4112c21119d5088610882af19e10846159852b0a5e08841128521042114be10b8cbe8a5713b466745218a5614845a78c8d0d66323a295cb5916a2323c02c8c8c8a43323402b8c8e800f39140038e468a2739fc0028e808a233a344498e8e8a1f143c5a78f49093e3d1a287cf4707ca3d22286cfa909023eaa1e3c3c716bd14167fa81fb1fed0ade7fe80091ffd0ad61578cf5056e13b410a8cd2855f0ad42828217055d14162768cd0842f32e410b8b4d012632ea280cd7716aa1e0c6bc424f9ce6093c5ae82ef1ce1095e12b8b5289e712b41c744f182de07bc0f444ef872e2aea276ccc9015a332a275cec11daa3b5c7638ec91d762f6c75843b796be2b0c5628921076d13a60d984e7837606c2271cb5f15ae1e7c56144e19332265c5b544df961629c452b44dd94ba309452b4399873223ac5ab427387360e440d8426f84e609bc5b444d996a6125c05181b089af2d7c55d8c2b15850a5e1da829684c309845a944d596be2bdc4eb8aba89a7102c074841089a32d3c545823b053e2d62267c2eb0a2913364e789d1035d132e104820b0355131e5ab834f043213fc27b8111098d132656a89c71589131e05c81b0898320244068b4d007a03ca25fcb93049112f60ae81ef038d12de133815d049512d6105807e895f221444581ae80af015c5a844a98af212e427b44a78a4e14a40d844a591ea23fc0d944a396b620fc4c4890f15aa126e4988b5a892f095c12e80b3092b09a40d8448f812203c2245cf8d145e3e3a243c96312ce06ca242cc071305120e24184b5045a2d7a241ca5513ba2d72122c245171a0922240c58714ea2d5a23fc15f076111d6294815f09f511c65ae82e30a4e119e28f8bb10a3111464d289ad16d50e5e4918396889b3f6c31d8fdc878f3f4c7ea83c715b62d6a217c599085d111e43d89e314ad11165d781e68877276c4ec81ae887336c46e344379bf609b46fe442f85d60dc208fc11f169d0ef657583bc88532d440f58bb103c9109e1d988a488431dcc204c74f0e8d07667de81d91f7d101e78b84211e3110167c68f8f146228cc0d94403969e0a7409043ff82422d3a1facaeb15ea0eca08dcb4f172a046a057cabf182e2b12056c0ad015e2d3a1f8ceeb1dfd0fbe7a981cf1ea90f9e7ef83e687d31c445aa436996b216841b441df83be3fa21f3c1df1fcd0f361e68b5a87cb26d424d8b5887c321f445143dd8ef22c6452e43cd87aa2f241eb43cb94b630ec52c43c99f1a14ac7c743c79fa618647ea41df9fc6077c7f243c594e621d43bc8a5887871ee43db81ae8783)) (q (ReplayFast.packedGroup 6 0xc424746ad93ce2d7a33ec3b9019e19f2355c349178e0d32354cb5304d2028c12d46a58ee61022351c9c9139606ba350c8330bc5186630c82c08d3f18ec2c4469d95ae0aca04bc09716991a6e0f9803b03751a665a9825f17360982222cb51088a079234bc61905651a563bc8a6d14c1168e25c85a2891f2d34147848e8d272d7457c8b52858b0b1415e4691806203440cb83448d1f057c0e34333901a20245a680cf06651a3616482bc8d1707bc0f9835c8d1316140b18687837e2ed40e0468583de07cc0d8468381220f42340cb5705a216141a3467f8ef229cc26e446788ce2d7233ec0a9010a17da28cc7790a3119ee5af8ad5139a0aca33cc03303460d1233bc47d133a2d6a33ac327065206aa339cbf5169a00fc336898901e202445ad467193a627540d7466f93a6213c2f1466d8cda263c23c8b5a8cdb26545ab42d585aa21045ab466b8f261e24298463d96ba1494311851e8c5f2d3407c8b8f01e518965ae863502ee1452310c08d01e9187e7b68f7e86033d8c79f83008c3b3c6c796460d9de63c1a305cecd1dc518267508eb68a233a8475e42ff85fe1442303ce011c2d18167008e1c8c070bdc6f545439baa37aa289cdd51be10aee15d8dc6805b00b46d1450d9b12368a282c02d1b3914066c48d9c89d313a43128f1c89d30bb43108f0885db0bb430f8ef485db0ab430e8ee4855b093c2a18ece849f001c2898eb8800f093c15682ed000e39a2127c24f1d450ab627482ad0c1a38ba274c4210c163862210c39b0c12380a1cdc2f70c0e37b217bc2f70c0a375a17bc2bb0c06372215dc1b50a0236ca0dac02d05ee367a016c2dd0576362a006c00f001a06d4028830b00590e461cd88ed11de0e4427443c7837227543db842085e718f41794211842218ba11bc2111a2e08dc2868d2e85bb084416e85051a3107660ec83c68c57076431546278c4e18aa334cf8b1f35199e7c48f9a8ccb3e2c7cc46639f123e62330cf691ef1197e7b48f768cbb3cdc182465b9e2a3ca232ccf131e51195e78a8f268ca73c4c79346519dd63c02326cec31db1192e7628ed88c933b1476d464785f63ab211fce23047d1916712823e8c8737e470646419bee383231fcdf91c1d18e66e78de08017002c6df4633801636f2317cd1705b90846317821119d918be6748d02856f3fb415b42fd9fd60ada17acfed1fe10b667f58ff0840308046d342ab84023692005c201001636a2110c2ab1b19080631782d905fa0bd410082211aad18be1558d908c5b0aac6c742b79fde0ada0efcfe103bd0f1e7e883c68c573f3c1e3458d9f9a1632314cfcb0b1907667d381d88c4f3e940ec45219f461482287cfa10a4113b67cf84ec860b3d1418243039e860c0a1f7cf4107de143c7a643ef87de3d62312cf050c433bc430fcee10c3b3b2c2a1ceb50a27093c74f42fb9cde0bea17cce6d05f10bc673582f08a23399c176424f800e14442898e65049e39d2289c5131d0514462888e90847f38d411f42bf9c660afa158ce3105610bfe71682ac800f183417f80071c56150c71d4007800e3922306ce150c1737fc304cde90c0f374c302cdc50c0736bc280cd9b05ef0aec6c342dd9a5a08da15dc50d0a020bdc16e8d4f1a560aea280c5011af5143668a850599d233fa10bcc7f042d0c1e63e8216856f0c1c15b85051ff50ade15b9002860f0c1c28685051ff1143615b900083b307647dd850d1f6107660ec8fc48a4314847dc850d1f5d14860ec8fc289db13b47db850d1f5913b60ec8fc0860b0c142878f50860b0fbc7ae43038606143c7a7430387de3d6a180c3010a1e3d2a180c3ef1ead0bee17d8301049e39f2180c5131d150bee2888e9885f30be417d824f1cf50bee2898e8885f3144474b42f185e20be41278e7885f3144c74342f18a223a52176c2ed05e2093c73b42f18a263a12176c5111d2508fe11f82ed0a86390a176c0071ca10afe18282bf0a86390215fc0071c9d0ac618182b10a8638fa158c0071c990ab618082ad0a8638f2156c0071c950aae15582fb0402354c17842ab8a0235fa11bc23705f20bb415f8d50846f14046be4217856213b410b82ad046e0aac29046018d4a00fc5a6449f9e7a3cec24f8f3b08f23cf224fc98f16b50f961f2849f169d08e630d86170471125e24b8b52896b06dc05284b4829f06e40d08173029d17fe000888310a220aa0fdc1fb16162cb2295cad715ba2b6429584fe8bfb06e42598159029d01fe0db80c7014a01fa2fdc71d16a90ae656b82b8897f099c0ae84bf096d10260dc84088bf306dc054807e8bef06dc25a447f8a5211fa264c4c916bd17d657b8b5d15f62bf41bf8b528be710445e784128be310545cb840e8bdf30144c145ed8202044427d4193837a14a40b781ef02be064a0ddc1c3174e071208dc11b023d03160dd80c48a2b14545ae45eb8fb22d4a2f4c7d516a5179e3eb8b528bcb1f4c5a943d187a22d6a2f1c001105517865118b5c8bbf28645ae45dd91ae2d622edc1fb0cd103d607a8b4c86b726b41ad42bd80020af22ecc93516b5175e0e789c28bab22ac5ab45d391522d5a1aac35516b117464708b588b9f06e40a743cf879e2d6a1e9c3d316b50f561ea8b5a87b30f645ad44ab839e12aa1ebc3d716b517360db807e81f303e45a640f181e22d32079c0f3169903de07b8b4c868f0d1c5ab4345836a) (q (ReplayFast.packedGroup 6 0x90a400c8790d411ff65398a608feb010c01181e68fe719b44c483d08fe306bc1a0885510f2178a349c7110e4a1bd407c407d80fa053c0ba86928fd3202439286f50fd11fbe14e81e08fd71c745a746f58e221c7437a8b4c8fd32d34406803701e51f9e13b806b022d1f9639183968e3f1f7411e84d303610336066871f169d1f8e7588b591da23b4c29d8e9d0c111f8657c85888fbb2d3c09280a102391f6e078807301e51f6624c87d78156102a3eac1c1016e070a3e9c12902562da2162c3a305d20b1202cc1130361015e02c805716b11dee7be86630c4e077c10b8f851f2a143c31483e716361dea23ec07700e609021e0cb5f15f20f02119c46b08ee11f4242887316ad08be119822f09ed1e6608582dd025a344232ecb5b0cba0f3a367cb5b01221e6430b865d97ba0f4221ec66d07ca10f44c141bd837a06ca169c2d316ad15c616a86dd0bc508861838d9916a236140fb82211b4236d210bc2170d9d11e623c865c860315c423c830089db085c27643ef88f20fba316c3070c590bfe24f82fe800f0c1c24f8041000e3af2178c49f05e1108618380410842387217cc49f05f1191e24f864685570c1c15547d1860e0882016c041060e00b2100c30704010bb6020849f060e0bb4783424f860e127c020824e8c070c1c020860287370c1c020839a855b0104183849f055a3b8a282c041060e14123e7c041060e108470b42bb860e010415d41b5860e01040da42dd860e010416e410b860e010408542f7860e010417b8df08c73002c31c4627842e189a0ecc21703b118ae10b862a8a43085c290450f842e143a330c5710cc1197e2b8865e860711e4181430588f23ce418247cd8ae23d92386c5711ecd0b5e386870f035d0b5616a82d716b51f165a68127006e03e23e1c70d0e1e08d20bbc1770b9d1f062a8848107951ef60d884a7059e13e23ddc1c10086071a3dac4371c110bbe3fa87f303650936177824c81ef03dc5be80f48f5b214437547a9969e032c08e4689807a0a3c34447a796b60e841ae83cc8f4737ec1428dfc885b1ebc1d24425884a10b45b4479b86260c640d5479996b6024430b83ce8f2f2d7c3d78afb0b111e5635d86350f271ebc5a9473f9a521cfc69346e796b63bbc20386e68f1f2d4c31a817904b11e3602083071b320aea1bbc9cd162e14b21bac37506ee2da224dc0910126126a3c5cb4d01e62e3407b4789811609a41254785969a00f423b848e8f0705e40f446f78c2e1bda3beceb316b23b5476b873986f63aec74d8ea48e5b15c423c8f6b1d662d647538ebb1dae3ba477d8f0f1e463ccc1818f671ee61b7c7b78f6507de3cbc78f8f0b1dee3b9c370ced11da60dec74d86088dbf085c7c387390cd218ac28785e583be18a41f3877a8a7317946078538842320643d682108dbb21c443b81ae842b29cc10a46d18e3e1c2c317463394d6297a005c3070c66002c0fb8d9680170aac00545719ebe1ab47b043079a9605946a642178ae22d743688b508083010410b872d169a1a9c183404196ae0c1c0208216893f1b743708b5a88f33cf479d8479093e1b7c5ab447988f22d323bdcff3056d1dde035806901e91dd65af8af913ae0d423b8cb5d05d61dbe2cc85148edb00c42bc876b82c607023b4cb170bdd011e023802f068906160c28b5c8b5716ac2cd8a588ecf11cc23d8b688d1f07bc34747658e261ae40d8476395f2275c563475f8b56166c52f475b85c6106c2f8412d9a5204b4693475988d6118a38bc7170e3606ba1b0c1af08761d841b0405180a21d523abcb17139a2b1a3aac03106891d4e57d863708290116017804506891d3e2cd856c8df729ac37d474b94a2293c2c4474796ae29d42c044798e8e268423c8b568e8f267c5ad4745894e0e7a3a1c5150a3a0b8c05e81b0827b04f42ea4741870206c239ec56f16d11ce67ca8f9707923dec7c0473787c60f3237bc0910ded1cd67c08f90840736ac1018dac8e632d740b78529073d184630885da8dcf3bdc11bcf0b1e3d084637385388217084408582368e5f0234342472d860e00fc10b472b9d4a3aea394ca51149e0aca393c0f5005603c2389cb5b011a107c1e641f79b5607dc6d644319e2e10c478c470783621a1401b81c88e0b2d741038bcd0a391c0e7b78f808e03225419b46ff969e02ac08b46fd8116129a37dc4810de116f631b85bc8df337446ec46f782c6090a37ac127169d1bce4f186ea890f3c5c2438f188de3058c27e46ef94e6295a376c2e90a291bae41885e28dd316ac5a846e586460c740d546e3813e0312367cb5d1efa0f243318f851f2a1b3a370ce6105ae398a36fcf3b0cee3cf236ece6105aa398a366c5250d991b6e19c80f28b7b0b0461d85bc8db31b645ae413d97ee174a09bcd291a4e04dc09e81b08db30ba423346d79e1e3c8a36acf231e651b4e0298690842b085452b46d19f6616ac7da46cf8c4e143c0ef862905b20f9c17e46cd8a462da2365c7e103651b1e3638b5c8d9337646f746c78a46164c28e46c58b0e1b0c0bd85de8d872d4c31a81790b0d033e06780d103550b4e16a82d316b51b0641c85fe8d7f2d5c2bf803d068d1af612d8baf04b91aee31b85888393070c5d481c88d732d6c167841b07b1020633e84cb0356020412146b796a6099c0b686988d6b124406584628d671ddc3b981ae8d6312cc25881aa8d5f) (ReplayFast.packedGroup 6 0x174a4a7cb4d024e244a3ebc6350fad252e02f8912904f209c1ae894b03611f6617586350fb1253620f80a10be5252e253800492933b1c1398ec8928f0ac47028e1a928b0e8c0d5494390fe3dba4a0c40b17ba103249ec93d0b1124fe1ae875b08220f6605081b080eb0f4403a83d8856323a415842ff91d20bfa15fc8e9057d19164748644847f23a411f424f91d2093a156c8e905591b6e5a687d50db524f6608852c837b06f40d8493b8d62129c1d842db85b60af249cc47716b50d164eb8a8b14bd035606a804f06891cbe1ec83d505961cba489cb4d006e18ba417c3a912262d6a129c919105d0946129825103c124de20a8071081524d631b85ba8de70e5c0dc86f289d73b04275436396be243c1b1493396be2c7448c8588926327443a844fd82c214a427e46f99c1214f42ab86f8925f2d3c02a80fe8487185c12148ef9d8e23bc764492d886e3812493c98910e61212245cf911f26122c7b5861e81af3b1c76480d70e81247e3db8838923b20144088b6a911719b44c486be80e701cc445491b811603ea488cb5d0ede1664486c0b50a3d21be045886e8edf1dbc5ae483d96ba05e441e426584d609945b44247813e091a485c87d13121da2483c2930a61129676384a51d9112865ac85a700aa0d921bac4a106e9240e5a68125111524063b085c6912f12042c2889714ad23fe390820c8ec71e7c3b1439d962e221c1ce48fd82f61d845a88b5d0b4e145247dc5a716b123e65af88bf0b1123de30d85ba91eb2d5458c885e91e702ac248840a91e32d7c4e68b17102523a671482931c4d08061008d991b41239e76f8edd0752244c5ad45af8b5e1ba4472cb5915162d72471c61b15aa0f52084cb5905be1054084836c870323ac1c08b5882ef0824262817691c30244147824311bf2eec120467396ae16fc33985d491bb118c237846516d1236e07180e907ad2366089810707ad067e0cf805091af2d3423b803d01dd234638a8719035d23365ac805509260d9243bc1f503e22da2034c07310ee01a406248c994be302c52a423d969e124411e48c796ba06142d382eb17ca172a2eccb5b131e17623abcaf90f3e2b5c3ab4121906204842f148c384760782460c091048522fe1d4890f16b5212e7c88520849709245c9824a9027243c32147cd8c36197a3d6cdfb050237f2386cb5b07ae2e4c1ec46618c2a176a321cad50cbd18fe321863f1bf637f46f98de71782379232fcb5f05663054296454b969e0a5c24884d30a9511e623c8660860b0c1433042f1860a197a158c2b105e10aae1558db8840308046dd46618e1a19821f7c70d1ee90bee1f78f1b1e610be617c849f05f63aba3aac2f91d551d0e17c8ea887df0fbc3e643039e6a0c0a2d7c5af16a115c63a18b5c85a705a44f184af0ae20b4c2f146e3803a1b8a379c5b90356168c425468396b6185c341407d810601f2216c42d16a90dde1bb8b5e80a3032402846c190e21eb2346c87b0de519e64e486c08cdf247433745f796be2b544e38abc81130e9c3d7808901522d4a044c7af16a602242fb431b863619e2258c4b105d21a32102c16904090c560278754858b0c5426182c48ee72484409421184222d4a28bcb5d01ca044428b474d8f421d343b985c68d571aac5ab450d8c5a1432310c621169922e65a7809f023914e629c8b52916f224444781ae916b2bdc296483f907e29ac2e148b395b20b02457cafb058122b626184c5035522ae3d282b291530af40d548a7907e2d5a452cf3306050dae5af89e506d5228e0298344914308d42c447518ea2171a1b0c9d716bd08160a9814d0f3a0d82066c0cd040a2d3244fcb4f023a2e1408f489d88f2197a44bc87d16ad1d5606481970ea903e601880f8911b122c5ae405780ae2d42123cb4f023a2e1c1ff406980d201b4123488b969a022c1574889938a2a2c34a48859e3e21fe3e68f2f07dd1af635e8b5290ef01d403d824680e701cc03b824690df007400d8015092a1b8a36acf0f0daa0c0a0a2cec707123b220a1c145028604721cacec91d8e0e141ca886d96b214ec5ab43999d8e2f6c764438987320e245ac461d8c3a0c02435cb4f0932015408f46df9ee21b7a434c48b1f023dac7b748678e461c8421d486596462d52431c77f13b62952430c8750902297a42fcb5517fe14c207bc0f71699217608481b08f332d4c6f285571bde38123becb4d19fa1e62275c4eb0ef913c62788b5090b726245ab4857806e07cc0e548559802260a429c235111e178a371c3390dc5125613384948d5f1454076851c81a32d342358b4d01a21aba267c917123606ba1c3c387099d13ce30b82cf09e50896094812b044a0ce239ec5750e79213607380eb0a920ce229ece0b0a7a37946f7484b85ca0e8c34642ef9bf60bbc6fe484996ae0d2c5e28348908f029c2e64845818e03240d548438e1a3dca420c2eb0be1128e04884a2907b2d742cd851490772d742cd851c90731c8c39081ae906f2d6c16788288233045c5ce8118906b1c8c5aa482f95f62b1a416c4111796103a415c32f16b120a65ad83d9171e0f4a413c2cf03612096025811a812f02ac5a740938126025a411c57f103d20863d28ad9158d000e001842b0361207e01e81c0903b05d428a481590aa178a409c9d31001097e5a9825f172a096a406cb5103ce2e140f447258e4a1bd407b4809851e)))) (q (q (ReplayFast.packedGroup 6 0x1de43fe4149853609da0a3c7490eba171a019cad90ec50036019800c826b02ac08c411186f63a6a076c46f0bb503ae304860a81cf20c440a402b96ba154c2a28b5f13ae2d5458c8073041e127c5a6802b16ba2d7c4eb8b551632097c14785b716a6154c2a2855b0aba16bc3dc87b701ce2d7c5ae802b16aa1edc3dc849f13ae2c642db8b5304be2d3414785530a8a156c2ae82ad12ae270c27d862902c61e2429687bb038e26f431d80bd036203b4089871d169e1244055840c81cf222c45b876913062d3c1f287230ffe20e453080e716be2c642a9854502c626f2073c0ab01ce13ec31481630f1214b43dd8823038e18ec5ab80bd024206c41268113081901ce0398b5e81cf0a3c0b1881e812f2c5c1b140738c520aca015cb5d16be275c24f85530a8a156c2d78b5516321de412f802b041e0acc2fb830709f608740b08223019a1c745a7825d068d00ae5af89d7163216dc5a987790aa615142d7809716be275c58c85b716a61de424f8b4d0aa615142ad85af0f721edc4f680cd116e23a427d802b171a0a2c14a871d169e02ac0398b53169e02ac14a828b171a18ec0a4843d01d6227c5a840738a5a186c183816104562134039843d113e2d42039c4fb0a5e04d45a98149098e051c21286e28057039c24f8b4d0a8a156c2d78b5f13ae2c643bc87b90f6e27b4297855316ae033445b88e909f604442db8b53045e14b430d80730aca131c0d8866d087a00ac4aa87690235025e15984d70d3e186c1838161012e033412e849f169a15142ad8b570a5e08bc0398218868f2d345ab852f055e044419c42bd82322d3a12fcb5f15b222aa12eca7304b721f45304219910e20aa04bcb53052608ac29882131806025c12e414996a602ac2978111026a08644df825b092e006c3718149084908be24f8b4d0a8a156c29785530b5e2c6447484fb02222d5c5a9863b0e3a2d3c48180ab04b62dfc12f8495045e1a4a12fc6bd16a1096e5a98219137e06c405a825e81cf1de42d78b5f13ae2c643dc87b70ab2127c5a689ed16ae033445b85450aa623a427d85b716a6156c2ae867d08da0d1c4df803304b62e3407382bd16a618ec38e8400857b14b44f4861b052e06ac2638463057a028c1f180c488032d4c5a780ab0d7a2d4212dcb57169a11b41a3803309f62d4c4df82190cfa14bc088857313d6022c30d81b10a5a02d431d85cf04b60a5c0d5846308020af24f6ca7312ae29824f5cb4d16ae11b403984c693d314b40ad830693cf1adc26c495b95d214b22e7c15b0b9d1ff643a87fc91d3271434a44c98cc6210c26448e78a421792425c431036210ae78b842b1e311ed6535887514c11b867598b591d4e3aec37044c99f0a3dbc7ca8f8110961792001cf171e3210c4001848682ef18ec264415782ae05da142cdfb050a37f236fc1710b9118a60b1830688131d8420444e981421a1224fc71116a906ce47681b28083187402084071dd9122e5ae8f7b1f02122a226c62907cd0c1e30d8ad509ed0c0622686de8083239c4ad87b511d20c0424f8041060e13a4796477b889a1dea396c44d11ce1cb23c6c7b512b61e3210bc44d042d182e473860a800f1ed44ad88e9000d10864ad87b508411946473865087e3239c1f8402d92b600b2176c8e712b61ed447482ec8c07256c3da86028737256c3da839a8a0b256c28247cf92b61ed43e742bb92b61ed415d410b92b6042a21cc7b508710bde3da895b05ed18e63da863880171ed40058dcf1bc5077e22681de87cf11341f349dd91ce3b9a4eac7b51b99274e3da8dca939f239c77449c39632154c2a2855b0aba15642d789cd14d629841068b510e9e16845ae86c116b1270630d82b2937f0d3c10c811109290a2614481f1038d26f64eb8af70a5a132430d84f69377083453047df90b21782365c7df0d951afe0ac85ce806b00d406a42ad96ae11b435f424f8f6a239c4ad824f0c16263415645e5889a18ac2f249b98d5a275c3a78b5c936f10dc6f249b58c3626ac32e49b39c0e37442a1402380460dc24d8ca6d0ef2295a4d6c35d16b5207e5358b57090229b440f49ab95aa02445ad49a996be243c33d49a38c6a20f2374c6e90b3608b24d0c7b512b614140fb84388c0b1814158499f93ae16da4cec48114ad265e5af8ad711550f5e417890f07ad265653589cd14ad26461608c3511f1017608980bf03610096012805d0851217603c805f10b9263e5ab8585061122ce5af890f1165090e0b18242931b3ac41cc8eb2889b11344c68b5d1fb62c047ee444d889a2d4a4c6cfdb0c6e3f724c5cdf50a7925e65af8b1913ae16ea1eeca7307b925d65af861b0d2e30e41604285850a0a040d8497183362d423dacdc1041e370a3d8cb531bce37cc3da420f96aa1ec41078b5289f713fc5d684fa92db12542b946778cee2d5a4b4c05d0361259678589439f023c7c4a1496380760de4424495f90863e12303c60705fd2576306861c8827104c5cd841492a70b4427a478982c60a3c3c445e388ee254a0dac95b169e344c09681b4899f06bc26785e2829f056c0a7477d892a098216ec95b05ba1df24adc0cd19cd24b66ed8def125925663a18ebe8de315e4378495790f622040d7473f82c6238216ec2dd02161cfc68945c78efe171a015c02b00be0d2a4aac02900460d2a4a9cb5b05a21b3a0dec42b12c606f24a8c03f007a) (q (ReplayFast.packedGroup 6 0xab65ab831705590bf65ae8af70fbd0b6616c82fc84a72c7456a825284531e642b2416582ca171a077c28f045203ba4dec10b0a0126ce75f88ef9daa242a2c6c58d1ded03c601e846d01e10bbe040879d11de18241778606934b3dc47c08f970a1e07640ef82b704ca13b41e48f9093473a6c4b14513814e047a209cdd11bb2144c209499f9e223c8a4c8c049094d22a618a88a8930b12444b3c0ab113d258e28880810f3a14ec759860892ab37441cd8607136e0bfa429c01d013e125a3d0cde5049d154e1f78f8507923e5433485528e5f2d6c23b872e8c8b05440b38852828f276c3d0814685f3191417c423f847e0be2323c6450c8d0bd611f864683bf077c17a42d983be0b62328c9cf0ca124b64e78efc9217273c77d42ab85562752100c20113a90afe71082be91f736dc4e9463b8c6e2d74580863b16a516a623585a891a323445aa40d381a62d3a47ac71d16a908be545822e9123258c5ab481393462d723d5c99116bd1c964098b5e8dc71c443928b4c85a7059c16946a580361b8a279c01d003213ca346c4ad033215e43a7439f8d5a1a5a195c89306550e663848b548193272c1cc400d8192003204ac39f16b901f604a807c8b9f245434644b18f56272c3b086a488430e8c25840e78842173a02ec07b00b901ce03985af16ba2d54073889090cf00dc09381f3009201ba073cb1f10fa219c391872110c6039a0a4cb4f0fa605245b448e9841a255c52c47a9969e1f4c3d44825969e049c412407f810a01fa448cb5716aa2d443448711169900d618c80348f9f065c0ca81aa85ff1f3c17f4035832e00d2447c08f01891d8e3b18f8c91172c7c4438a54910b38442b2455d9c0a1812210c55d12590ac621082b08b8b174c61185c481cf255c07381ae908f10e4289482b962e1f8e4c4887d13050f9e28783e6846f08dc18147cd838e2df40e242218442274a3ceced313b91bf610985308c870ce444f45ad96be08d426c42179086085a2cac6ad09b1163675281d08abb12ac702434b8ca63c3c1a5455990fa2c5c2a2c9cd0c650f9e0ec84ed03be163417a83e7056d150627f8ba909f1140e4c289a51305139e09381f300dd13665af8b1904bd12f657c8b5e86e70dcc5a744ab8aae379a231c087108d10167c68f8f080a150429f84e6884704645a74135826a2d3a08cc0ab053a0462146cb1f110e04ca0f8c1f1051910061f78f8487331e7420041b39d8e3b2447781b286bf09344a041d59b0a2d446cc81f7110904864ee83990fc501ce0398b5502422d4c5a8835f17761c745a780ab03a90d7e5aa807316a20484361871d169d075614e878e83a33aec040412183aa16bc5aa8b5f163204842c889e513c620e2090c07303aa2d545af8b190702058c09085af0efe2d442d38b5910ea0d7c4f18838824316bc356812110c20742209c5cf086e3812113c5270672089a1c0cb190b5e2734319887503a10df6248882a85030a042e4435f8f9a1bf21a7cb4d0a520894113434b9e46227445288430ef509ae70f82be83ab2d545ab8711169a1a245a841d191f62d420e0cdb513a504ce52c8c3314a9048635685030cbe186c27a410996be273432140738b5e2d742ac828f16be275c0398b55163216dc12f8b5302c6222c115859110c225c43c0820d16a2071c0e083c303a607440ea869f138204245dd824101b2038438a80fe8213161c38a8b4e81033b444ee407396ba2d7c4eb8b55163216dc5a9855916b20d2c5a88b890aba19f424685af069e1a242d6859502c616443c0877f12e2097c147887d0ffa12044748857097a071c14481d303a201cc1af86e508ae082420987890a8a0174342826b070101ce5af825f0b6e2d4c5ac8b89007e01cc4c48b59091a058c147845d08b20484084407383a2074c4c4848d0b5a04840188b59091a058c5a98b5f051e0acc34f80731382042427a8443076a176c26580810f12151409984d901c201741be438189ea108c231437d86fa12aa090c20f07861e2409088310d0a09342e9838106d9042634f89c1021212540d8808b048115764858b4f019a0dce14e82a686972d545ac8b5d0ab216bc5ab803d16be275c58c85b716a6097c147858511d225c452a8893111e22441a5855d07860dcc4d482b3092a186c0b184f5048206fc05e808b065d23a61478163038122ae5a7870706720d1a445cb570d122d42442c501087116a604885a890f700fc01e85c2909b0dcc002482b814e102a3feca5b181a297a3ddcbbb04b11da65a9820902e6161a3b1c4251f1d1d763d788f48e9310e46ed434f96be275c2c887810bee0d3c43d83c28553093415446fd8c66297c24084f68a8710e42a141bd9e2e3c6421881bc8dc3267c5af42658b1a0f9a124cea71d7504ce30d8ad9049213d40998264837b259c0de46299da2277477b460b8dc227722e7cddb1bca1e646f789b28b633e0477b8f6f0ae73c2c44245659c360ac202cc415126e01622aecb5700760de41a54559969a1c445aa45538a1e17922a2c2490f9a1a62263c0ab0b610d361a68b56893f07cc02d81ba88c7184c5b4434f938a18ca1a6c34f17060d32069c0d3014e045a212c53f0a8206c2113c78b169a00dc37e80f68447088c11384f6851b0a340e144018ec21d421a3c0a1113d0c6e02780c90635097604f8125080508be4eb8b19043108ae4ec86c08433) (ReplayFast.packedGroup 6 0xf942ee40b1816202ec12c4485851e1db213bc58504ee2d5a21ccb5d0d62119a1ecc5830c2109de43a84810af20d12097cb4f094e1b34024829b025e09da1c2cb4d01220a3c46b437593060b864418838856333f45a68b4f1a2604b44aa428b9efa3dc47c08f970bc904c67be855316b904a616e862d1b4207042808439082637441cd82b1136e1812054cf7d1ee23e047cb862b05b2113439a8520814b04c41908325163e1c743888b4f169a015405286ad095a2d745af85b7121e2d4c242829d07ca02a42d140a582620c8438e8711169a1c8c3908b1f16be243c24283e502520d040528b530b6d04a6098832116be243c24283e50e3a2d3c02a8711169a1c8c39080cd061e2d5c4c48893163e0f642d08b5d014a2d4c3d782eb0ade18f41458711169a1c745a780cd018e029c37a8125025204ac08b84a705461cf2145c5b90372056c0ba88390ee220c431b8631027a0b04183857511760e141b340a981520af2143c4a705c2147a112c1610a5213e2098c71d169e015458f80cd02621ab42568b5d0b6e0dcc5a94131819a1c745a7805506e615b42bb87790e222d343918721019a1c745a78b5f121e2c7c1ec8b530f5e202c1e084fb16ba149c292852906720a2c0988711169a1c745a7872316be243c5a98b1f0e421ebc1e08b5d0ada15dc1ec880b09f614a429383390b421de40668287124e0f941758224850f1c8c5af890f16a62c7c39087af07822d7438e8b4f00aa0a1a145c52f065e240c513828b052a0dd2143c499050d15b6066871d169e01541b9856c8adf2d7c56a8a288adb1c745a7813116ae1c8c390805516be243c58f8b530f5e0f045ae8499050e249c4698219846a086225cc3c30d3d0a965a98179054901a6122806881db15d4327829501d904c658f813109721c7450e455182c62022098c0cd0e3a2d3c02a837316be2c7c5a9813113ae16da112ca27140504c638e8b5d16be2d4c3d78b4f092601540668b1f0b421de446e877916ba2d7c5a987af169e124c02a80cd163e0f642d08a2b0cf6154411280cd16be2d4c09889e513c620e2098cb4f092615dc5ab89890aea15bc5af87af0ef22d7402a8b1f0b42135c31b870508e20a1c175833910ea18f40ff8371144a09dc3a3880f0546180409842258ada13ec32786550a46149c2948525044a0524512889f08ca0a4c407877703620e0c175837091bb2d3440787c3140e289426b806b0c6e1c1423882eb0362017c1b84551969e124c02a80cd034606842b4855109f6148c29385290a4a0ce413b829b05460a5c46e4a2b921e2d7a514c67105651d061c587408e7b1cf427d4a27969e240c1498a25969e015437e8276884f2d5c43a84268507084c1414a2382f22d4a510c0a704ad287e1e182b281e32d3414780f093df0fc4329485b854600220f6c1990d0a07b22e0c8110b811216449830f10b61212475c2a302910f662d082d516be23ac4498321061e2d5c58e890f13121c442f78485027a2d3406687230e422d3c1f288bb00aa27bc09a8b530f5e0f045ae82eb095a1cc41b3833907160f6443540a5969e015414e814f057a02942dc48eb96be23ac356871d169e015458e84ad16ba16dc5a980cd06e528765a780550d5a12b425d8b5d0b6a16dc1b98b5294372d7c3d28b1d06c5285e246805501560a742da812291d723ac38e81350e222d32034c49500d206c20a7c209029d27de0d584cb029d202e5af8ad5101523ae5af8b53142e23d447589d70b6d23ae2d08b4f093201544fb82d516ba0bac3888b4d0e620ce44758a03014203344354a1982ea0a5a50bcb1916bd285614e8b52915f2d7c3d788ae83fb07f40d84999820e28522e0c9990b81285607185ca8b832c3456885c0942302e41204a0f8426241a506c9e51071281e37e8116940b299c5304a0383620cbc026837091d72d5c4c488ea94030a741c645e58bca148439acb5d1efa0f2439a49ed834627b2475cb5706ca0dc443988eb027902d605a80bd101904f609e8b56850705ec0f04131969a2d3c0a487d302621e2a13fc28304fe06c24ffc16d04c50e260fb81c0870b2d3c02a8389070a052209acb4f00aa0a7409a49fd923a27ee40b8530907705bc41d49f9963e27e2034c08b00d127e6443888893ef038c0808370848f2d3c09282468e0b1c145ae49ef81c604041b3470582de14a4382424584ce091209acb4f093204d24f6c1a1035509160b0824483ff015424988cd11d60dc20fcc1f903fe06c24f5c7a5100e276a4ddca6b138a26ea4f4c9df0d8127761608c39056522e65a7812511711c7e5a780cb169e0a7405584910e3d276e60185309367381415f439982160b74689839919f923a658c89e313ca23a22e4c743136509e613c85c8851b083414640f3807a11b4079497996be1ebc57c897893b32d7c58e88b2836b2d3467e81b493ab005c00a80190e0d151676a865085db21d42a240738c0e155c4aa404185da0102015c02b00e5229e4aa8603114d274e29d8e9c914f155c30345c3914e170a4e7cb591d6214ec07549c388ca1b324dfcb591d660dec0e8476b851e1daa405c6710cbd184e05385f2856f2c34405853081db184c07641df83be0ada400c0a1023d12ae30284ab05611f7e126885911e51a8e78f83028b8f1d5475f45139e420c0a0cec6a3100206ba0abc19d02ad031e5a780c70a25))) (q (ReplayFast.packedGroup 6 0x37c5a88b4f053a02ac152817912ce098c03b823d162e1dfc3c0839712e217f40d581b7041a1f5c1698797169e102c269854b146e141c23a40df8dd2037c24a42a9969e02ac58b863b0c6a2d7426889d710c608b42c28781072e12e42ba852d14ea0b4c30d85df0bc205ec0b1853f0ef9094e5a88b4f053a2c5c5ac89cd04a618ec31a8b5d09a20d1443189dd0f020e5c25c837713e217fa129c9cd16a22d3c14e80ab022e015c4b3823d04a62d445a7829d015616bc2688b5d02f21f5406f849484a70aa45a88b4f053a02ac11e82a50faa1ebc24a801f05c6134c4fb825316b50aa65ae8a1d0822134c4ff81b081bf2d7417185cb0226105a06ec01116a2113c22b845f112603745a780ab053a045c02b805516be2d5406f8b1716b22d3c31a8b5d09a2275c1a28863045a1e041cb84b914ea14ba06fc89316a2004403c80dd169e117c11e844f12ce0a74055811700aa2d645af8b5500ae131c22b826300ee0bcc18e80df00222d7c58b80dd169e2d4422f844f053a02ac08b805516b2015c2638457112613443ef8345143a0cdc44c840b09a60cac28582a8863b2d740bc84a70d6206dc18e85af0b960b8c24a431d8d5a2c5c5ac848314be1dfc3c0820d072e1f5c380864485e72d3c11e8967053a02ac08b805500ae0bcc2688a1d09a61252179c07700aa015c5ae8179094e119c04a824d0b5e25dc2ee42a985520bcc1964263969e0a7405586bd04c61f540bd8b5d09a21f7c4eb84bd0bbd037638e8b5480f32d44227845f00f2131c38e8b5480f32d7c2658a7f099600445a880dd01be0c745ac837f0002004c227845708be224c11689e50e2e01e2263c4c7169d085e7b5821694ff2d54000877f107127de5a7823d01560d744fb4079969e08f44b380ab00f10dfe2d78a8b16ba18d41bf496792ce2d3a03cc9d716ba18d44fb843900f2129a008c01116a908f65a7829d047929ee54587b494ef2d7431a847080230ca41938b5114ee004431b4a79853a1faa25ccb1d072e12e253bc6750cfa1c445a647d7849a214442787d716b929d642884b90fbd11465ac83b308a20d524eec88b16a9026606f802101310dbe1b7802906c908f65a780ab04790de656a89dc856b058c15a403b96ae00ec1bc49a3939a265a15ac58505691aae4d18b568aeb15d45af437986f21aaa486c4cb1219287e19788e693bb287c5af48e796b20db45c4836e891727745af42c98c2e0b2424546619f223f1c473425996ba147c5d9851a80f715f4330407180f601c412c4541859e150229fc53f09e9099e133819294e3058c30b88df048529be3d28ad70b751a0e5ad82d10d0529b604684a709f518be5a6803d0c5d23365ac832111991d763ae8b54919b16844664a6982ea06aa531c4ad0d9a0ec22edc64f0bb528b60cc84ad0af20ec43e6852714591886092862094bb236446d851a94b72d6c235808707a1294603d807104c5217e4eb885e949b07a401381e0837f0a3c0b1876b176a06fa514ca2914b10a0e1418a49976a078a047c08f083e0f52523c17b03c12916535803d16ad1e1606687110f0928ae5ac85a700aa28ac25049b1939a26c23bec77d16a5290e5af8b1d123222bc61a8796947f2b54405490d8bca2d4a377c7790ddd13465a780ab09a1217e58b88159516221c46447d38c3616ea3c9c213053a2d543c9885e8b17243428a44138b16165c3e940fd854603f2145cf7d07de3e14145440f906620521a8c24d10b2103a095cb5f0f3e2be41a8411d969e04ac244811c850f2d7414381b081cf039c2094a3d91ba159241dcb5d0362129c41d49ff84ce27fa123c29d048d28ee16484f69473243c5ad82cf0a4928de5a881b10d0a02cc40648c1851e230251acb510d0a06c40b7880c8fab05e414e82628c5f2d343ea862e94671c8c3908a2e94631dfc3c083968c5f0ce43174a2f868206bc1cb85fe945b2d340f786850672240e04680f68fe324643f8472f8d161cba0f6c16d03d91a3e0cc868e900307bc4004757872e1d5a400c16d03d11a965a78125100112a604380f688c72d740f781f30d0a0b8c4814275908a0c5423181aa84e31a94138827516d1122e0b184a887cf3dec7b88f8109163e5c1f3423b96b216bc11d836514572f441b343e196ae29ac1f043d988f60f62514cc3714ad104603c806b0821289e3168b511b3236841c447b19bb21ec46fa86f8944b006c00a80a106ba104250ecb59134e221c42c85dc85d30e8c17485f0818b107c05081250189280e2bc81630d0a06643e6468f8af21a3a1edc2d107b527de31a84168dbf129c0d884950dbd26de2b8880c9207016423348dd85ba18b46d081c11bb60bdc07381289177131426180ce91072d7417484c3102520be17487d6901f183c378480b96be2c7448782b290132d440f486af0d091f860f987cc89570e6c2554347969e04941a342ff9bce0bfa3bbc4cb0c6e1db6042855081ab06ac33a80d48e7b2d3c689812d0a091a8625684a70de118de2d189f68c233a6c4e7460596b20d9c5eb836c8c032144350420396be0e5c58b82b283fb36ac6d68b51040607f22f7cb5302da161a2f2cb5f0f5e1f8205bc09b016e20322bac7af0b1115b641783a10bdd13565af8b171232135208dcb4f00aa289408d87928aa72d7c57b89328a5f0cdc44a85fe8a4b22fc20d882889f30d7441440bb8822) (q (ReplayFast.packedGroup 6 0x13721b2c125123503965ac88cd0642124c02a80e506d10c7e5ab803d0afe11b418b854885cb2d64172831f06c91e663d8826a812f025c5af4151853a1e620a5c15102961f323cfcb4f0a4e14a419c849101fe1f744c844ef95f21e7c4eb820509dd254e1f289af05790d0e16a83428f571eac4a048e58d5a18ec0574855841a08b202cc0590a3d192e1f2843d10aa03da140c1ef02ba0a02324c6490c96263475f450185ba14023f7cb5102f21fba27cc01f003213e45ad48859b4207023ccc7991109154e4e3855285c3004435a41418e421c8c17081408b9b021c2e6488b95ae18d45ae89c711151eae31d88bf0f5515c6526857103d1096e00f801904b5128e17182df11c9024e04984a2922b344c3858cfc88df11bc4e1490d82ae06aa484c3ed1051240e5af8b190ae924066f98e0886df0dbc02c41d196b23ac429d81d091db2b544da48af963222ba46ec20d12ae2652461cb19136122d6390828c915f083425748999126221c25047d59b322d446c287d49123186c4d583d0911f2a2c44387fc909b21f44dd400584e6001212dc35d0596213212aca6b04b5084631d817b04aa0842084c3a107762d6c5af8b190211222e31d85ba90f71c84517486396322d7a025c04b06cd20b658c899490271ab42a3899c8f9b08343e6480196b23acc06b864c8c8b2d7c3db855284c3015c2d781e080ef29542d781e080d72d44322868500d601dc13047df90fa29ac51440c98efe03223a8ca470ea104e609c8b5e8faf16bc46147d583ee04a2257c4af0a491f36545888a8f7f2d641868a1e8f77221c29244cf94e6133a3d3c61b05e51a065ab8477007a1a023c1cf6b10851ae65ad83a10d7113f61a084fc85b70b0c16d423d96be275c11e477d8c3616f23bbc29d0bf62d3a098c8a510fe0c14098474f8c361bc23a5c935127d0c3e5ab857f061e2242397c87d1329070e39781c28ddb1bb45ae474596b6186c168865c8e2f154c5ae42ef81020bbc764470f8e3a2d522fbc90f0bed1c36224866d06e901ee23d807a8e0311fc2fe801d01cd178e2f18b5a8def11c40d846eb82ea025236ecb5f138e265a369c61b0c2e2d6c487848a899f21f426746bf817a25a2322cb5103d22e240f544cf8ef22c7c5144141835e213c2674139939a1912060c0c1027205045b446bd96b611ac3d3469f8682154a32dcb5f121215ba322cad705e5180623580e68bfb11fc1d445df8c3622ba2eec23516bd174e5ae84ad0b361cc45a7847110760ce42e1c04901fd167e30c82e30ea50ca61948314875b07cc0248127006e0eb4037458f8b1e167c5b445c196a61d8448087bf0bd5057e0f7815f0395152e5af890f0add12865ac849905d612822a0cb571312170a29fcb5d095a1d1217ecb5d15160bf229ec6dd0dd514be065878a8a4b275c5458a5484af1eec12b450b841e162227ecaf7047a30442c442ef81020bbc4768ec689d716bc2ee44e38e462d5225ec20f0f4a134a051c0a3111d12ee5af89cd09c512ae42a8983019a19b407343a98362129c2a041c992e207243458b5086871a9c1a185d287472c6411a86ee84371c3c11a42038206044c27a41d58af211fa073cb4d0672240c0d8407d96a2166c3c140418d3e0e5c5af403196b600c410784d30f4a2d7a018cb5b16a2080c1d4874b16be00c426a8afb07f62d7425e8b5280632d6c10183a90e9618ec5af8a4f181a1a5c1d383a309561de46cc82ab00162d440fb8d850fa236840e08ddf0c7e25c425d8031007a168c0d58b571d3601f435f871119fa0b740ea8ddb1bea14f4323871d169e344c09682f701ce0afc3a18041121a11c2020c12d16b60e841d4871119fa15e41d383a30356168c35f8f031f8e3cac24a84071dde07dc6c281b1018a38442b28ea509d63b0448586491e1e0fc432d8f23114a11e410d8dd10eee255448682851bca258c5ae8f7d118e1b9c1e4866316b23ac443f828b0a760102269c28f0ded12f6256881289771de44b885790ed5080e3bc8b5112e215e424a8b5b09560d745278a4114a61e043bf82030eca20a433682d510f61daa101c61b040512e61a381b089571de45a880150032280a24ac15f03de1f3223ac0450355117e0cc874e889f006c00a88bf121e26b4416422589fa2f1c112423984722d7a155c2ab1b5608043e88d85177236b220bc4ab0251086658c821885770aec46e40d593da0352207c90f0a490f6615d8a3c86ff0b5c5aa40ef81de2d32047c08f16b50dde5008b50848f091c5a7434590022d4219fc9c90c010cb64e4840e84772a2c11d432b93d62d5218ec71116a903ce0798b4c86331c445aa42b7856e2d52189c9a507cd0bce5af85bb185a0aca057c0af16bd031604680c485730a641ec42a994fa17020a7c4bb029d0a9619186d284c7276c5aa4253922a27a203fc20b00fd067e192819e847b22d45af41b7803e006c0fe40df96a6132c3be401196be004438e8b5481bb2d6c165841b0e1901e630d8ad905722d6c5f2895280232d5422f844f16a22d3c14e823d01ba2d5c1868b5906260c6403c801108ae224c12982a904c6037c22f844f16a2259c22b801100f203745ab830d16b2224c129823d169e0a74154826300ee02ac08b8057162e13443ef89d7143a0cfc2698973036217bc2f240df81be1ab453b849481bf2d445a780ab16ba098c11e81790b0a) (ReplayFast.packedGroup 6 0x17c5ae86e113ae0eec0068b53042207fc02887b70f72083c02a849916ae255c10d876902e60fdc03b88cd00d6083401586c10202115c1b6403b801a08441d08b5b00be2d740ff8051041e2d7c58c86e113ae0eec35b8b5301561ee41dc83b500aa126450b8123001e1da40b984550882089c1fb87d70d3209a401d8b5d0b2223340f5820d00561a14115810106d900ee5ab803b065e037c166834c844f18dc5a9421b87422d6c02f8b5d03fe2d7c58c86e116a60ed402a82970b6a0a9415387091699003610883a116b6017c5ae81ff00a2083c5af8b190dc2275c5a987b70f720ed402a84990ef20294257800d07422d6c0ff8b5f16321b844eb86b716a61da40b983f70fae1a641ee82690f7e2d5a006c2970b6a086c153800d0e122d3210dc30b16ad08461dc83b50f9d07fe5af829d16aa2d4c084cb190dc1014602f8b5d16be275c1d08b5b00a22d5458c86e111f218ec3b48197052d014602f8b5d00a22d7c4eb83a116b60ed42da8b5516321b8447c863b0ed101465af805f16ba275c1d08b5b077201545aa8b190dc223e45a9863b054e1da437282970e1201445a6405f96aa042402f80550b4e2332084c05f16be2c642d382eb07760a6c14e82a316a625a446387950d5a1cc428d87c3169a032c23782271699017e2d382eb07422d6c5af83b9076a05d437282970b6a017c0eb88a3006a2c6402a8b5703fe1a445a6899b0f261a9c3bf85c510620b5a02fc3b902ea1b9402a829700be1c243488b4c80bf126402a83bb16be0bac0bc816f077212a41da81750b6a169c372837116a60a5c01a8b5700be2d4c3d7817b16321f9c0508819024608c442e8125081a2d343ca82110435017e0ff8969125e0a7c02f83fd094e1bdc3568b5710ea0e845ad8b5f0776042458c865f0c360a940cb8163169a228c4cd86a706861d1c27a42dd85ba23ec6cc8500919b23345a848db8b0a06ea46cc8d911b6172a4ffc60703fa150a4fbc847128e15944f8c43713b127ae0fb81c091c307dc2a1476f8c2e2382173c4c305ce1dba4f4cb590b7212824eec5010a85002624e8008853f015414f49db96a207a40f2816f00920d724eccde50a85272638e8b54938b2d4c6f384371bde26ca4d2c9a516b91f8e48787e29387243c5af410b821623ec6cc89bc8fdf1fbc3a447998c721e624d8c70d0f1a18fc4ce89c28ea3272c3a8492d945a2d32016c9b50059242e76b890a8eab3b5c49646519dae1942324c7550c91268e3aa8ec08e871d0c324484d8e863b0215fce07057d1596703856485570aac6ee400b8556002a100c2011bb91e361008dde8e1b0804005450d8f1a376a16ec2dd0a1918b616e862c8217042c28644ef962e13ba34fcb1f109907263bc81c889532ec45ac827d02ea1b92009c013095113f627e8b5e8a7b1a7c5af441790ca1c320b4c1690a790aee15d84168df31be45aa48978af2225a2a9c55316bd0b861d082e0934328fc5af499194de2d7a448cad511211d1656c87448c4318845a64295938a29ea03dc29500f517de2fb8b5e889f2464227497793462d7a4b4c97716bd0cae1958b54927b24f45af491792d22d4212dc2df04b5142e356850a8737384416e862d0402289c4c8823f04d60e6c4d84879969e344c09682f6865b21e448b832c8df338446cc82ab05ba289c4c8823f04d626c438e839b9b322d445a78d13025a26821ccce111b320aac5a98de507360e6411f8a270df1268e58c89a28233124408c47998c7e1e624e1c26b047d1e663cc823e937f29cc4dd46f98df209aa4ddcb1710fa295a4dcc36b13c620e24dac10b0c5926c66ef8ddb1315146658c89cd0a3126be70882f5135e264447a8d130216289a4d7cd99055526b65a98de7086e24024d2c179118d26765a98de50aae24024c8c00b1bbe18fa4bbcb1913ae179237ccddf1be61be236acb4f1a2604b4016439b9bca2d4c00586410c7e155c6e88ddc815f186c05741cd839a0252039c39b00e518463088b5685df3ac475d8b5905de048474d46779ed6195c44e86d5042d0f4e5a682af0cee03d2139c273131d0bf6253842505f90a0e5a8821302f60a0a101c2cf04060f4a185c9570ddd0bfe449830b0dde2d5a039c07305fd17162e28b568fe71fcc5ad4973892a0ce23f9c41b106d16fe1648485035516065ab85bf0b020b543f942e188d60b82201c04908050dce5a7805506e5041e08384f686571de458c832a88d32d442d3817908d20a7402a8a48921b3c0c3734883980e14c2254cb4d019e12a204bcb5f046a025a43bc70916a914be2978b4c8fdf07dc5a84121937e048404040a384d2107c051433f90e6248419f479d96ba220c4864411969e0284208889e8d0722fc5af461593c61372304c0810f3a263430445db96b611dc341446996a201542d387ee805f00bc0d54435814a2d42219c435086621da148c615052211a42ed49698332007c00d80170b3628d24b0c71116a914a65af8a1b18722762103c34116bd05c65ae81710a52081a3a6cb550e9a1f924aacb5d115a1dc23f6ca8514ca2982251c9e513c620e220ac35d0362128c20a426d8fda09b45a9491b9e2e258478c41338b5e166c09948cd94920782150ceb316b2192432681110e850026150800884fb2d64246827c907f20fc5ab40fb824e00dc07d47cd833215e44dc45498c762bec5104369939a))))) (q (q (q (ReplayFast.packedGroup 6 0x32c06987cf0db20ba43cf8523053603f2186cb4f0922032c01e879b014e0cca0edcb5d169e032c3d28ad90b2a16f423880d30f9e1b643cf81db03ae1bb2069cb4f0922032c05380d3061a076c398441b8836167c35c43318b0a00f4198849509ce209c5e7893e8b5b2d343448b5687271c1424a873116b216bc1c9455b8d122d321c8c685169e1e9402b88990852084c441829303121c844ea82350dd228d20c5c18b071b1e94390809685df1c741778779071a26fc4f289e310710e365a683770bc62d5a1bbc7a516322b64405836b13c620e2177cb19169a0ddc177839116b6101c7778cfd0c5a2d3436a83890f1a2d3c0968d131b0a14344c581b503ee3f1c386863f1e563c0c7ce828d1b320bdc35382f91c220e32177c7bb12d20bba1c8cb190f4a2b64405836b13c620e21bbcb4d00ae062c3bf837716b60e444b48b53084604d41f28b59046621ec16a86ce87230a345a68cfd0c5a1b541c4878d169e04b46898d850a1a262c386863f036a07dc6cc82f70d4e0be41bb8b5b080e3bbc7e38f2b1e063e74708838d83ee361467e8b4d07b219241f886770c861a2474d437783161c842d642ef96b204d45a9428d80be066438e8b5f163225dc4908923041a1cbc5ab87a513522d6c1c28b4e828f2d7416084ad0c761aba099c8ef13a6190a02fc133169a017c38e813480bf1c745af8b1d051a2d7436e8b590b6a0bbc5ad8133169a015c5a78423053a0f942d9892312422c744e38b4d1516221c10688b514c229143f289c715161ed45ab87a512621d440a38a130ab61b041c8805e851b2d64099805702f20a343bb838c861f05e4146805706ee2d3a146cb5f12ee2484491828d0eee0982099c5fb02662d4c5a78b4d061e1f5e5218b5f163a1f5c5ae83ff16ae0bac24c8ad70f4a25dc47889cd1242248c5ad8935041a250439780a7033e27a40ba8954861f04cc5a98b5f163a1f5c5ae85a7169e0bbc3908b5b11aa2314521849916be2c743eb8b5d15ae1e944bb89cd0d06248449a8855144a08343ad8255061e28d23eec0c714d104e65af87a5027104ce099897d12ed1bf637e80fe8faf2d7c57c85b48e2f3a941c28e9a85df2d7c3d289cd134104ce7588cfd0c5a2d3436a83890f1a2674708826b169e04b46898b5f163a2d4c0fb86ff0452171c1cd864914863c0c7958b5915ae015c4bb8979097623c444386831242248c5ae863b16b63bbc3ad820d0266101c1f88d990ca61f5c34e853b11de3c3c79188a5060a2d6c2038f031d6233f43168b4d0daa0e243c6899d04d6171c77788ef1e1e3c8c4528f7d16ba07dc5af8b1d0f4a3f1c25683c90cc60a2c6c288070f7d0a2e5ad84071dde3c0c5a68b4f025a344c5a98de519fa229c3018ea705de243443f871705151f5e5ad8b4f070a2d5a3e1cb5b1dde101c4ae47bf969e1de40668731067203fc10988828f1f00f424a82d104e50da658c83688f0711a45ac40ef81de2d3a199c333140d1da65ab803d08ee0b443408bd1131d1d1e16281aa8d3f2a2c34f4745870a3a6a39cc4990fd51c5e30e860d070a184237fc7491b32141208cc119169d1b863048ef68d8736844f54139963204e2360c5af0b42174235fcb4f053a1bfa35bc1f70e911a9e3538557136507b60f681b08d4f1d244e242b5914e0ad234ec875105910ee040875486132a2c21d8a6080c31de45398b1914b1010e030804306111a6e3bc8a048d331c14143466f8b8e1292321cea50455011602281b08bfb1d2442342b5856a1aaa2fccb5d0c6a2692084c10916bd00ce58c890f006517a636c87ce8457268c11545e79c22124a2dbc3410b6d170e5438a6714b116d65af89c7132115565af89910582248c33843ff96b20bac24c8a2a8407080c5ad409f969e027c09283fe8a8f2944437451196a6005442944038032005c5a783390196100a03bca8b00ed047e438811e89f71ab44b8856314a912be3568547090213721c9c58509020e4c5ab407780ee2d7201ac4a7006912a64878ac6894b23bc39c890a892710dc4a3448f9ba227da22aca0f01fd068e0d18b5088830f942488926881b1ab4256871687fb15547818f0a87bb15e424a43bb96ba166c29f437b8582122c31d85d286e31dfc52b436d9d4a21321a6c28f02c615e41a1c19910ad009e05e802703610cbe4f989f50ba90c365a784910c850c2e753851085af11dc3a242a7874e2512151c20b0bf102fe05f8a10853f1a745af411f906619ba06fcb4d01a2037a013c6bf004e047a141c5e7050617a2134c1990afe1a6a0d9c4a503662d5c1bd8b5881af035c4a4886c844f1514113865084632d443ff80cd0f5e2d4c3dc87b7041e2c6438e8b4f06e61b0c5ac84af16b908ae477890b044f263475d421b8f061dea108cb4f092620920ffc4d116b9008e02d802282471c4406687dd16990406046865c81bf19f40d540778b5e2d4414e817900922332035c8970bf9017e5ab8585109101465a6846b091d00ee5a781270b8500d625684fa8057197c159820f0d85003e5a980ab0d862eec3c7400d96aa00ec5af805f16ba0e845ad8b190dc20ee41da800d044e003c10d400d801a0e845ad805f16ba07fc028820f16be2c6437083bb0d6e2d4c3db87b907720ed402a849900d60c3401a81ab0ed205cc1fb869904d21efc19788af10a20dc4169802a80d72d7c58c83a116b6) (q (ReplayFast.packedGroup 6 0x1ab45a78b4d00ae243c5ad80610b5e1efc30b8a3880c32d7444c80610bc62d5a04bc0211242248c3888b4d169e2d7403788991632243c10a85e316ad01be68989b51b0a042c3c681f70042243c5ad84071242248c1068eef16ba2d3c44c8f2b16323e747818b4d19fa06d4096874913163f1c0378f6b079238441cd826b1b320f6432483f10ca622743bd8843114a3c8c78787450c8501be5a78b5b132a0e145ab4021804201bc38883331699008603789d7163200843dd8b590e222d3409a8b530bc90086066871100422d343c0819b0efe01bc4eb8b4f00ae2c6404b806f13ae2c642f2409796a604d4211829d09a2027c2d98b5907ca223c443887b13061c8420b82d5113608345ab8851007a09cc2e8406f8e222d745a7889900de1c8439183a316ae2d342f1837680df0fa40c4806f022e025c5a68b4f16b606540cd846b07422d743d28b1911321174250842112de1c8c39087cf04ea08d40438697045a0f4445e818f01dd025e3d28b4f16ba2d340378b5b022e0e840988491129a0e440378b5b080e3c0c5a78d851a262d34096810b19fa143402b87a516ba045c1d0813109222534342842902a226d43c6898b023237946f78b530aae26cc77781f71c221c5c1158f0f1e461c3431f82f90c920fc43298d99114e1e041e48b191f3a025c35586e706060c143908235132e3dac421877b1f8d063e16a895083172d7424a8481102616ac398411780de2d6c2038eef16ba0f2468989b51b0a042c3c68b4f169a04b467e850d131607dc7ce8f031e5638441cd826b022e12643908b591d621c8c11a8d9907b219242e383f10266194c7878f23114a11e40c58b19132d062e7b588430ef63f1a08bc06f16b6101c7818eef1a2626d46c2810b0f1a2d3c5a6812d19fa14344c581171c2209ac58c839b00ae108c114864907e2194c795871704563c3c79188a508f22d740cd889907923e743918721046a225c52b818b169a29140df418b9ed6210c3bd8fc682632d6c167875b0efa13e208bc06f16b63bbc0988d13136a3614085878d169e2d340968cfd0a1a262c386863f036a07dc24c8b5916ba366417b86a705f23ac4795840707923e747818e1107b219242e383f10266194c7878f23114a11e408b4131819a015c0378d13136a3614085878d169e2d340968cfd0a1a262c386863f084637946f78b530aae26cc17c8f2b16b6101c7778b5d079207dc7ce8f031b32180c2ae864907e2194c09881810a4e3f1c4bb8f6b113a1dec42188a51e463c3c47786430b8e3a6c12d8eb082632d6c2038f031dde344c4da8d8502161e345a78b4d025a33f4286898b084637946f78b530aae26cc386863f05f207dc6cc86030aba19241f886530d4a3cac58c8f9d1c22181c38b822b1e1e3c8c04b86ab0dce04c47e341179f8e25dc10d40978d0a2d342c2803d037501be5a6806f169e124402b80cb0d4a076c5ae87a515b216f42ca847103160e42037cb5d0f4a2b642de859508e22d345a780571632226404b83e5087a0334415872116ae1c8c11a806f03361ba4398833909821bf204bc057012e033401b4097969a015c04b80cd0d49025e5a68b5d0f4a2b642de859508e20e443c08721012d01be5a6803d0b0a2d3c244849d087a2d7436d897303e20a6407f86cd11b6074c0e64037969a108c5a98b5d0f4a2b642de8595169e1a9401b82130076045c25380a70bd100de5da819b16ba22643d28ad90b7a16542388b4d163214c415b87230e420a4c401823510421ba452b822d15d62bd43988191067a0ce40d88b6b130600dc3f4806f1296063c19d85d883130fa401041839bfa09b46fd4181803e007406b416b82d605fc0d941558302060c0d940d3802a005c06b402185de2d341998b4d05de2d3c065805709221a9408c8b5316321e941468b5d01a6201c3bc8a07014e03f43cf803b032e00845ae8b190f4a2b642ca85bd08e2119c0d882eb0e622d642d7888703122324390823480432d6c1d0846b0eb222641748021013206c43df85af00c21f045ab81551275065e5a780cb00ae04645a9880701fa00ec5ae879f0ef212443d28b19140e029c3528197100e03f401d80570f4a2c645ae86a515b216542de847108ce06c4175816f16b2221c13088c913ca278c41c419796b60e84235875911320ba40d8816f04c201841e5848316ae12040aa83b081a72d7402b8b4d05de04645a98b4f0922032c58c87a5042e065c0ca829703b62d6c15c846b0eb2106c5ae8b1901a61e544f289e31071034e02b8b4d0f4a2c640cd819503b62d6c1868b5716ba2d3c08c8b5308d6065c14b84910196034c3568099073e00ac2c480a70b9a0df452d8ad3140e03bc17582d5100600fc4b78b5907ea171210bccfd169a18b436a83891b0a06d40fb805705de04646f28b530aae1e344808b4f025a344c2868def0d4e3e74146821716ba2d341778b4f0196015c24886a516321e9456c85950b7a11c40c583930e0e0ce422a4217969e12445a680cb16b60e843ac84071dde015c08c8de519fa18b436a83890f1a2404386863f05f204b46898d850a1a37bc0fb8b5d0d4a2d4c7818f6b1b32180c2ae864907e2194c2d683311d363a943218f0f1e460bc470888a70d56243418182171f8d0cce4eb805702322d4c58c85e482ab05543cd42e996b60e8420d40fd842610b2069cb5d169e) (ReplayFast.packedGroup 6 0x8c5ae8b4f11322d3401b88350e420e8c2f18b568193032458c89d70e3a2d3c02a81170bc903264b08b4c80d72d7425986ea806f2b643d2883510161c8411a40238e222d4c011803712fa25a201bcd850fa233f416e878d133a384413589b11e562d4c58c802300662d6c2038eef169a07dc0a88de51f3a3c0c3b48d990a021d24114864907e2194c38e8b4f1a2604b438b88a704563c3c79188a5060a03245a980230e3a384401b81bb12d100de5a98b19004600cc5ad84071e063bbc6c287d119fa0b743c6899d04d626c40fb89d7169a05443b48d990a021d24114864907e2194c75985c7094a3c3c7918f2b114a0c1417585a70f4a2be447c88f70fe637945a78d1300aa0ffc24c812d129a3a6c453860b0dce21fc1f781450c3a183407580d302aa05ac51a86cb03360a0c3ef803700d505167ce8fc7060103267bd80c913ae2c640dd85e481933acc30586e710fe0fbc7c2866907ce187430683851d3603ac069816b080a3e5428781d903be09942768f911f023dbc7b580c90eae1e043ef4037815a1424205402391ea063c5ad84071e0636143e88cfd05ba38444d881bf0f1a267413582a11dde0fc432980371d662d745a681f702a22d4c58c8b4f036a12841ff87491d3608a44ac8ea5094a3aec7878f231f8e2d3c065805516b612345ae8f9d1e060f24011863b0c62188c25d8f6b05e21dec42183030dce117404082b9072a05140a44037839a23d45ae81bf1d6636143e88cfd05ba1e344ce8e1104d60ffc74d895902a20bac02a85a709320d9c5a6812d13620a8479581f716a63c0c68986ff04523a9411381c5093201545ae82eb0b4e2d343d28ad9121e03342ca85bd006e1a9431e87310a3e11c437b8523115600ec1c1829911d507165ad8eef080e12943298f0f1e46229418281c4839b23d45a741c596ba0f247ce8fc70fae086a0e1c683056506fe0df88f5169d06fe47a8b5302a22d340e181bf031e3bbc7e3812d080e2d741e48d850fa233f416e878d133a384413589b103ee379458c8f9d1e06344c01186ff0c7608a425d86490e2e3dac1f8822b0ca63c3c79182f10ef6210c18186e7038a1ab46cc82b4838b1e9458c897d0d7506fe5a6815103861da42038b5d079236143e88cfd05ba1e344ce8e1104d626c40fb8f9d1e063cac47a81bf169e06d477787490452192438b83f10456194c7878f23114a0c147e3877b10863dac4bb8a310d39070e5ad818e8047015424680cb0d4a00341528b5d05d6169c463837d02de05d437284390d620a1c01188a909ca1e7c23184db03ae07120dfc90f110e20ac39087231196234c11a85cf10a905465a9815116b225a40ddc9d716321eec0a5877f072d0096024802501fd06ce5ae83c91ed63ac45ac8f9d0365054618c8150836719242e3813307e20d2a0c8cb5d07922c647ce8fc7132e086a0a8c8f516a6155c6f28cfd0c5a1c343208b4d1efa2d747588b5916323e747818b4f1a261b5409689eb0f1a26740a88b571d3614ec323864d031e2d6c777840707e2194c0c8815116b22d5c58c877914e619fc22389e5107106466c2819103ee066c2868e110d3a09ac1148f6b12b23a9409983c91d763c3c0408f230dce0bc4181866310863e147ca850f03b2077c13284ed0e6a3dbc17d860d0c2236644534191831e2d6c2038f031d622d4c2ab8de519fa18b43868641169a1b5468989eb0f1a26740a88e9b0c8e2d645ab853b0c9a3bbc1f88653169e04b46c2850d1bde26cc4ac88ef1e1e3c8c70882291d4a3aec04086e706060c140fb8f7d16ba2c647ce83c90cc606447b588431f0a3e5428781d903be099427687351ede0bec30686111b32229a0cbc7a516322b5c4e6838105da24d427884148323063c5ad8b5902a22d5c5a68b4f0322032c2488347074221d45ae87a516322b5c4e689350eb60a3c0374191831e2d6c2038f031d622d4c2ab8de519fa18b43868641169a1b5468989eb0f1a26740a88e9b0c8e2d645ab853b0c9a3bbc1f88653169e04b46c2850d1bde26cc4ac88ef1e1e3c8c79588a5060a07dc7be8b5d0792198c5ad84071dde2d645ab853b1d363ac46f28b5316323e747818e1104523a9475d80810dce21fc1f78f850626187430686111b32229a0c7c723071904867538ebb024105465a685e3169a2d3c0a880cb09220d1c5ac8b530ab6201c07e803b0ef22b645ae87a5110e243c41a87210b7a165411a84710dd21cc40d84151969a178c5ac888716a61e9458c8ad9121e140c0a886891699054641a8721046a05442544189900627ea0a8cb19100e1de426f85c3085a205c1de41318742124449f40ef96b600f40e1406196ba0b8c29385ca80431c7402b802100c203bc08b8711169903be38880ee822f1de44eb88bf169e1e9458c890f12461eec2678b5b16b22d5c24c813516a6025c57c8205057a22dc46488f705a208ec1f5882881df00844be8b4d00c22c640108921124608343dd8b59026a2d4c2ab8d131b0a042c0fb81b50e9237946f78b4f025a33f44878b5b0ed23664301855d1e561cbc7b584071e063acc77789b50f1a262c4d985c70e1a18fc17c82a107e2194c44e8f9d1c22229c3968fc6812f2d4c57c8921124608344eb87a504261f942e0877480df273458c894f146a0e043af8b57090218ba030c06112fa0082030c7a500421c440378807012e))) (q (ReplayFast.packedGroup 6 0x21341138061016e2d3c0968f2b16ae00c47be80b11e063dac1e4889d012e2d6c77784070c860c647878cfd1e4622947e384c910fe1b9c4b18d99114d025e0108013016212b405b8b5700622d7c3d28ad9121e1f8c06685bd07ca0d1c2388a02802717ec04b8b5b074202dc235803301622d3c35a801316be2b5c05b802103321e942a789cd122e24d4098849f10cd004e01080b716b60e8423586b5064e032c194819907ba0c644968159002501660d882e300b1025e47a802101622d3c05b8b5f0f4a00c456c849101960d1c4878096806717ec01940db814e2502019c0330d1202da04bc19907ba12b42de872906f61bdc109890713a900ce0198b5b080e3c0c70881f71b0a344c085886516be1e94064874904521f443c6899d04d63a6c77786431e1e3c8c4d887431d4a268c1138061016200c45a780971e56229418280210ace02dc18a855f0a9a3f1c7be819907921084331831901b62b5c4e68935038636643ad828b12e6015424c87dd0309036e43280b700660c6467e80b107922d6c2038f031c2207dc6c28d13021603243a482290fa21e344ce826b1d363bbc3218f0f1e4626c43a18ea51346089c0308031169e2d5c04b8f2b114a0c140968fc71efa2d4c6f28f6b099221fc37389631b32229a04bcb5b08b2114c4a68449016e00842b383150a9a06642cd83dd08420fa4009817502b21f8429f401396b606ac0438013024e1af2019cb5f0f4a21942518362806317ec0188b5f16a600cc04b896880631c745af8b190f4a2d4c57c80db13ae23e45ab803112d1036e5af803316a502c62fd8b5f16a62d7405b80b1163a04fa04bcb5f117e02dc5ad8477004215fc0cc8b1d16a62be43d289d7012e0c641ee82d111ee103c32e80ef01b60522058cb5f16322d4c5af8b5d016220d427740b196a62d7c5ae80b1117e25a2058c14516a62d5c5ae89690063008405b81990af22d3c5a98b5f0f4a25e44eb803110fa1fb404b861b03121fcc4b980cd025624bc07f888300ae206c058414596a62d7c0198b5c827f2be43d288b30bc504ae5a98af90f4a1fe43fb87210e460f041a083970b8204aa099c1190c0d02ee26480bb1ef9046639e88e082033a940e840bb90e602ea06fcb4f03ca13a415e40bb8e4202ea064cd131b3226f2062cea510fe074437340c1893a216a007ca15001d02ee3bc8a73061102de3888b4c81632d644398b5f06b204ac569845080c33c0c32c86531e1e101c7768642806f007400d8015169a032c30040239d622d642e3813280432d7c01180210e3a03341b9402196b200dc42f8020808301045ac40218e220082020c3510175008601b87a50042008c5a6806116b62d6458c82771516275c3dd8887029606ec447877f03361c740208975169e02ac03780b1112a28ca058cb5700f211dc168810080f32d5c23b878e80df0d5419b83e506bd018601b89d7143500de38e8b5900de1de458c80b1063a01845ac888700de03343bc802300422c645a680790b5e0774241803680f32d640648b4d00460334443802100f21ab450d85e281632d5c539867f0c2a279441c4079969a11dc5a7829d0156047401d8b5d0c6a05e4363851d0e6200dc253835d009e188445c80c5011a127406f80c080c30c745ae806f16b2146401180c9110e1de403086e913ca278c41c4061969a11dc5a7829d01561e9440380cd023a1de45ae863502f22c640f0804f00c2037c03c86ad17ca1ac450d85cb010e1cda03cc49d169a11dc36385150ae20f8c31080c5011a0302030cb4f053a2d740bc81e90c6a0184055896711720ce42b880b1016e1ab42578079028a16ea060c0c107b5037e5ae83a7054e0fcc358862480df1c440118b4f01560a740648b5d0c6a2d340a888bf0eb605c417084910232032c479871f12f617cc208882f083a037c5a68b4f01960a740cd83450b4a164c28387a9053204fc037847e81bf062c28384f1032a037a0c5cb19031505c60a88921124608345ac88871e56063c7778d13136a3614085878d03ee06d43a4898b19fa2d34064840700462c647818d991c220e6c43c826b092605c40648385169d05c65ab899503663f1a0aac49d0ecd05465a680c900462d7431a81510742099c38f415182a22d5c58c8b5910ea05c44ca8f6b0192101c781818f1dde3ac468989b50e1a3614085878d0c7e07dc0da874913163a6c323853b0c9a0fc43298cfd169a008c0108f2b113a055468989b502161e343a4898b1d6206444528d991e4621e478786a70b9105560668b4d169e02ac14e8a77006e05540c5c18b03ba1cc20b8c15116ae2d340118b4f01560a740648b5d0c6a2d640cd81710742124420180cb11e61c7c45c85f309e2065c20e85a50b26141c23f85830f5105c65ac815116ae21d429d8e9b031e032475884071e063bbc68989b50e1a3614085878d0c7e07dc0da87491316191c32683f10ca62d3467e8d9910f21a9c4ac88ef1e1e3c8c79588a5060a066c0118b19032203345a7829d01562d3408e8b5d0c6a05e453b86c702aa1254278817103250646356819082e3160c2d2826e82ab2d345a783390292227c5c7864a82a303241c28b4e82932d345a7803b01cd05163e5842c822f221c28140c996b6063a01bcb4f053a00ec53b80ab16ba18d45ac809f12a606c40b88731049a13aa011cb5302a2008c064871d12c2) (q (ReplayFast.packedGroup 6 0x334119891301ee021c02f808d12322bec48189e313ca20e2046cb53053a10a202fcb1d00be1f3c3d380011419010e004891916b2269c58e888716b62d7401b84a70086004c5ad8b590012269c48c8233019a185c5ae80090f4a2d6404f85af163a1c0424088610e4223a2021cb57011a1c8c021409f963a24644d38887006e027c48c8b1d16ba066c39180430d2e225c380409f96ba129c04f8168806f006c00e8037095505a61d4801f1469027e2ef861916a618ec299405f8f9e06b40d38a3a80632d7c1958b5f0f4a002401884d480871c8411a403196be1e9440383a502d2084c02f813516ba2d640218b5f00622d5c5ac8b5d0ef2221c37481790012246458e87a516b61a5c1688be5126618ec2e583fb1211017e5af800912322c740b48b530f2d010e5af8779110e1ba458e803116ae004c2c28179001224643d28b5b0d2e03341688477169e13fc021804900bd010e04f81e300860bf20b3c919163a1c8427e4031806204d45a98b5f00122bec3d28169126500c60048b5f12322c7441a80310e4213f2018cb5916be05ac5a78b5b02ce2d7458e80091232269c06687110466004c3d2840d02d21a5c2bc80310e0105ae5a98b5f00121e9457d893302d320d4390823482cf2d7c58e877914e626fc22389e5107105660fb888482a33c2c0b58628805b07dc016414f8cce05241e48f7a828f3dbc0a3414b8c3e3e4a0a4c8430cc9051e4218f86828b3c4479241439e1e196209fcf0f1e4904e631c864082571c3431f400b801618fa091cfc70c4d04767e3862a821b3f1c2264101963a2d7a02cc05916b903be24581468043111401040df8b6e2d7a064c5b905fd031638e81228177059c0b440b791062d52058c25716a502a61738b5c812f15f414840238cde008a038c2dd0a19017e5af87a500e22bec02f407196b60b445af87a50f4e017c04685850c76129c5368071079d02365af87a505e61614295405f91f2017a03acb5b0d5a1ac43d383af14b501be25784f480bf2d6c16887a70b0a01d41c7404196ba169c34c402d805a0702019cb571d360402018c199053a0eb2010c1e703ca05ec1098538802704e4004c02100be12b4010805f0b36010400986350e3a2d3c004803302f21abc41e8a79016e1cc4363833900de2d7c58e890f006101be0668b5b169e02ac2e9811d12ce107c04683f300de0f32020c05f004212b438e801300be18d40bc80330d8e00842cd87310d5e02dc5a78339008202dc010805f0b3600cc398801302f218d43578b4f067220f41f980cd12cd0106020801314f200cc02f8635004202dc0668b4f01562d6c2e9811d02861c4c20f808d00df11ec138404196be2c74487803080671c745af8b1d00661e940378b4f00be226405b8021002604d45ac80ab053a2d7c58e81990066271c56b86350b361e940e185b5061e282c020868b13b501be5ad85f6806702dc03785e30e3a2d7c019801316ae02dc09a822f16b101be5af87a50a5100ce5af8b190e3a01bc5ad8021016e004c0198b4e80df2d7c56c87a5121e122a02fc71d00be02dc5af87a516ba14a42f1405f96be017c00980b7026a2d645ae822f16ad017e5ae80a916be1e9458e805f16b617da02fcb5d16be02a44e387a515ae2c740e18013111600840cc80b7026a2d645a780ab0af202c423b80970e26017c5af8b1d002602dc09a8b5d01521b7449089230d3e2d6202fc6810f1e224c545831900be01ba058cb5d16be02a458e8013016e04d45ac8b57067e1b74491869e81532d740548021016e004c0198b4e81532d6c04bcb5f0f4a14a2019c199090a053c04882c90b7e0a9c42284b480272d7c009832b16be2d4c0098b1d0f4a20d40198ad7012e1552019cb53002602dc0198b5b16be2c7401080b10b3612b405d857701522c7409f40a98e6202a205dc0b107923dac7088d13136a02dc5a7803316b636646d089eb0f1a26741358b5f163a0e642038eef1e062d5c74d874307e2194c0648f7d1f8e02ec24c849100c23cac3888f0f113a33f4791873d0d6e229411480c4817702c405d80210b3612b4064873116be02dc58e8b5300261e9441a8807019a1c841a380df0c3603f411a803b0d7628e40d840c5818a132206fc235126902ee0198b5b080e3c0c7778b5f016e2d3c58e80130732384468989b51b3236844f5878d133a09ac74d874307e2194c5ab80b107923dac41a8fc701be12642488b5900c23cac3888f0f113a33f4791873d0d6e229411480c50175037e064802116be02dc5a98013100e03341a380fd0ba503260098b5f106a2d4c27740a985a220d423b8807019a03f4390803b046a0d7453683d705ae197a04bc8070f4a0e944e689770f921d32030ce9b16ae2d64758853b0b9100ce5af8b1916be243c018c9b904bd004e5af8b19016e1a2438e8fc7012e2d6c2038f031c2207dc6c28d1302162d7c3d2801301921d2411487d10f1a262c1358e9b1dde190c7878f2316a6155c6f2870d0c820bd43248ea5109a089c0308f2b114a0c140778ad7016e2d3c096803300623df401081990162166c4e68711126a070c67e875b1b32245c45386ab0dce21fc1f78f850cd202a430e860d0c220bac24c805512821d2c06f828f021a253a077ce9b1c2207dc6c28d130216004c064874904521f443c6898b04d62d4c2ab8de50e1a190417a86491d4a) (ReplayFast.packedGroup 6 0x2d4457d80cb004a07545ae863b08d602444b0802f038204c2017c0ef00761c9c14980fc804b23d457c80ef16a22d742cd8afb004a15a42af80950c762d5423883390ef200bc3278bd910ca030424880cb15ea2bac01b806b0ba601640e7846501fa1e4c48e852f113225bc01f8039077d00be5a88af916ba166c2b4855f012a219407780cb0c760ee41da843f08e204bc57c80ef0672032c5a88b5d0b3630540b382630a5e0a4c07a81b1005e05d43fa412f806e06c41da83b9092203bc0658b5d0b36049c017889f02ea0fe428a406b81de11c419c849101962d7401b889f025e016405386d900d611d2012cb51004a2be43468b5c804b2d6c5aa8af515d63054449831716ae0aa401288190e320e9440287150e661cec1fa8219150e247427085d7027a24944948536804b2be407780cb16a200dc5aa8b5d018212442cd863b16321de42b0856b012a1bdc012812700921e4c14d80c70cea05d43fa851d08de1e2a0d0cb5116ba166c2628175034226da079c0f30fb6167207ac08b024a03d2112c61705a208942d4422d8af21daa07bcb5d0b2e12b407780f7069e203c20940f796ba12b4077834f01ee1d3c24d422b8c2e1a820edc9fd16a902de4b88994816b2d5405b82930d25011605a80448047008c4c688ee822310ec08881da83f722940da811a83bf0b6443281de82371cac781811a837b033438880f6801300245a8417f842e0444314410d8e5606d4314807585e2061409f4013821a07ec03a801282a327bc321889d0dae052208dc15102fe046a0a4c8a5027f2d747be83c90291046e7818eed16b61b5c09f811b0379054677686430e563bb45ad86d7027e05442434229934e21cc4c489051305081605087ab129906ee5ae84ad09320bac2cc8911037625020f9cb5d0b3214d20a7cf03080e15ca0a2c99f07fa051206ac4e3068100be01780d482973ac42e3814e823b07cc333811d0296077a03ac0750e05052e08682051f22052c03ac0751ed5002e155800a834f37940d342278bfa08562498214843738442f3821593b215920f0c18101a60a120eec8a50dae04fc0438214829f3ac45ac81e103ca274c39541479d622d6412481dc8063086c0a38f7b029e0f24018421b8802199c09181df021a07ec4348012842f0c2c370414992be052401840339d6200ca018c12303f600c210ac30b0dc23c2a040c72b010216c20eec43b13a6076a0e9c1d313a607620a6c40703b901ce2fe8078800f0aec0398ea7000d02b65af814d01590566316815916a108465a889b50d8504767cb811c80273e5c00942059f2e14820fdcf95002507ce7b88f8083e33a9c4d141239f3a048a0a1c545028507ae328814283d30fc40a141e58a8a194a0f0c6510ca50776328865680e301c44c541db8c121d520ecc6091df1074e0408ef88097012c5ac41ad83a606b20ebc985169d059e0b38b54813f027c5af41d58e3a2d520e9c02d0fdd074614e8709169d07363888b4c838b15fc261845e805b00b45a841c18036005c5ae816f077506fe13481b0812b2d445ae816f016a0252012cb4f004a2d420d3cb511b32069a0ddc0a1050d020e19280830b7106d678184070dad020e0418954836721dc68941ad83ee123a0d3c1f713b9065e78187c2832b2d7c2c48c35058106460388dee831f0e9c309418b96ba0bac2d385ca831327441b841859e06101c11b41838f02220452b4171880e267a0b5c43516b105a600a8b53003a1aa45d789e68183166c32a86310181059e40c875c80a72d642d38053064609f20a9c5770069050656881fa82432a1434d411b9e16034c31440ef969a1c445aa40ad82a61ecc1e0409f9596256a046c8ef094a06040698285128d012e175894d0e82012c4134003880e000c5ad40879ba210c421589ff0007060c3d6800280f326cc4f882be806700cc77b40778c76135a027cf95009d01d61e4888c80bf2294040895f1dee3e547858943009f0524330400980122d52021ceed00c101062808915137900de5a78491068d00ce0908032806304340ef40139f3a143a004c01300122c7c4828a1b16be278c1b5883880432d3c06582108027004c0048b5f09c6059a009c71d16ba00245a780130d5a2d7c58c89190f2e2d4c2348b5d0012004c5af89190d5a2c643cb8b5302f22d3c5ac888700821c4400986ad16ba2d644438009134e2d7c48c8b190f2e2d4c0bc8b4f053a1e940188b5b006e010c2d785a50dd21d7c27d877f090212540d8805f16b60b3c5af8919073e01d4027869103d6117422b82b90041017e1ce88390282213c44d80790ba1010e5ad8b4f16ba004c5af8b19001224645ac89a70d5a08cc3cb8b5302f20a7449e863b17ca172c466804f0d62021c2a4806707da0f32020c29d03e6012403b84fb03d50086219883680270fa40668b5b00262d3c020886716ba169c5af894b052612645a7812703e6015458e8009104a227c08d8b53015a25c457d8020808303340098b4f00aa2d7c3d2800912322c743918721046a24cc3cb863b16a60974020401396be1e940048b4f00262d745ad8b59008602341f4805e808700245ad8b5f0f4a2d3c5ae801300860c6402f404396be2d3c3888042811b2d3c58e80091232269c00980cd16b608cc3d2871103aa15e42cd80090e02039c30d85df144603ba02fcb590092049c0f98919134e)))) (q (q (ReplayFast.packedGroup 6 0xbac2468053081601bc0778c15001201cc031806501de0a3c121876d16b6186c405407396ba2d64463817502de169c24682eb00e61b941b7405380062be431d8b5116b22d740298a19118d01ce5ae8b5905d6014c21c406f96aa278c4f2883880d72d740b785a700aa062c05e81e280b3007c00d81f904f1004e20086670246004c0ef404596b611dc16580dd11da070a011cf6b12b23c0c011404196b611ac32e403996ae298405d818d11621752017cb5d0b36131440e4025937a01ca011c72b087607ac44e81fb027d00361b6802303d222740ee813e8007384457c80ef16a200246e88d990556009411087b104d61e640fb828f1b0a2d5457d8f031efa305431d8b1d00060034795802f16b63bbc2038887139a17ec5a78d13137a089c32489ef00822d5c74d8a6b0c8606d44528305019a1c44390894f0562085c0a78401023a065c308803903121ff446e88cf0ee501060778b51004a1a2201ccb5d122e0d7407782eb0932067c420820500dd00be0018b55163a30544d4400d80062d5458e8c151352000c5aa8b1d15f203bc5a88025051e2bec5ae863b16b6024423583a10072032c24880fb0eb62534098891702ba22644e6800d12e200bc1b4403993922d3a017c481148a1a1a006c0ef16a20a3c5ae8a35103e1d7a001cb55163a384457c80ef16a200246e88d990556009411087b104d61e641478afb1e0618ec7b5868916ae3a6c29d8743005e01045ae802f01de00246e882ab0f321ec413586891d361d0c5ab853b1ed62c740fb828f1b0a3c0c38e8b4f1a26032c24889bd006e089c1b680390006101c048846b074229c40f280fb0eb624fc6f2828502de150c4638607028e273c18581b503b201d2001c0ef0e3a2d3c68989bd025a2d7474d8b1d03ee00246e88f031dda190c0f480031dda190c78186d7028a046c10b8eb1010e00343ec8de480070bc409f80030e3a07dc38882b08007085c78585130d46183400186110e2200343ec8cfd0f4101065ad8eef080e024423583a114e2185c4f7808f1bca1ae43648a03008203bc2358091051e2d7406580fb02620a140b78947118e190c758810c80831c745a7403981de058c1478b5d0d1e12b42bc83430ded00be07780091ba20aac3cc87b104d61a2474d874316ae14ec7b58b1d03ee36147818b5d1e560104113836d005e1c4448789270e3a0f945a782b1019a0c2c1a3843b0286227401c8eed042e0514452813f095a11c450140399ed603bc1478b5d129e06d41158148805f03bc004816316ba0f240fb828f1ba23c0c7be8b5b1dde101c0488a710c8627bc6f281b5113a150c452813f12be12b42bc8343009e11c414287030c0e085c0a7402596aa009458e81d5169e2be45a88b5d113200e4777890f0a0600bc54384a30d3500e657c8b5116aa009458e81d5169e2d7444c8039121e140c0178a8709461a6a01cc03915f203bc5a880091ba238446cc82ab16aa009458e80590f321ec41358c1503aa2d3c096896119fa344c39e81ad0c922bec78181e91e563df45ae863b16b602440da88a5060a02540608b570a7603f457c8c1515f600947958b55163a07544b0803916b606d445280ef16a200246e88e111b320aac02c87990f6209ac5a7812d19fa344c39e81ad0c923c0c0f4830501822d5c539853b012a2d7444c8f7d15ea2bac4e68695150e01145ad8b4f025a0024689873d035a2c746e887a3024a02840518de50232181c10b814f080204740cb8611019a21aa022c06b15f62be45ae8b5116aa2c740ea8b4f1132273434a85190ef229cc2d5863b05d6126402a88cf12821c843918773014e06bc0dc83c7019205ec47e842f0316255406685630a2e0112035ceb10e5618a40a78401023a065c075806b074a2014408891d130e1e4421340fd9ed60f2409f895f009e1c0c0a782170c5201ac39583a51d620a4c06687c5037503062f180ee812b03bc2f18e9a80df0684153403981de07545a7812d12c233f45a880091c22344c6cc873d035a374415580590f6209ac01c8af916aa009458e81d5169e2d445ae8899121e140c0178a8709461a6a01ccb5b1dde190c1c28e9a805f2d543bc8b1d15ea2bac60a806e804b25844438b55004a1de458c85c301822be40778b51001237447088d99055601643cc87b104d607545a7812d19fa344c39e81ad0c922bec781802f1dda07a45ad80390a323dac57a8aeb182a025410b8f0b028a0bc409f86a3123601be48e81db077a15ec19e8140805f030457c80ef16a200246e88e111b320aac5aa8025163201643cc87b104d607545a7812d19fa344c39e81ad0c9200e43bc80cd15f600dc28c8f6b1e062d7431d8407012211ac1d086170eb606d401781b1094e05bc0b08095118e0c2c0a582f1027e06140e9861105a201bc11240c19c222be40778b51001237446cc82ab004a01643d8826b03aa2d3c0968cfd1a261cf40d6803906da033457d803716ba18ec0118eed012211ac1d0875b005e06c40b78095118e051a01cce9d1d3621d457c80ef08da2d540128b19019a2d4431d83c50dde16bc35689e513c61cc4238837f11a22d3c01b8339036200e4297409596aa1de460a8b19063a33f40ea80ef16a23664708806b0e461c8411a866b09b901ae0048dd10f961f1c6f28dfd026501660ac8211036633f2012c02503aa2d3a012caf901de) (q (ReplayFast.packedGroup 6 0x166c00481570042221c03380ef051e29ac03a88bb16be24643888093096e03c4017803916b501d60378b5d02f2166c004815700ce0084077828f08be15fc01c8b5b012211ac25f871101a20cd452e86e3036101ce5ab831f0afe11b401e81c50d0a0d240e580cf02ba03cc0e8807c80a301940b1876f0d1a186c5ad8b5d120a08f201cc905007100be147846b01a201443938335005e06c446c804d11c901be0108887163e019c077888900de0cb447f829480df0a3c0cc8b5700de0574411406f96ae0c7c0df406781de00243c4402181de1c745ac85a1169e008406580e500aa0a7412381ec80cb03bc004828f006a058c2bc834300d100d62bc80ef16aa0a3c0768019003a0c7c0328b5d095a055c2798527006a1a845ad82d501c60b0c30d860f1312270c38e849b04b2033c5a7841300ce110c03f81ab0e2203e2033c0ef16aa0c7c0328b5d0af213cc5ad8019003a00d416a84ad13861c745a780ed0a4e038c12c81570586033c4c4871101ed0196077831f16aa01bc0338b5f03461214032822f16b101be03780ef063e2d545af806b163a1b4c3db861716b6094c41c406f96b2123416f857902c60c842f688e716a101ae2bc8163020e1bc2033c0ef0cfa168a032c2a516a100e65aa897f16ae29ac4b7883f030e260439084cd00ca292c01c837916bd01965ab897f12de20fc0c389810e42133412a87ff0cf5018e5af89cd004901765a78d13025a00b2021cb5716b214ec7588e9b1e0625640f28143080e010a029cb1716bd013647181031121012e5648b5e805f00fc01e8540804b2d7c001857480472d7c49187b90b11007e5af87af0006243c58e8194802719c44918194800f001c5a8400b8166026c12040078f5e000c58e8009001603bc00385af0b4e2d744eb88f909ae15d44908923041a16442ed8b56800f0024005800700261de44df8b5701de2c743d7800311f2135c2ed401393c6279441c400780061ebc58e8009001603bc048828f02ba004c6e888f51a2626d41008d8502161ec40f78b4f025a04ac3d68055036e366440688cd137a066c109829d0bfa01e410d8e110f26379417c864919fa235c15887210e46001c5ab8e9b03e208d4088814d10fa02dc12787d313763dac0ec88c1017e05c414086fb05e217ac28589190fca06143b0813e8027002405986170481002600480ee801703bc04888f50c2e16845a7801f0036005c147815d033228dc120400396a2002c57c8b5d0006128447a8b4e801b0b54367400b962e03bc0048b5115f22d740018b59001618ec57d84ad03e6149c3b88b55001a01bc17580ef182a05d42dc8023014a07540098b5a804702145018551013a113c4e0401380262d3a005c023001500360118af915f6000c5ac863b16aa00340054023801203ba006cb5d05d6020c03280670e72102a005c00b15f62be40018b5916a217e46f28dd11b320aac7088b551ed6014c7958f0301de2d74006800b15f62be4001806f1c222d546e880530c761c745a88b5d16b2231c0ba816f1b320aac79582eb1d6603bc5a78d13025a12641ff80130422250474d80c90f621e6405087111b0a09ac40080d719fa07dc15d8022801b2d6c776871119fa1be40ac87b10d9209ac15081d5169e046439e83ff0aca3a6c006400b96a22bec037872516b6000c57c863b16b22d74175800b005e16e400988f5169d004e24c80da801701bc3928b5b11262be45ae8afb00062d641758eb301de305431d804b117e070c14f89ab1ba22d446cc804d16ae3a6c147800b1a2634442b6849913262504087810507a5002e012800b12b20a8457d806f00a61c945ad84071e063bbc4f7804d1d362d5c0018b5915f22d745a885a71b32305402588bf053e37444498f2b05d63acc7be863b00ba361411080b703ee2d5470887390e22250467e85010bfa0854046872b036a22941828013029e085c3148ec703c20d5c3038251034d01760378893009a2d5c3778b54809b2d440018af916ba0ffc0ea8b4e8097224c00180ef009601bc3928b5b11262be45ae8afb00062d6417580ef0c762d446cc80090b4e37440128d131a22126402a894106ce041408a828f00d624fc02d86d08097012c00582a080972bec037872516b6101c7818eef13de01bc3928b5b11262be45ae8afb00062d6417580ef0c762d442d388c702de02442f1861716ae1cbc535828f00ea01bc57c80ef11262d443928afb0bc62d5c1478a6b0e5e2d6c30b87f301222d7431d800316b2231c0b785a705d601346888499009617c42c0803f03922d52026caf901de04dc0018eb31d362564449806f16ae18cc53580530e5e1c945ad8b51001202445ac8b5d0b4e3bbc7958afb05d63df431d804d1b322d447778b5b11263cac1a9870b1d8e33f44778505036a22941828013029e18a439581ad0faa1bbc709404d92821d4c49b841503fa035c02e804d036a0d9c452838b060a004c039814f00c6163203acb4f0932012c2f88581007e07245aa400b9b3200246e882ab001608fc17c8e130f62230c1104025855608443d8826b1c26230c6c281f700490176077800916ba169c1758e9b051e25644778ec701a6035c1ab858b02de062c02e80b9017a092c0f38065013101ce6c287870c2e1602031cd99042237444de8129044e33f43888e1280a72d445aa863b15f22d7457d800316b2) (ReplayFast.packedGroup 6 0x227c24e8766806700e45aa871d004602240078b4e80630d3407740138006004c045402d8d92024a008c05301de2d6c048828f005a2d540118010805b2d4c0048a70804700fc0118838802300445aa897d0049004607780970022176c74d8b5b16aa021430b81631ed638441478091012a3bbc795887d019a1c7439187210e2201f45a78d130bba33f46c2812d0f8a26d4016878d025601c417a826b0e8600c45aa80ef16b6024414787210e46177401e808916a60024538403191fe225c1018285006203bc1478091001229c2018cb531bca000c0c88933128e3c0c321840713de1b5c0a8889d114a01e40188eb316a236640a7872b03ee229c019401196aa03bc147809516b629ac01a818310fa019404180cd0e3a1c8447f80870f0a2d3c419804d007a00443398a0900c622c45ae878316a502665a9800f053a07fa04bc68301de2d6c5aa8863010a1c8439180110bba000c34b8b5300121cfa04acb5516b61e145ab40939c22251a03dcb5b012201ec09d847b07a9023e0d481a503b502364e584088117000c1db406390c6018a044c003120500ae0158644806705fc0194005800a2d7a000c00116bd001e0038b5e8027004c5af400380062d7a022c04516bd021e1188b5e810b12f45af40838e5e2d7a03ec3a316bd01e62928b5e80eb28e45af4073881e2d7a037c7f116bd01a610c8b5e80cf094c5af40658ab22d7a02fc22f16bd01664d58b5e80af247c5af40518fca2d7a026c77316bd01061e38b5e807f278c5af403d92422d7a01dc92316bd00e64878b5e806f271c5af4035939a2d7a017cacf16bd00ae4f08b5e804727945af4005921e00060178001045e05aa000cb5702122d4c4eb84d9086e374458c809f006a00bc6f38e1101de3a74002863b15ee3c0c066871d0e22002c3918b4f1a2633f4795812d136a00b410087b10d9209ac4a38001005e02945a8400196b2221c4fc811702423dac48e802316a610dc6e88de70e3a2d3c0968d130e2233f401686c9128e3ac43958b59136a08043d8826b06da26bc3a180ab00163cac0668b1904261fec0588b511b3205ec0b68179063600ec08c884b1ef6181c0a58147113a1b5c452895f0056202c2bb820b0996168c00082c710720594183402b892e14440c0876301d6013c0e9896480470e9455483c300022d441078eb10e560db44d78743169e3c0c5a9831b053a00ac2f7803b02d218dc7bd884b01ae1d8c044814b08763bb408d889d00bd00160178005014a2d42002c0ef13ae136438e8b4f02122d4c017800b1632135c3db88390002033401188b7041e02bc122852d16b22a2c42885ff05a624ac1ba83e516a20c6c14e800f00760d1c31b86c50d7e17840d8808505460fdc1ef8057084a001419b40359632275c57884d7006a00bc0528b50806b2d643fd835a805f1c740848b5301de2c644eb881516b204d45a8401b8c2e1ef200bc01b002e0b1c0a940298e222d52010c03f07c100464508b5e80172d545a88b5f01de00241478199163a00e40058b530cfa1e7401b8b5b121e004430d804100522c740058b53007203bc33e879d006e2d6c48780110c3601040bb80210bde1c3c5a74021963a002c5a98021007203bc33e879d006e2d6c4878177005e1c3c38f4029806a00a40b185790da61e2434280010686072c1e1896d01b2038438d81d6802300dc5ad800b16a600e458e802f009a0024077867d0f3a004414781630af218dc2d183430bee0b6c01e404d801203bc0058b53051e066401a806502c615e45dd82410686022c0d8815f01b2038438e81d68083083c245403d841e01a201bc00b16a60024077828f012229c2005c0ef007a2d6c01781d5169e032c01b861700120a3c5ad809108d6032c07d8097033201041ea8103083a10641ae815d017e002c02c82410b1e28da01ec03d0e3a2d3a01ec8f501de032c4878b1d004a1ebc00182c10c3606542bc816303320a3c42b80370d422d7405689df107100e607783290e3a2d3a017c68308ae112c22c845b16be2c743e6802516a600bc38e84c6805f1a0c5af8b1d08b2115c3e6802516a60e845ad83b507720a5c3ce84cb02e600a40bb85870e1e2d3a010cb5f0e461c840108b53163a246411a8796804300bc0778163051e15e41a180350042082410586751776083c38887210e3a03343918b4f0a7a2d743468193089203d40d8402f80422d7c58e8919041e03bc2a9819516ba18ec0bc802f0042083c2a98b5d02f2166c5af8919163a065431d820b01de0a3c0cc80390042083c2a98b5d0b362d7c48c8b1d032a082410580ef0e22024c0288b5b08d603442658335115a17d4061861707a100e65ab870f08da00f45a780cb06520a741b288ad101100be5ac82a50152132a010c011004100a60778009051e00d40b185790c6e0d0c042896c80430084017886516be2464014803915ee019405782390f720352014c02f08b21124230886500ce00840778009051e2d742cd81790052013401a81630af21a141a186de80530a3c0cc8b57063e15fc01e86850692072c0ae81b100521112026cb5f12320a3c0498711096e1c9c0d8804d00a223644728a5c80a32d7c08f88390e421c8c3db865a807321640778b5f0aa6246427187b70f720f0c0ce8679055900be00480ef163e014403380ef051e06640378b5d02ae01cc0378b5d02f2))) (q (ReplayFast.packedGroup 5 0x2d3c24c8969019a01d425c401d80ca2d740028011002e2d640528b5b0e3a2d3c24c85a100aa0b9409380c713da25a4066872300c60c940234017800a00045ab801d00022d5c002805f002d007602f8b5c802f004c00b80390d060044001871d169e070403284ad00122d6c30b8091051e058c018857904820d741d4876500f609ec4a68473093a298a00bc10100460092001c0030622008c499401380261c745a74013800a0c440018101032a00ec01e86b300262d740468050802701940098b59003e2d6c5218311000604040ca868309322534003801105d6015430287410942224c2cd800500021c7430b856b0ac20334028896b037212c4020813d13d205ec16a80a703ce146c03980268027001418880030202065401d800116ae1c8c4b5801300d22a1c547800116ae0014017804b10e60c440018101032a00ec01e86b3011e0ecc1974005802200141888003020206540008723002625ac0328199045a27d4010400580ca0024147871d169e1c44066801716b6253c04880110332000c347857902c6185c26982890482071c002827f03ea1c1c19c80e700da055444f40178e421c8c080801f01be00cc5ae400580ca0404008806b00ea142a000c00116a60c440018101007e008c26b400180021c745a74001807e019401c800516ba1a240004005800a0c44007400580ca0404008801d000a0334014871d0e461c845a7831b008a00dc10584cb115a005c03280110e3a2d3c18d8005008a00dc16284ca802f2d6c2a580170aee0b1c19c804904460aba024c21d043e13da022c0650e3a2d3c00886830072014403f8b5b03721d1a01bc065006e00140bc871d169e0a742a38011003a12b4007871d169e1c8439180cd020200441e0883b0dea012407f40378c6a001601b80650d1200145ae40378bc6019200ec071008a00442cd8179003a00dc03286350d5e0164356847713422d6a038cb5d007e01940028688808b019401c893900e100de03281010bee00dc022405980ca040435789990d5a2684159861b00b20f3c08980e90b95007600e8019059a054a038c68300720372032c1cd16a9018e3798b5e807f178c077402d9ba22d4c6f38437005900d63bc803480232c7c008803f004600e45ae871d004a2d3c0078b50807f00440028b5101de00fc3448b56807f2d4400880ef007e04240338b5316b21c7409a40539e06212c36b403f8e4200fa026c163051e237c2a8403f841a2c7c43e836114aa00440848b510e3a033404c8b4e806b2d44019cb55001203bc147816300662d6c00880910c2e06642bc8031095a08ac12086f1051205f423e806d0a461c7406681bd169e) (q (ReplayFast.packedGroup 3 0x3ac45ae8f7b040214ec388844100ce26b467e87230e42031402b864700ba081c2b7864d0d9201dc7b589b301621d8c021806102da2274029884b114a257c0168081009d004e032800900062d4c04886170099001e0058010800b01940028b5d00022d5c0088019002a280c02f806500062d4c5ac871d0269001638e8003001e2d3a001c06500220c4400280130e3a2d3c001801716b21684052805509322d6c1728091003a0bac3028007024e016c06389e913da0e1c01a80b4800f01942568b59014a2d6c0038b4f09320d740c789e902b6006c0668346803b019400e8b5d002e2d640028011014a2d6c00386170e3a) (ReplayFast.packedGroup 2 0x2d545a8871d00ca2d3c002800316a600045ab8101002204d40078b5916ba21cc00583ab0e4608a4390802b0cda0034037400580ca00140018de7001237445a984370272000474d8b5702023c0c0038f2b00262d6c77680390e3a2d3c6898135053a003c05589b516b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008000000000040000800000000040020008000000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008000000000040000800000000040020008000000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008000000000040000800000000040020008000000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 87, 101, 114, 155, 174, 219, 235] 0x80008000000000040000800000000040020008000000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
