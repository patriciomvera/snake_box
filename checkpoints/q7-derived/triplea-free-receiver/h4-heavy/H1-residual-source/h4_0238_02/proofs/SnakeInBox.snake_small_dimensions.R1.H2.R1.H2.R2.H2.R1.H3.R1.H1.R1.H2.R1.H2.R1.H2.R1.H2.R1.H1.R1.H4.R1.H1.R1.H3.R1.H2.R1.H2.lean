import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x117e2826c)) (leaf 0x1d62b45582b)) (.fork (leaf 0xea1742a853) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0x720c414827) (leaf 0x1e234464851)) (.fork (leaf 0x14a23444885) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d69328a)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d21e438869) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d2394718a5)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x13d84a)) (leaf 0x1171b3)) (.fork (leaf 0x1be1842f81f) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a626c4b893) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1528f4)) (leaf 0x1d2344648c7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1181ed)) (.fork (leaf 0x1c62cc51883) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x13a8c4)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x1fe3ec778bf))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1962ac4788b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14b8e6)) (leaf 0x202304588a1)) (.fork (leaf 0xfe1c43782f) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a454869)) (.fork (leaf 0x1822844f89d) (leaf 0xf85e93d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x13a66d280)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1c61ac31823) (leaf 0x11221404805))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x116a2b)) (.fork (leaf 0x16e25c49817) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2b9)) (leaf 0x1ba3346588d)) (.fork (leaf 0x10117b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 29 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 28] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 44 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(start h 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x11e635270)) (leaf 0x15a2944682d)) (.fork (leaf 0xf21642b849) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35469895)) (.fork (leaf 0x13222442809) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1488e0)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21b43584d) (leaf 0xc216428849))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1ba2744681d) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x133e6027c)) (leaf 0x16e2cc53897)) (.fork (leaf 0xc21742c851) (leaf 0x70060))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3746685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1568fc)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1f21e43b859) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10714b) (leaf 0x1e23a458871)) (.fork (leaf 0x16a2b452825) (leaf 0x108609264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x12964b494)) (leaf 0x3603c0600b115c2b048030)) (.fork (leaf 0xc21742681d) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23644c859)) (.fork (leaf 0x10f18d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x16bed029c)) (leaf 0x1aa33462885)) (.fork (leaf 0x1e21c436831) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c230450891) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1438d6)) (leaf 0x1f22e45a839)) (.fork (leaf 0xde19c31827) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1c234450861)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021fc3c841) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe218428849) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622a444829) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 31 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 37 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 34 5 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 53 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x11b62f26e)) (leaf 0x1622b4558a5)) (.fork (leaf 0xbe15c29847) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1b635469853)) (.fork (leaf 0x12e23c43883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1478de)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xda1ac3184b) (leaf 0x820f41882d))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2844e895) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x130e5a4b2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x10aa13) (leaf 0x5a034))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x16a25449885) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1816fb2a8)) (leaf 0x1d2364688c9)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x119802))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x126e4648a)) (leaf 0x1622b454831)) (.fork (leaf 0xbe16c2981b) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13a2344280d) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x165ec4298)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21bc34851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e891) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13f6774ec)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xea19431845) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23746c861)) (.fork (leaf 0x1b22844c897) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 30 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 36 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 33 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(inc h 51 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 40 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x139842)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xf21642a819) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1be35c698c7)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15aeae55a)) (leaf 0x1171bf)) (.fork (leaf 0x1da1c43682d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x13666527e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x13225c49817) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x18c711620)) (leaf 0x1b63346584b)) (.fork (leaf 0xf21a42c839) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x12c651278)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe1842f85b) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14224447889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1706d95b0)) (leaf 0x1ce32463847)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c629c528a3) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x148e8a288)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd219c24829) (leaf 0xc216410819))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ce39471863)) (.fork (leaf 0x13a26c4581b) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1a233464891)) (.fork (leaf 0x1021c430841) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23a46c879)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 48 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 38 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 62 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 54 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 43 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1378be)) (leaf 0x1762ac4582b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xd20e414825) (leaf 0x10e1d1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x14fe9828c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1d21a424829) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ba2844e89b) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x12fe584ae)) (leaf 0x1ea2d452895)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x4c018))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1538f6)) (leaf 0x1b232462889)) (.fork (leaf 0x10c175) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x104e02262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x125643274)) (leaf 0x1e2304588af)) (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x14c868)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x108a0f) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1422744c891) (leaf 0xf95eb3d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x13be704de)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xd219431825) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1422644b895) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x63e)) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1ec3783f) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1622a4538a5) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 20 [18, 28, 52] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 45 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(prev h 36 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 33 4 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(finish h)⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x11f637270)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xf21842c855) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15226444809) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x1576a754c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xe21b43284d) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x134e6227c)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1c21842c851) (leaf 0x7f07e))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1181dd)) (.fork (leaf 0x1aa2d44a885) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15787e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1f21e43a839) (leaf 0xb4561234))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x12a64d498)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ba1742681d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23644c859)) (.fork (leaf 0x19e23c4380f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14f8ee)) (leaf 0x19e32463847)) (.fork (leaf 0x1e220438831) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x10e1a1) (leaf 0xfddf425e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x146685286)) (leaf 0x1f22e454899)) (.fork (leaf 0xe21a433849) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x400708de1b836050060)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021fc30841) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(inc h 31 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(prev h 47 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 34 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 42 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1388c0)) (leaf 0x1622b45282d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1121fb))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c49853)) (.fork (leaf 0x19226444887) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x153ea053e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3182b) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x13e8cc)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc217c2c851) (leaf 0x43))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13a2644a815) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1558fa)) (leaf 0x1d232444849)) (.fork (leaf 0x101177) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1e23b4688b1)) (.fork (leaf 0x16a2a452825) (leaf 0x106e0640a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x128649490)) (leaf 0x1822c454891)) (.fork (leaf 0xc21742d81d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c236464899)) (.fork (leaf 0x15a2744680d) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x168eca29a)) (leaf 0x19a32462885)) (.fork (leaf 0xe21b434851) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d638c658ab)) (.fork (leaf 0x1822844c891) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x141e7c284)) (leaf 0x1722d454899)) (.fork (leaf 0xde1a433863) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c237450861)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbc571238))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x112a23)) (.fork (leaf 0x1622a452829) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 46 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 34 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 52 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 41 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x12263d272)) (leaf 0x1de2c45788f)) (.fork (leaf 0xf21842c819) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (leaf 0x10a12b) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c4688b) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15deb4294)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1de1c43786b) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23c4748a9)) (.fork (leaf 0x17e27c4b88f) (leaf 0xf75e73cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x13866927e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1ae2644b887) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x18ff1862e)) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11b886))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1ce2a453887) (leaf 0x1338b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12d653278)) (leaf 0x16e2cc51893)) (.fork (leaf 0xfe1842f84f) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a625c4a893) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x151872)) (leaf 0x1ce35c63847)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x19214424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1458da)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xf21a432829) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ce38c51863)) (.fork (leaf 0x17627c4d81b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466851)) (.fork (leaf 0x14621441803) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1368bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 32 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 49 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 100] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x118e2a26c)) (leaf 0x1762ac5182b)) (.fork (leaf 0xea15429845) (leaf 0x1fe3f47d8bb))) (.fork (.fork (leaf 0xd20e414827) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x3105209411822042804) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1468dc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d21c434849) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da394718c5)) (.fork (leaf 0x1422744d895) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x12f65727a)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1be1fc2f857) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1a62cc4b893) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17aeee2a4)) (leaf 0x1d232463889)) (.fork (leaf 0x108175) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x124e42274)) (leaf 0x1822c4578ad)) (.fork (leaf 0x109159) (leaf 0x1fe3ec6f87f))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a23445885) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x161ebc296)) (leaf 0x20230458841)) (.fork (leaf 0x1de1c43784f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1101e9)) (.fork (leaf 0x1c22844f899) (leaf 0xf8dea3d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x13b66f280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1a432863) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x16e25c43817) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2bd)) (leaf 0x1da344668c5)) (.fork (leaf 0x104a07) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10d1a7) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 29 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨(up h 20 [19, 28, 52] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 57 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(up h 127 [125, 111, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 50 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(start h 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x11ee36270)) (leaf 0x1da2b44682d)) (.fork (leaf 0xf21642b819) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea35469895)) (.fork (leaf 0x15222442809) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x156ea6290)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac2682d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x13466127c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1c21842e851) (leaf 0xf3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x13a25442815) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x188f0a2ac)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1f21e43a869) (leaf 0x11a884))) (.fork (.fork (leaf 0xda14426845) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1ca2d452885) (leaf 0x108e0a412)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x129e4c496)) (leaf 0x1121b1)) (.fork (leaf 0x1ba1842e81d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f236464859)) (.fork (leaf 0x13e23c4580f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x16ced229c)) (leaf 0x19a31442845)) (.fork (leaf 0x1e21c434851) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0xce15c23807) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x145683286)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xce18c23827) (leaf 0x1322540c815))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc38841) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 31 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 61 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 34 6 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 53 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 42 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x11c63126e)) (leaf 0x1622b45288d)) (.fork (leaf 0xae14c23817) (leaf 0x10f1fb))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c69853)) (.fork (leaf 0x18e29c47887) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x15369f28e)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf61bc35863) (leaf 0x1021c420831))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ba2844e88d) (leaf 0xf25dd3b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13165b4b4)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc217c2e851) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1fa3846e89d)) (.fork (leaf 0x16a2744c895) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x181efc5f6)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb0559232))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x16a2a452885) (leaf 0x106605408)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x13b8c6)) (leaf 0x1e2304588ad)) (.fork (leaf 0xf616c2981b) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2344280d) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14d8ea)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e21c437851) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e821) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1428d4)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xca18c22825) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c2374688a1)) (.fork (leaf 0x1422644a889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xa213424811) (leaf 0x10d1f7)) (.fork (leaf 0x1622a452889) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 36 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 59 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x12163b272)) (leaf 0x1622bc5388f)) (.fork (leaf 0xc216424819) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1be35c69897)) (.fork (leaf 0x115189) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14a864)) (leaf 0x1822fc588a1)) (.fork (leaf 0xfe1c43786b) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d2394648a9)) (.fork (leaf 0x1be2844f88f) (leaf 0xf6de625a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x13766727e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x1721041c819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x158900)) (leaf 0x1d63346584b)) (.fork (leaf 0x1f21e434839) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x10ae0e41a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12ce52278)) (leaf 0x1762d459833)) (.fork (leaf 0xfe1842f857) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1a22844888f) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1736df2a0)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x149e8c288)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe21a432849) (leaf 0xf21641c819))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ca38c51863)) (.fork (leaf 0x1762744d81b) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1e2384688cd)) (.fork (leaf 0x14622c42883) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a2ac5188b) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 32 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 92] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 43 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x11a62d26e)) (leaf 0x3543a85d0ae1562884502a)) (.fork (leaf 0xb215c29847) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xd20e418829) (leaf 0x1181d1)) (.fork (leaf 0x14e23c44887) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x150e9a28c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10c169) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2744d895) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1306594b0)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10415f) (leaf 0x54028))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e6f52a6)) (leaf 0x1d232462849)) (.fork (leaf 0xfe1e43b857) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x114a27)) (.fork (leaf 0x16a2b4548a5) (leaf 0x105603404)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x126645274)) (leaf 0x1622b454891)) (.fork (leaf 0xbe16c2984b) (leaf 0x1fe3dc5f87f))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23846c8d5)) (.fork (leaf 0x15a27446885) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x164ec2298)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21bc36851) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1c22844e899) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13e6754e8)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xda19431845) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1c237c68861)) (.fork (leaf 0x1b22644b895) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ba3346288d)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x11c888))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 30 3 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 20 [24, 28, 52] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 45 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 36 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 58 7 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 33 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 51 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 40 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x11fe38270)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xf21642a849) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x157ea854e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21b42682d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13f84e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x380400610bc16028020) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3846f8db)) (.fork (leaf 0x10f195) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x18bf102ae)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f22043c859) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15229c51827) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x13c8c8)) (leaf 0x16e2d459893)) (.fork (leaf 0x10315d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1141d9)) (.fork (leaf 0x1622444788d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x16fed85ae)) (leaf 0x1ae32463887)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1141a1) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1448d8)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21a433849) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1762744d893) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e438841) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1f23d45c879)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(inc h 31 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(prev h 47 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 54 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x11de34270)) (leaf 0x1da2c45682d)) (.fork (leaf 0xf21842c857) (leaf 0x1161fb))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235469895)) (.fork (leaf 0x15226444885) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c817) (leaf 0x1546a1540)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xd618c2582b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a2544681d) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13365f27c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xc217c28821) (leaf 0x64048))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a885) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1857032aa)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21dc3a839) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10314b) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16a2b452885) (leaf 0x10760740c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x128e4a492)) (leaf 0x1822c454831)) (.fork (leaf 0xc21742a84d) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23846c899)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x14e86c)) (leaf 0x1ca32462845)) (.fork (leaf 0x1e22043886d) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1c230450899) (leaf 0xfc5f125c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x142e7e284)) (leaf 0x1f22e45a899)) (.fork (leaf 0xee1bc33863) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x202384688a1)) (.fork (leaf 0x1b22844c819) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021fc3c871) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1181f7)) (.fork (leaf 0x1d22a452829) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 31 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 28, 76] (by decide)),(prev h 46 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 60 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 34 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 41 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x12363f272)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xf216424819) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13623c45883) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15eeb6294)) (leaf 0x2023045f841)) (.fork (leaf 0x1de1c437867) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf7de83ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1408d0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0x5209404805))) (.fork (.fork (leaf 0x108139) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x16e2644b817) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2b5)) (leaf 0x1ba334658c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16e29c51827) (leaf 0x10c611266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x12de54278)) (leaf 0x10f1b3)) (.fork (leaf 0xfe1842f81f) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a625449883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1776e72a2)) (leaf 0x1d2324638c5)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1c629c51883) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x14c69128a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21c434849) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17626c4581b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c234464891)) (.fork (leaf 0x111183) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1d62b45588b) (leaf 0x116e2626c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 32 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 49 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(start h 2 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 44 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(bitC h 0 1 2 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x11862926c)) (leaf 0x1762bc5582b)) (.fork (leaf 0xba15429815) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0x720a413809) (leaf 0x1e238468851)) (.fork (leaf 0x18a25444885) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x14685c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe21a424829) (leaf 0x720dc14827))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x11519b) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x13d8ca)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17a6ed2a4)) (leaf 0x1b232463889)) (.fork (leaf 0x102175) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x124641274)) (leaf 0x1622bc568a9)) (.fork (leaf 0x104159) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1616bb296)) (leaf 0x1822c450841)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1822844f899) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x13ae6e280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xda1a432863) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x16e27c4b817) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2bb)) (leaf 0x1da3346588d)) (.fork (leaf 0x102a03) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 29 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 57 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 33 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 50 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(start h 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x11e635468)) (leaf 0x1da2b45282d)) (.fork (leaf 0xb215c24819) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1922a444885) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x1566a5290)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xe21b43582d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xf45e13c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x133e604be)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xc21742c821) (leaf 0x73))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3744e85d)) (.fork (leaf 0x16a2744a885) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1887092ac)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1f21e43b839) (leaf 0x11a804))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023c458871)) (.fork (leaf 0x15a29442825) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x129e4c276)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0x1ba1842e84d) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f236464899)) (.fork (leaf 0x11718d) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x16c6d129c)) (leaf 0x1ca33462885)) (.fork (leaf 0xe21a428831) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c230450821) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x144e82286)) (leaf 0x1822e454899)) (.fork (leaf 0xee19c31827) (leaf 0x420740c815))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0x1021fc38861) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc214424811) (leaf 0x2023e47b879)) (.fork (leaf 0x1d22c454829) (leaf 0x112e1e26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(prev h 31 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 37 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 61 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 34 6 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 42 4 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x11be3026e)) (leaf 0x15a2ac5288d)) (.fork (leaf 0xbe15c29817) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1aa34c49853)) (.fork (leaf 0x14e25c47887) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0x152e9e28e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda1ac3182b) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422744a81d) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13165b27a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10c15f) (leaf 0x5b036))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2644a885) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x181efc2a8)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc2b837) (leaf 0x119882))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1e23b4748d1)) (.fork (leaf 0x15a2a452825) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x13b846)) (leaf 0x1822c456891)) (.fork (leaf 0xb614c2581b) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235464899)) (.fork (leaf 0x19a2b446885) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x14d86a)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xe21bc28831) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x103145) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1c23045089d) (leaf 0xfadee3da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x142854)) (leaf 0x1822e45a899)) (.fork (leaf 0xea19431825) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023846e8d1)) (.fork (leaf 0x1422644b819) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1da3344684d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1d22a453829) (leaf 0x10f617268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 30 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 36 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x120e3a272)) (leaf 0x1622bc5588f)) (.fork (leaf 0xf21842c849) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x113189) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15b6af55c)) (leaf 0x118a2f)) (.fork (leaf 0xda1942682d) (leaf 0x1021e430859))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x136e6627e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1c237c6b85f)) (.fork (leaf 0x16e27c4c897) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x158880)) (leaf 0x1d63346588b)) (.fork (leaf 0x1f21e434859) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23d45a875)) (.fork (leaf 0x16e2a453887) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x12c6514a0)) (leaf 0x1762d459893)) (.fork (leaf 0x1be1842f85b) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1622844888f) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1508f0)) (leaf 0x19231c43847)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1005f925e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x14968b288)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21c434865) (leaf 0x14226410819))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1a233464851)) (.fork (leaf 0x14621c42883) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 32 2 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 48 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 35 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 43 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x119e2c26e)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xbe1642b853) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1520e414825) (leaf 0x1101d1)) (.fork (leaf 0x12e23c44887) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x15069928c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a26c4a88d) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x13065927a)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x17def42a6)) (leaf 0x1d232462889)) (.fork (leaf 0xfe1e43b867) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16a29451885) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x125e44274)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x14c8e8)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xe21bc36869) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1822844e899) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x13de744e6)) (leaf 0x1722dc54899)) (.fork (leaf 0xea1b432863) (leaf 0x720a40c809))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023846f8d1)) (.fork (leaf 0x13225c4a889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11c808))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a4538a5) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 30 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 20 [18, 28, 84] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 45 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 36 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 33 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 40 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x11f63746c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xc21642a819) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c698c7)) (.fork (leaf 0x19226444809) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x157ea8290)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21b43282d) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1d239c648a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xf55e33c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x134e624c2)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x380400610b816028020) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1578fe)) (leaf 0x19e3346584b)) (.fork (leaf 0x1f22043c869) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x15229c51887) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13c848)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x19e2bc4780f) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x16fed829e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e21c428831) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1101a1) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x144858)) (leaf 0x1f22e44c839)) (.fork (leaf 0xe21a433829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e438861) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x2023e47a879)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(prev h 31 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 47 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x11d633270)) (leaf 0x1da2c45688d)) (.fork (leaf 0xc21642b849) (leaf 0x1141fb))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1922a444887) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x1546a128e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf61ac3184b) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2744a88d) (leaf 0xf35df258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x132e5e27c)) (leaf 0x17e2dc59897)) (.fork (leaf 0xc217c2c821) (leaf 0xc3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2644a885) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x184f022aa)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x106a0b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1e23b458871)) (.fork (leaf 0x1ca2a452885) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x128e4a276)) (leaf 0x1e2304588a9)) (.fork (leaf 0xba16c2681d) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c236464859)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1696cb29a)) (leaf 0x19a32462845)) (.fork (leaf 0x1021c436851) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844c891) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x14267d284)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219c31847) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c236450861)) (.fork (leaf 0x1b22844c889) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1141f7)) (.fork (leaf 0x1d22a452889) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 31 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 60 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 52 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 41 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x122e3e272)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b21842c819) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19623c4688b) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x15e6b5294)) (leaf 0x1822fc50841)) (.fork (leaf 0xfe1c437867) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x140850)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1c619431823) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x2b3)) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb7567236))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ce2a453827) (leaf 0x10be10266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x12d6534a4)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1be1842f84f) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1a626c4a893) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x176ee62a2)) (leaf 0x1b2324638c5)) (.fork (leaf 0xf21d432855) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14be9028a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219424829) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d638c51863)) (.fork (leaf 0x17626c4981b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1e2384688c9)) (.fork (leaf 0x3043085109211421842083) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762b45582b) (leaf 0x11662526c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 32 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 49 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(start h 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 35 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 56 6 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 44 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x13783e)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xaa14c22815) (leaf 0x1fe3f47d87b))) (.fork (.fork (leaf 0x720c414825) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x3105208c11021441004) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x14f69728c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21a424829) (leaf 0x820e418829))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744d88d) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x12fe5827a)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x42004))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a62cc4d893) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x153876)) (leaf 0x1d2344648c5)) (.fork (leaf 0x10a175) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15229451885) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x124e42482)) (leaf 0x1822c4578a9)) (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec5f87f))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c64899)) (.fork (leaf 0x15a2744688b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1626bd296)) (leaf 0x20230450841)) (.fork (leaf 0x1de1c43782f) (leaf 0x15229444885))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1161e9)) (.fork (leaf 0x1c23045089f) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x13be70280)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219431845) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2bf)) (leaf 0x1ba3446688d)) (.fork (leaf 0x1fe2043f83f) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1131a7) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 28] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 45 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 33 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 50 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(start h 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11ee3646a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3ec768dd))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1922a44c889) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1576a7290)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1da1b43584d) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xf4de23c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1346614c0)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1021842e821) (leaf 0x7e07c))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x10f1dd)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x188f0a612)) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d42c839) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x12a64d276)) (leaf 0x1131b1)) (.fork (leaf 0xba1542681d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b23244c859)) (.fork (leaf 0x19e23c4580f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x14f86e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021c428831) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x12f8ae))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x145e84286)) (leaf 0x1f23045c899)) (.fork (leaf 0xf21c434867) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3605009912c25044018) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x2022043f871) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1f23dc6c879)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x11361f43c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 31 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 61 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 34 7 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 42 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x138840)) (leaf 0x1da2c4568a5)) (.fork (leaf 0xee15c29817) (leaf 0x110a1f))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae34c49853)) (.fork (leaf 0x15222443885) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x153ea028e)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xde1ac3184b) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1422744681d) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x13e84c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842f85d) (leaf 0x60040))) (.fork (.fork (leaf 0x102131) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x15587a)) (leaf 0x1d234464849)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b474871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x128649276)) (leaf 0x1822c456831)) (.fork (leaf 0xc21742d84d) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1686c929a)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e21c437831) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844e821) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x14167b284)) (leaf 0x1822e45a839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c237468861)) (.fork (leaf 0x1b22844c895) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1101f7)) (.fork (leaf 0x1d22c4548a5) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 52 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 41 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x121e3c272)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c849) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (leaf 0x10612b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13623c4688b) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x14a8e4)) (leaf 0x1822fc58841)) (.fork (leaf 0xe21bc3582f) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x17e27c4d88f) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e2644b887) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x18ff182b0)) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e42c839) (leaf 0x11b806))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a453827) (leaf 0x133836)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12ce524a2)) (leaf 0x16a2cc51893)) (.fork (leaf 0x1be1842f857) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a22c44888f) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x173ee02a0)) (leaf 0x1ce35c63887)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1da394668ad)) (.fork (leaf 0x1c629451883) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x14585a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21a432829) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62744d81b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c234466851)) (.fork (leaf 0x12621441803) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15a2ac5182b) (leaf 0x115623444)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 32 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨(bitC h 20 0 2 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 63 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 35 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x11ae2e26e)) (leaf 0x1131ab)) (.fork (leaf 0xee1642b853) (leaf 0x1fa3ec5d87b))) (.fork (.fork (leaf 0x1520e418829) (leaf 0x1ae35469853)) (.fork (leaf 0x18e23c44887) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x14785e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1b435863) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1422744a88d) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x130e5a27a)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x10815f) (leaf 0x5602c))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x154878)) (leaf 0x19231444849)) (.fork (leaf 0xfe1e43b837) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1e23bc768d1)) (.fork (leaf 0x15a2a452885) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x126e46274)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646a899)) (.fork (leaf 0x19a27446885) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1656c3298)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21bc36831) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1422744c821) (leaf 0xfa5ed25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x13ee764ea)) (leaf 0x1f22e45b899)) (.fork (leaf 0xda19431825) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1422644b889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1da3346288d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c4548a7) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 30 4 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 51 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 40 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11fe3846e)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215424819) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x3103205409011221842008) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x15a6ad558)) (leaf 0x1101bf)) (.fork (leaf 0x1da1c43684d) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4d88f) (leaf 0xf5de43c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x13f8ce)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x380400610bc17028020) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1c237c6d85f)) (.fork (leaf 0x16e2644b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x18c7112ae)) (leaf 0x1b63346588b)) (.fork (leaf 0x1f22043c839) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x12be50278)) (leaf 0x16e2d459833)) (.fork (leaf 0x10915d) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a22444788d) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1706d929e)) (leaf 0x1ae32463847)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x104147) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1171a1) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x148689288)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21a433829) (leaf 0x820e410819))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a26c4981b) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e430841) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e45c879)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 31 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 48 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 43 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x11de34466)) (leaf 0x1da2b45288d)) (.fork (leaf 0xc21642b819) (leaf 0x1181fb))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ba354698c5)) (.fork (leaf 0x19226444885) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x148860)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0xf3de03be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13365f4bc)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1c21842f821) (leaf 0x6604c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3746689d)) (.fork (leaf 0x13225442815) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15687c)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21dc34839) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x10614b) (leaf 0x1e23a468871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x132834)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x12964b276)) (leaf 0x1e230458831)) (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7e8f1))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23846c859)) (.fork (leaf 0x10e18d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x14e8ec)) (leaf 0x19231442845)) (.fork (leaf 0x1e21c436851) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844c821) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x143856)) (leaf 0x1722d44c839)) (.fork (leaf 0xde19c31847) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x20238468861)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021fc3c861) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1d22c454889) (leaf 0x13583a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(prev h 31 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(bitC h 60 1 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 37 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x13a844)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec7b87f))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15626c4788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14b866)) (leaf 0x1822e4588a1)) (.fork (leaf 0xfe1c43784f) (leaf 0x1021e438869))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a464869)) (.fork (leaf 0x14227c4e899) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x139e6c280)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1c619c31823) (leaf 0x9211404805))) (.fork (.fork (leaf 0x10b139) (leaf 0x10d1df)) (.fork (leaf 0x1ae2644b817) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2b7)) (leaf 0x1da334658c5)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xb8569236))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x10c611420)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x12de544a6)) (leaf 0x1111b3)) (.fork (leaf 0x1be1fc3085f) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a62cc4a893) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x152874)) (leaf 0x19231c62889)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x19216428849) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x14ce9228a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xf21c434829) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x10113f) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c234464851)) (.fork (leaf 0x12a23444885) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15a2ac4582b) (leaf 0x11762726c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 39 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(start h 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 35 7 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 44 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56c115c70b191502d601480b5841e02d611380b5842602d611080b5842202d610b80b5804e02d605a822b841a08ae722822b9baa08ae72f822b9bd608ae73d822b9bfe08ae72d822b9c2208ae720822b9c4238c2014c0290457085c7194029805208ae1088e2280530884014c0291c25088610982218442380a109c2130457089c6f64213841e084e1098dda841f079c107c20f1b7d079e6db81e783ce36e2106c20d1ccd0096012822b842e08ae108822b805208ae110822b844e08ae109822b9cfa08ae73f822b9cce08ae013822b9cbe08ae05a822b9c8a08ae719822b9c4608ae709822b9c0608ae6f6822b9bb208366e5820d999a373205ace67016b38dc05acce51c71009e73380279c9a009e6758e4e804b009c012c221004b00a4012c217004b0844012c227004b083c012ce63004b3994012ce4d004b393c012c0b5004b37b4012ce03004b384c012ce23004b38cc012ce45004b391c012ce39004b38c4012ce21004b3844012cdff004b37ac012c025041b36fc106cdd5041b373436540259b6e00960128db8816b084c05ac20f016b376405acddb016b373405acdbf016b02d46dc4027841a009e10b80278422009e01480278442009e11380278426009e10780278416009e72480279c96009e71b80279c66009e71180279c26009e70080279c06009e6fa80279bda009e6ec80279bb6009e6e580279b82009e013822b9b4636a2110c227044308846f742279bc6089e0f48de4841b085c106c20d1c69085e7138217800638a2106c211041b083471242119c2e08460f58e18841b00a4106c20d1c2900a61158029844200a670280299c0e00a66fa80299bde00a66f1802980523792106c20d042308ac704420d842208361068df28423085c108c2111bc1085e1138217842e3722113c22d044f089c6da422da38e08b68e28da084570834115c2211be10836108820d841a377a108c217042308446e34217844e085e10b8db2844f4714113d1c31b3d0886106822184263772106c211041b08346e24211842e08461088db0842f470c10bd1c11b39084e1068213841e370a106c211041b08346d74211a38208468df8d9a841f0834107c20b1b5908368df820da37a3662105d1bd041746ec6cb4207840e45f2104d17b040f328c8bc400b801640f2102c00b2075080e00590388403002c81b41ffa06a002e64c903080130024005cd3d001507f600481fd9a76002a003c009000f34e40054005800a001e698800683f700140fdcd2f000d07d600281f59a5a001a0f9c00903e734040054003800a000e670800680030004001ccdd000507c600081f199b6000a0f6c00103db336400141eb800207ae66b800283d300040f4cccf0005079e00081e79992000a0f2cca503cb326c65a41e39946078e64c8cb283c3326c0f0cca51961077e64c81df994632ba0eecb590015075e5ab800a83a32d5400541c996a6002a0e3cb4f001507165a6800a83872d2c00541c19692002a0dfcb1d001506f658d800a83772c6400541b9962e002a0d9cb13001506c6588800a835b2c3c00541a1961a002a0cdcb0900150656583800a83272c0c00541919602002a0c7cafd00150636005818d95f200220c5c00b03172bdc00441898016062657a8008830f002c0c3caf300110616005818595e200220c1ca7f000d05ce53e800682e329ec003416d94f2001a0b5ca77000d059e53a800682cb29cc003416394e2001a0b0ca6f000d057e51d800682b328e40034151946e001a0a7ca35000d05365198006829328c40034147945e001a09fca2d000d04d65158006826328a4003412f944a001a096ca21000d04a650f8006824f286c0034125800e049650c80048243001c090ca170009047e003811f942a001208ec007023b284c002411b800e046e5088004822f001c08bca0f000904564f08002822720ec0014111906e000a087c83500050436419800282171dfc00541098ef6002a083c779001503fe3bb800a81fb1dd400540fb8ee6002a07cc771001503de39c800281eb1cdc00140f38e6a000a078c731000503be397800281db1a1c00340eb8d0a001a074c683000d038e340800681c319fc00340df8cf2001a06bc6770005034e33a800281a319bc00140cf8cda000a066c003019b19a400040cb8006032e33380008193000c064c6650001031e3208002818b18fc00140c38c76000a05fc639000502f631b80028177185400140b98c26000a05bc611000502d630580028167147400440b18a320022057c5170011027e2898008813b1444004409b8a1e002204cc4e10011024e26f800881231364004408f899e0022046c4cb001102262648008810f1314004408589860022041c009010712fc005408188a6001203fc451000901f6227800480f7111c00240798822001203bc40f000901d6206800480e7102c002407187fa0012037c3fb000901b61fc800480d30014034c3f1000d0196002806587da001a030c3c1000101761df800080b709d40004059838e002202bc1c5001101560df800880a306f4004404f83760022026c1b90011012e0c58000809303440024047819e0012022c0cd0009010e063800480830314002403f8186001201ec089000100ee0438000805b0214000402b80fe0002014c07d000100960258000804701140004021807a000200fc03b0001) (ReplayFast.packedGroup 6 0xfce04f83f3816215d21f8c1a907e31d3c64543ef89620fbe69380b487db037c0f043e3829e07821efc28507bf0a4c1efcc8f07bf1e343f643cd861a0f3665483cd98ba0f365d583cd99260f365df83cd97f20f365fd83cd879a0f7e62b83df87be0f8e1e583e383820f8e0e483e3850a0f8e14983e3991e0f8e3c6882c87bf32a41efcc5d07bf324c1efcbbf07bf315c1efcd7907bf32741efcbab07bf2d041efc3cb07bf07041efc3d707bf0f0465043db955a07821ebcb8307af2e241eac3e10add0f3664983cd977e0f365d583cd98ba0f365fc83cd98060f221e5c36d07972ca40f2438581ce0e161c2888a8793324c1e4ca55079329241e3c1e1078f21b41e3c6af11690f161b683c38f6a07921e0cca9078330dc1e0cac318a90efe0f083bf955a0efe6018c54877b2ca41decb3303c90eee46a83bb91860eee64b83bb85c6324a1dcc2e307730bc413a43b3850215b21d5c7f507571ff40f243a98c12321a1d3c9ff074f0fac65043a597920e965e083a599260e962ca8ca8874313fc1d0c501073f189c3f2439d8f3e0e763c481e48737329c1cdcbab18690e6661a8ca6872f2b9465043938f220e4e3c181e4872332841c8c461095d076e64781db83b609721c7cc8f071f09941c5c21d0717088c0f1438583a60e163d08c8e82b7323c0adc15b070b0b14133437d992a0df6606837d8dfe24221bdcc8b06f72a5c1bdca9106f705e41bcc0ab193d0dde2ec8ca886eb202c1bac21f06eb07941bac1fd03c50dce2148373883a077a1b8c69b0dbd0dbe2eb8ca886db324c1b6c7a906db21ac45b436b93f60dae11c836b884232721b4cc9106d31e541b3c69b11150d9664b83658ebe25220d5c1a7035706ac1b1c949192d0d8664b835f834e32821aecbf906bb36145fb435b872232721acc2b1192d0d5e8db91c88443088485c4355844242da1a9c22121690d4611090b283e307c47b9434f83e23dc21a6c1f11edd0cee0f88f6c866b07c47b54025804a3bf20aac1551dd10cce0aa8ee6862f0554772430182aa3b8a17fc1551dc107b60f68ec085fb07b475f42f783da3af217ac1ed1d750b4e0f68eb8805300a475742cd80523ab2109c2131d210b2e1098e8e841f083c72c42c7841e395a115c22b1c790b0e1158e3a842f085c71642c1842e38aa108c2111c390afe1088e1a815b02b470640a9815237ea15ec0a91bf1089e1138de88577089c6f341e783ce36f215cc1e71b75082e1058daa856f082c6d442b5a3763652154cca518210a5e6528bd2852b329443d428d993617ea141cc99073104b609682839506078213fcca104ff2b8c13fcae504ff04b413fcd8103c109e66438279805e09e665b803084eb253c64b42738c3a09ce31480398072321a138cc9104df1e34445426d992209b6174826d85ca09b6649826d992a09b6434889084d706bc135c1a704d7322c135c62704d71a5436f425791aa09465d58bfa84972374123cbab17e5090e255824380e612ba11dc7ad04771eec0f24239993a08e64fa8239940608e664f8237866e0e1a11acc05186108ce13e825c844342b4110c001215d07c67b281f183e23d9a05ac4ad194100a610980299d2a00a601480b48427083c109c221042500a6110802980523982107c22b041f083c71f4221841e08861108e42845738dc115ce3901cf039c115cc8b0d31039e073822b990e1a7a109ce5d042739d4109ce770427009c72b420f841e084e10b8e2e841f083c109c2111c3d083e056820f8426383a056c0a9015b083c6fe40a99bea02a66fb80a5814a02a664580a98ca202a632c80a9990e02a60548c8e814b0294056c0ad0457321c115c655191d00960aa8025804a3baa0aacedd02ab07cc76f4025804a055601481558442055676c81559d8e0556118815582aa08ae73c822b9cbe08ae730822b9c9e08ae720822b9c721b220aac1ed02ab00940aac20f02ab084c0aac21102ab08840aac21702ab3b640aac23102ab3b6c0aacec102ab08bc0aacead02ab3a4c0aac22b02ab37f40aace0f02ab0554119ce1f046738bc72142319d8e08c676282319cce33ca117cec7045f3b14117ce9b045f33fc74e4155841e055610981558422055610b81559d8e055676281559d26055674a81559d02055674181559cea055672e8155845605566fe81559c1e055670f81559c5e055671f81559c6e055671c815582aa08be3828c8a84573a0c115ce8104573b1c115cec5045737d4115cdf70457055c115c707191500960f68025804a3b0a0f6ceb503db07b475b4025804a08ae110822b805208ae758822b9d6608ae74d822b9d3a08ae115822f9c8208be730822f816a08be749822d9d0208b667c8e82816b02d473c422b9d3a08ae74d822b9c6e08ae6738e3880530884014c0291c8d0886110822b842e38c2110c221045708447104221842608861108e10804b083c0124213841e084e1098dfe841f083c115c2271bd5083e107822b83ce08ae105822b9baa08ae6eb822b9b9608ae6e6822b9b7a08ae6d4822b9b4608ae6608da4804b0094115c21304570884115c0290457085c115c21104573a64115c0b5045739e4115ce9704573a0c115ce81045737fc115ce1104573884115ce310457391c115ce6104573904115ce43045738dc115ce39045738bc115ce1f0457383c115cdfd045737d4115cdf70457)) (q (ReplayFast.packedGroup 6 0x188c3f2451f9866329a28ec9fb15c50ede64f83b787620ede66383b68a37323c28dccc504c1146664885199756138228bc4710a2f11d40ef446d8f2a11b228ac0a10a2b073412e45138c4e144e59e87e4874313f41d0c3a11939144609c85118282077a287ca5d0a1f0e945fc450d93de14365918ba48a17325c285c75f0a1725344694509853a2252283c9a90a0f26cc656450185e2140648b8c9485f3325c17cc8d305f31d2c4a642ed85da0be617c8501992e13ee48f8c9289f302ac0ba44f7994e13de60284f798ba0e6a278cc7117f912d652384b594a6078222bc457096b11c425a4131994204c6573813182622b8a277c915129913ae64a84eb85be0b52272cc8b09cb028c0bb44e393ea138e50183ad875a327a270cc9109c32344137437b952a0dea0fcc1f903c5137e3958c8a89bb189c26eca630dbd136e23e8caa88df11bc64944d989b2136e2de8ca889b3301c65344d7994e135e5ae8c3489ab12c465044d38c4e1f9a1d7c3af193d134626684d1997e00e2267c4391941133664384cd807e1336022803082ff05fc64544cb83060782036c06d097509ce01f8273808a09ca264c9f9193d131e5dd8250898b0a14262cc8f0f19130e3c68826898321a4260c86f097f0b5464a44bd96f212f61428c8e8467323c119c1cf046512ee64f84bb86860eb225cc0a50973028c25cc1d5193d12de64f84b787a212b619b83ac8953292c254ca3f03c1129e59b8bf2894b05d464540dd991e0376296825c81ab037406ac0d503bd127e174849f85c6127e175849f9952127e64a849f980a315a128c8db04a10e1e1c38c9c893b322c24ec729093b35443954499970a12665c181e4892f2e2424bcb8b03c90f0e3d483c28923323c248c65709232de4413448f93f6123e4ff856c891b325c246cc85091721544a44487908a121e4298cac890b321c242c64f090b2564302448387a615b21efc28b07bd12066498481992a12064348481870612063fc890a88f70bb423dc2e508f710ac237c869192911b6351888a878b10c42ba41d5991e07565b781d590aa209a0e5c1cb03ab0754218438399260e0e1e288b686ff0dfc1c1c3830ad911ae647846b96c611ae3fc882888c72ecc4454455975611566398bf28067321c019ccc7006700cc6434453994e114e5d58453953e100a225c44b21c91126224914488a3112c873444f889643a2226c449228d112e86f844b83f64382224d13f089307f48a043d78ff20f5a223c2e9088f324c223c2e9088f0b94223c2ed088f3254223c8691169103620690fc888b103487f4443881a4402220d10f088311fc888443fa2ce10fe2a19168810f15b4043c571010f021c218443b800e135a218c53b086314d40f1442f922a253a215c9091929109634784258d4e0782211caa3194d108664b84218e96252220fcca1083f0f6420fc5e3095d0e361c68c9c883327b4571441786ba105e5f98417835a105e59681e4882b10ac20ac41f03bd01de48e894e80e732a4039c07300ef01dc2eb424798ea091a209c82b191d07de3db81f783ee324a208c74b1291103e542840f951e0782206d0f7081b001487c440b8eba102e4718948880f2ee46484375900a0dd2202cca7080b2a44201cb791859100655981e087ff2a241ffca9b03c10ff664883fd97560fee46e889087eb057c1fac6bb07eb053c1facc9307eb0ba41facc5519510f5e3f981e4879b32441e5c86911250f2607383c98d360f2634a83c182ea0eee0508c8686db2fdc1b6cd8d17e50c36531830d94d20c3664e830d87c212aa04ac8691125022e04a808b811632aa184cca906133144184c16d18ad070617281c185c6070617381c18776070618681c183820c26184836d86da2cca04cc09903c50db6654836d98ba0db65d5836d99260db65df836d97fe0db61b683c1834e0f060db83c199160f0634a83c187920f0660183c195160f0662a83c182e21ca21b6cca906db324c1b6cbbf06db31741b6cbab06db2fec1b6cbff06db34d41b6ca5d06db0f241b6cca906db300c1b6c36d078331541e0cab901690efe52883bf948a07821b6cca906db300c1b6cc5506db2ae41b6c16106db12c41b6cc3906db349c1b6cb71193d0c26650830999520c2662e830997560c266498309977e0c2652e830997fe2cca0e0c3bb03830b9c0e0c2e303830b940e0c30d038332a40e0cc5d03832eac0e0cc9303832efc0e0c3cd03830c240e0c36d038335040e0cb3903832cf40e0c3cb038332740e0cc010383315c0e0c1c1077f2e241dfc3d7077f15d41dfc56f077f32841dfcd29077f327c1dfca9118710db6654836d99260db65df836d86da0efe62e83bf97560efe5ff83bf877e0f060f283c198020f0662b83c183820f061fa83c1878232821facca907eb31741facc9307eb2efc1facc0107eb315c1facb8307eb2e241fac3d507eb327453143bf99520efe62e83bf97560efe64983bf977e0efe5ff83bf8f6a0efe1fa83bf916e0efe43683bf87f60efe5c283bf97160efe1df83fd99420ff61ea83fd993a298a1eac4fd07a90efe65483bf98ba0efe52683be87f7324c1fdcca907f72efc1fdcc5d07f72eac1fdcbff07f731441fdcc5707f705b41e443f999420fe61f083f98ada0fe661683f796f60fde2978c9e87eb32a41facc9307eb051c1fac13107eb22c41fac1b918a1) (ReplayFast.packedGroup 6 0x3272354c99d19391a964d08c9c86eb266c64e41b9839206e2114c22906e91a7e647869f850a1a7e295825c8d33325434cc1070d3304244854089991e0226130808984ba02261118089843a022604481e28d130f642b6468793aa327a342cca70d0b31cc342cbab185910f659a843d9656079211bc1f5144d018e64e8063887a018e1e9806380c608da341c2e30d070ba4341cc950d07301465441b983721832340c8bf0d030f0c3f646158e46185626f8615824e18560b3861484e33244138c69504e32364138467f87b212aa33ec7f90cfb2d8c41841e783ce37422fdc5fb1ef519ee2fd8f7c8bf317e47ea46798bf23f5a33bcff91ff919d67fc8ffe85cf0b9c806467385ce403a2fbc5f721b111a623491088beb17d489d45f38be6453a2f0c5e122b1173e2e791828b9b17348c546718bf63dfa337c5fb1f0119b62fc8fd88cd717e47ed46698bf23f72333cff9200119967fc90028cb33fe4802465585ce4042329c2e7202519462fb90da8c9b17dc86e464b88d2442a323c469221919162fa913c8c8317cc8a8463f8bc2456a31ec5fb1f0518ee17390148baf175c8ce402980523bea31cc5cf230918de2e6918c804b009478a439f91b20e7a31ac8010c6b1fdc0f24633991e18ce5b6863396d218ce1bc825c85ab144416a46318f2a18c63c68631990e18c664786318142076a317c7a50c5f1e2c0f2462d834e18b66508a588c4b1f9c312c0f90fc9188642d87e481c33244070c89301c30384445461b8fce186e45486e88c33324430cc8db08d9185e0dc81e484c30984647461581da0782309cb390c272d042b6461183fa0792307c7e50c1f1fbc307cb290c1b041c0f2460b96d2327a304cc910c1321b4304c68d1129097e3ca825f8f1a097e3cc825f990e097e647825f8142097a303c3c30fdd18165da888a8c071bcc215460190d62252137c26f192117fe521840e8b7732442ddc86d0b75138e4348894896327d4258c4e309630cdc64f44af8dda12be37981e086c3327c1b0c0a7096d0bae3cb82eb8f0a1262166c2eb059b24ac64942b797563242118c4af194101fe548807f98c214da03dc07b00ff01fc0be422f992208be45f822f879a08be3f6822f976a0f0a0d4c1a9045f1d5c6454035990e00d60178035997200d2113c827191d0836371820d8dc20836073820d87e208366a984a4841731dc105cc7906c107b664781ed8fe620b20aacca102ab12cc0aacd2b096105160a281de815307b47384025804a00a60aa8029805202a610780a9845602a610b80a9842202a605680a98152082e113820b83ce082e6e8820b9b9a082e6e586288053082c014c213005300a4106ced5041b08c4738420b8052082e76b820b85fa082e76a820b845e3aa20f6c1ed0417009c105c2c71ce507b610681ed83ce07b66e881ed844e07b605481ed815a07b610881ed842e07b611581ed804e394a0f3c1e703db082c0f6c2b503db364c0f6cd9103db0adc0f6cda303db32ec6d2402983da00a601482cd85960b3674182cd9d020b3616685ff9d3617fe67c8e9c8bf717ec2ffcc8f0bff3ddc2ffc8511ee917ee7ba85fb850e3dda2fccc910bf3237c7e842e78bf20b9e64a82e78bf60b9e64b82e7a0120b9e17390068bf317e42ffcca90bff40242ffc929200d17ee80485fb89f6401a2fcd0090bf30bb480345f7a1a617de0fa90d488d311a42fbcc9f0bef17e42fbcca10bef329c2fbca91220911a62fb8469991611a6882846988d2440a2fcc5f70bf3322c2fcd1050bf3119488145f7a20a17de21191028beb44d42fac007226d17ce8a585f38a0a45222f0d1530bc300248aa45d7994e175e8cb85d7a332175e2eb85d9981e32522ebd1990baf13648cb45cfa2fe173e8c085cf975a329a2e6d1870b9b0e948c445c788ca14da2e2c43106ed170e2f585c38b6e12aa0bacc8b02eb05e40bac1750b87337c038c4ab00e312bc038c24300e301c42e1c07f03bd170642585128b7f40fc2dfc95b208116f63c687e48663325c198c1b7066116ee34688908b731e341d04563916a324a261c4c3191d156664785598ab2158e2b182608b571e342d5c8270b57212c2d5c8510b4b0cc464b44c39096130a2c8cc950b2324442c8459f800a07822cec15903c10a76437829d853a324a2cdc1cd0b3707642184599912a32422cbd1ab235d121e4b6848792ce121a2cac13b0b2b05141b9459385ba164e1708593992a164e3fc8c8e8b2321a4215416182c2078216bc2d7192916262a38c9289930ac464b43c191220f0644983c181ce0f066a583c087bb0f7426445879c9a161e35e8e4e812315c4048c0910ad9161677f85858f6e3c022c1c7b31959146e647851b8a3609922adc0ab0ab514162828583967e32722c0cc9f0b0327642c0cd7513ad15fe22c857f88be077a2bec605190d0e2661b8ca686b70e241adccbf06b515e611380a88acf315c65445658bd6159621984aa8ac340fc2b0c9652081156e64f855b814a156e050855b93b6156e4ac8c868a97106c05a4549895e15262558549884e145a29cc5390a6514f61f0853d8a7a12aa2a3c6af0a8f1aec0f0454584be151668982668a7b106c29ec4270a210a1e143853d90ba325a29ccc9f0a7335244ef45379862329a299c9d9193d14c6172853185ce14066298ca889f7140427d45278e96322a292c78f0a4b))) (q (q (ReplayFast.packedGroup 6 0xf7683083dd8ca20f723aacbbb17f51d4e1f087538a0615b2329cbbb17fd0f7683c83dda0ea0f7684783dda1160f7631f83dd8c7a0f7686283dda1860f7632983dd8c8e0f76893834c86f332841bcc3791915085610a81e286f30f741bcc9ef06f30de40ba475187b205d23a7c82104b91d1e650874187c2159239fc09303c5048e073812382461b8a39ec6870e7b1b7439ec1270e7b058c0f0467b93de0dd233cc0d90cf303940ef46779492078233acca10ceb145c33ac37309a919ce1cb8673829a09fa1f9c48f07cf0f9c64e4265991e09961f982658a460992338d04520ad0b06822905c84030b0410041ff858207fa2eccfa30bb117367d185cc85730ae47c5444f9e3a3cda1e0cf1d1e790c367798f0483cf079c785422b9de63c2a10bc21704550c061e08c8a842308440f3c44f03cf079c180407180e2328217aca5d0619079e10782f4815b079c05642c783ce0b1a054c1e7015119160f386448423079c108444f83ce113a180c1e706010bd60f382f48893079c224444b83ce112a107c1e7041d19be4998c1e8cdb24cc5c0466b92662aa2334c9331419199e5c687c68ccb2f6443f45fd97b217f2330cc17154d196660b887c8747305c3304305860a0e8a249c305092519566098bd48427304c3e240a98152084a322c0a91d150b1e163864488931124743444b88963a1a056c0ad1d0d19160568e8c841f02b410745d78bae4692206c6452349081e8b78206869b10348b2433b869a0cea329c34d2235088684a82208c8342543204651a1261902326d06920f918ee834907e8017002c82745f98c76413a17fc5f905fd17de2fb82fe8af33e6c7d941f19e9207c2226cf490af100960128f2e85fb009479642cb85960bf2109c213089911262248e6c815b02b4736444b815a112a325d1a9235d0ad66d282b488873694221434f869e458a19dc33b2239191e19d9116866b0cd488a40ad815a394a054c0ad0151112605684488baf46542eb4645a326175a103d177040d08268ba8208881b44ac206434da1920d32110d0ab04411906854822086ab429c1aa463fa14a0d521a9d0a306a518f6850835286a342741a8400ba05e002a31dd02d001508168148204840740941014201a046080231cd021040107fe80e81fe85ff3fd417f42e79fe60b9a31bcff105cd0b4e7f782d28bf73fb416942c39fd20b0a160cfe5058117e67e786688bef3f3433445f59f9619aa2f9cfc90cd517867e2866c8bb33f0c33c45cf9f8219e22e6cfbd0bf107c67b081f08af33d8c0f842bf9eba0afa15ecf5b057911a67ac82bc85773d5c15d44519eaa0aea15ccf5105710846783821184223bc2227c2111de90cce7698332862f3b3c18b4301889e0c02115cecb06010846108822a889f084476642fd9d560bf2226cea905f90bde75282f685eb113417a42179d420bd2108c211042d1136751821184223a12107c2111d1102a610780a8858f0b1c0544211842239aa225ce6f042308447284449842239520f3c1e70af10d5e8d98356888b46d41ab42b59b220ad2221cd930569081e1038636841308242e64207840e18e2104c2090b9d1036206863e869f0d3c2f0440d881a19021a7c34f0be51036206844c869f0d3c224440da26619121a7d1310be90d361a6864686770cec3254335866a11a21a6c34d08850cee19d8444866b0cd4206434d869a43d219dc33b21e50cd619a90f0869b0d34227433b8676114219ac33508950d36868864c8677433c3284335a19a17da17fc6590c750b9e332865285a7199c32a42c38cea19ca160c67705cd07c60f8863c857f0d3c33742bd869a19c215dc33b0cf50ae619a85fa84573b2417f42179d3e0b4a056c0ad0455084610882c2815b02b410b421185720b02056c0ad04210ae615f82b99c160ae615e82b99b9e0aea15ac2b9056b0ad46d345ab89b2176221bc4370b57299c64e43c1878232422a4c5ab191d05d60ba8ca080e300fc038426b8a9232820dbc1b704d5056e67b815a861b0c34650463396d618ca03fc07f194d145628a8c8e8973028425c473b89de325a236c46d1921142e0d3850a88af115c650440b8816325a32dc0a50cb5025604a8c90847327ec11c465d814a197203dc07b191515162a28c8e806700cc01c42d985b23252167c2cf19290a861508c928ba7174c6544739921a325239bc94d192d1cd64168c8e8e6720a464747319056323a397c951192d1cb64828c948e57241c64a472998a232a2393cc4f19511c963948c8a806300c464347239216325238fc8b919251c7645b8c928e3722cc649471591263242389c89119211c463928c8a8e1f2bac650470b95ce3282383caed19411c165748ca08c8730b46534001800227920f4c1e90c851c0e0028a808e03275c64f46fb80122d6a378c1fb14791bb64cf8c9c8bab175465442d185a232522e8c5d11951176e2ed8ca88dbb276c64f46d193be327a365c9a519391b1e0038b0a8d8b30bc6534297874a0a5a060c1eb018109961328c8e84c7098c647426784ce323a12ec25d191d1b0e4178c8e8d831c9c64546bd8e46322a121c243194105e60bc8c8a8d73223464846b5911632420bdc17b191505f60be8c8a87630ec464f44ab89563282204c1f5081112ce2598ca0876b0ed464f417782ee322a356cae3194100de01b8c86805f00bc64346ab9346) (ReplayFast.packedGroup 6 0x9678b8025804a08b677f822d9a0a3c02054c86f015302a4116ce9d045b3a6c116c22d059521ee84b887b90f6426248dd0eb123743b448dc91b123f297c650491ba1d6246e21b90ec9233457c48cc3f722b900a601489179dda245e3cc8eee90df3734437cdcb0c5100967888024859719141654339867221be4378c9c909b0294426490f8c4e1b7a361cb610d87207c361c3930d852436650890d887222e2485c6331217204c485c7990fd12206112888191023252484c8e912131894484c7e7121321fc5fd490794ba241e53488de86f327ec1bc49059c9a24160828e4e92070f4c25643f787ee329a256c4ad193d0d0681f8341868241023decc9d0f7b18a43dec61d0f7b1ef4481c337190d0b5616a8c94895b028c25646c3820e1b0a2e2c5c5195123ee31488fb8c3a23d664388f5866e00ba479cca111e71d7435648ef96da329a46fcca111bf0f4446fc4610955235e65088d78eba0fca467c1f3103d23362418c9c91933284464c437117122fe45c8ca08043008465548b988c219fa45bc4fd116b0f842b648b38ae222ce6918574916313f444c43f387e615b2280cb8f0a0122b62a386e290af325442bc3d70e450b365b982cd96c20b3642b82cd83260b365b0849e83270bb4166418f831e064a455c62306e9184e28286138c2622ae3d683f399420fce1f986ac914f323c453c733114f357c398489f90e61c4a42fc14d088d04be06f812f825e1f2a429c52303c51fb642987ec8d731ae442fcd610e25212604888498ae221262798848902f02f4656438390be0e0a14ccc9505330a6440b489987a62266296856c890713f4241449f8d06127e171849e912b42f444ac3a72175018e64e806389fa018a449cbb50d01185e54f86178c2e327a448d0551123347c829488fa07e223e1a39040911b1e142cc488b91b61ad2442cc91110b2eac30c46f59d061bd637a8e80901b0b0c406cf3b101b173c406c80d1f4d2206799888184523cc234cc21d03c5185e54a861790fa185e1e88ca0893f185c24fc699093f127c43fc1bd03c921f641c887d952a12aa43dd08310f73494840487983f21c2a437d03f10df257c8204235846a329a433cb2510cf2cbc0f2423b9e0208ee11d8efe90c70ba4649485f917e324a1bdc37b10bf103c42ec1fb0a21216605288599072213242bc3c319251a0645f86818d02215e1e188539a9e1fba303c8bf0c0d20ee41d8ca690a3323c428c24d10a3089c426c7210949212605881e2908b05fc422ccd302f513b627681e289f320e427cca9109f32a5427cc4f9193d116e22d884588ce077a420cc0b1083300437b46178d32185a41fc797107f1e140f2483793de20da41ec0a50d791dc6649877199221dc6461877187061dc63fa87709077301428f4839884620e654b8839954220e66458837994220d62308c9e906708ec419c00903ed20be3ce8c86905b07ec0f0482b964220ae5e28bfa9053329c414cc050731027604e83b4849b0294126c24d044d209e0d78ca090470f6464f481f96c2207e5b981e4859b0b346544395a1060e561ca908087c7257c1ba417182e20f8a40eca9f193d206e055825c8def32a437bc2e519291bbe37b86ef8dde0782402c805192d205e10e82d690272d74409cb650785203e2968c9e901b11447c74339a07e0ce619c9040844b3ccc112c2251e61202e67785a4900b0a14402c5e50b492006605880196be0e623fbcb3d0ee91fd664887f590d61fd63c287148fe705c40f045838f5e160a3f5c5050fd70fcc309407f80fe327a3f1c8710f150a1e42b8287850e323a3f0cc8b0fc314440bd43c987921f8634a8c8a8fbb202c3eec80503c91e663cc8c908327064c5f947d98c3a1f6631387d9990e1f663d58c9c8fa72974650435b86b632723d5cc9f0f570f4c3d543db99420f6e0fc83da8fa31a4c35e47cb99421f2e0fc87048f8f0e343e3c075070d1f1665487c585da174a13fc14f04fd1f061768ca88f7f19243dfc3ab0e651ef664e87bd87a60e1a195c32b06c51eee64587bb895e12723dbcca10f6f27d433947b18d2a1ec634d87b18776322a3d1cf850f470a747c3479ba1061e6e840879b8f461e6e4d58cac87b71e6c65041ef9e0207be0f78efe83a7074c1edc1cf07b71ad41edc69b190d07e655883da820b04140fcc10103bd07de0fb81f88f230f843c847ad967a1eb63ba86128f57327c3d5c0a709591d9e39a876783da1d9a3d3cbaf0f4f2ccc5f947a59d061e960a18e808f47420c3d1c9b721011e6e382879b9af60e5a256c4ad193d0f8e07183e28f230fac3c8c3d90f231e4464f479381fa1e2a3a7c0a50e9d1e4664e87918c3e1e464ac837480fb328403ec4ab00fb08c403ec07d06e51e2e593878b966207923c3cbaf0f0f2cc43c1c9570d8d1e06273878189e6078a3bfcb3b073d1df6887877d8ec2444224bd169092f125c8b34779814a1de6055877981421de23bdcbf30ef706b45fc47798afa1de64ac8c9e894f298c253477781ce1ad229ec53d19411dd61f08c9c8ec32aec3b04345868a10ea3b9cca10ee713543b9cd21046119de52a8676867f0cfc21d4771978a07923b6c42f19291dae023876b80860a823b4cb270ed32f145fb47678ff207923b1c33d03bd1d8655c81e0805700ac3b0c00f19551d5e64a875784521c8a328d0830ca326c484043dda0ca)) (q (ReplayFast.packedGroup 6 0x160c41bc2a719251fc631387f1967a1fc22c8cc9f0b2319242c8c8310b23031c2c0457d967a1fc212dc0a504b7093412dc22704b7096c2b643798f1a32420aecc8b02bb0e9c0ae4041863a010619380418eba010665080418bde01063a58041991601061f88041928601061d38041808205764f7815d906e057664f815d86f205760ba815d991e0576052815d814605765b5815d990e05763c7822680830c9c020c75d00831d2c020c94700830fc4020c04102bb05742bec3a70afb32842bec5ef0afb322c2becc910afb1a6c2becc870afb15f42c8c3c90b2305d42c8c0a50b23028c2c8c4c30b232de464f457d992215f6645857d88c215f664f857d96f215f65d5816682bb1464020c32700831d74020cca1008317bc020c3f100831d2c020c93b0083251c020c9430083238c020cc8f00830a14020c2a70083324c020c5910083323c020c3a700832634020cc8b00833284020c62700833244020c77900832624020c17500831184020c459008315fc020c15d0083327c020c679008301042becd750afb321c2bec57d13231e544c8c5c713230e844c8c599132316ac4c8c56f132315b44c8c86913230b444c8c09b132314ec4c8c52b13231a6464a49898c4e26266458989991e26263bc8989874e26264c6898999422626252898988c2262664f89899aea26262be898982fe26264c8898993121b8a2bec9c90afb2dec2bec9330afb18c42be477981421de664387798f2a1de24c8c45f1323059c4c8c51113232edc4c8c9830a8d2626650898994ce26264c8898989562626092898988be26222c8c75d0b2332842c8c5ef0b230fc42c8cc8f0b230a142c8c2a70b23324c2c8c3a70b2326342c8c74b0b23322c2c8c93b0b23251c2c8c8e30b23039c2c8c6c90b2332442c8c69b0b230f242c8c7b10b23321c2c8c45f0b2315fc2c8c9330b2305fc2c8c13b0b230fdc2c8c5110b2316444c9c167132732544c9cc0b13272ed44c9c88713270f0c38f4327864e264e63a8ca6932332844c8ca67132312d44c8c4ab1323000c2bf498f81ce263e34a898f8792263e3d8897b92f605fa4c6cca1131b10744c6c47501692626650898994ce262625a8989816a262623a89898a22260e64a898390d20df24c0c0bd0e05141e3d78507993e141e35b85078d66141e2c185078c92141e28385808c373024362432998520ca640f832982121c52193c981064f3244193c3270653238c194c31d06530c94194c3290c37186c4c1c85b1307260c26e498587861fa24c1cc8f13070e9c4c1c69513071a6c4c1c3c913071ec44c1cc8b1307321c4c1cca7130725fc4c1c839130724cc4c1c3f713072eac32149338a2a24ce4248260924b2224492c933124b0fdc321461b864a186e18e861b9302186e647861b9922186e193861b91c6186e313861b924a186e3ca861b990e186e653861b92fe186e4a9861b8562186e153861b9926186e30d89838792260e3d889839112260e41c89839266260e1fb86428c371b7c30dc9910c35249665389259922249647189258c4e24964bf8925924a254a4c0cc911303238c4c0c6271303212c4c0c78d1303254c4c0cb3d1303298c4c0c51313031fc44c0c6e113030a8c4c0c8a9192524961588925854e24963f289258fda24966498925932224924bfcbab12f125f623084a492f7117c288483793f620da2cfc6bf0b3f167c0824979967a25e65318bf292e72b5c255491b9222246e48a891b9926246e2c78ca8923314a448cc4f30ad9245e2b789178ada245e294843090df1af4437c0e309bd113606e844d84c21136026884887bb0fdc2b6427f935e160206fc0df04ff09fc1cb409980aa026204fc267013f027c12e42119232084648d83dc83e3245c0f8c86f0421009601281f08897009422640ad90de02b2163c86f058d11264378448866721bc225420f90de083a0f3c86f03cd08ae48b822a815302a4199464590de191219dc91b06750c3648b830c869b24641a6434f92320d3a323c91b0c8d0cd648d833492df245c77b4969922e3be2014c0291e25182e230860b8c16059a04fc09f12d3015c0f149658e2a259647f873492c701ac4b1c7e511d125863c68c9092bf014401b449f97561ad2232c19308cb0f0c232c49f1925059e232864281c7038c0b3c16703c12126424856c8833328420cca91083125465b5895191de09721dcc2ed077332a41dcc91d077324541dccc9307730ee464a494f85261cd2455cc9d11572564455494d8d2a25364608712895f322c257c4af0e49252e4f7894b93e615b2387cca10e1f27b43874949993e25261d68949874e25261ec870e89e32c84278cbc309e10fd60c983f585d20fd634183f587ea252662f8ca892830a2c3d5c3d90f5524fe599860e87c723a429940b1993a02c631183e2813302c404c493998e6329a499c78d03b524c635189318f2a225a380c1d10e0124a64598929867e10c2299c6930a65249e64a89278e56249e6b5872c8a67187436f444791d6111e648844790d2111e34a87128433151c10cc1e104332f1c2234215843208520d4c1a90a6706741b843e5a1060f964da908081830f94060c05f0181053e387814f8a66053e0a7892782d6078219fc4f5067d0dc630e8370924b22a4370491f92aa08da3d5c4ff0ad90bf654582cb981a14da116c80f0f550096014802585fa) (ReplayFast.packedGroup 6 0x3d40d4c1a9059b14dc166c2a7059b30342c441a98bde06a64f681a9993e06a64fd81a9874e06a648c81a9814606a623081a9959a06a656b81a995c206a629781a9891e06a62b881a9812206a64a481a9928206a625681a9876e06a628281a9868e06a63c781a9815e06a637681a983c606a60df88ce8173329c05ccc910173236405ccca10173296405cc113017317b405ccc910173236405ccca70173328405cca590173044c05cc0b903530a4c0d4c28b0353131428940f5992203d646c80f5994e03d652c80f5822603d631380f593fa03d64f580f5850a03d626280f5851603d614980f58fda03d63f280f5966a03d659580f5930e03d607a81a9854e324a07acc9101eb323c07ac8d901eb182407ac7af01eb1ea407ac3c301eb207c07ac0f50353253c0d4c6e103531ff40d4c7450b05044e59e845481730ac405ccc910173328405cc9ed0173327c05cc1a9017314b405ccc8f01731e3405cc8d90173189c05cc0b902272cf43f440f5991e03d635b80f58d7603d635980f5881e03d665680f5875603d645380f5817a03d606180f581ea044e0f081138d42044e5db823681eb302436140b9992202e665080b993da02e664f80b9835202e629680b9991e02e63c680b9994e02e61fb80b993d602e64fe80b994b202e646c80b9808202e631380b9822602e605c80f58c1a03d63e780f5854e03d664980f581ea0b3616e82cd864e0b3616683798dc20de61bc87178d421c5e2a3871798120f0a1bccc9106f3323c1bcc78d06f323641bccbb506f30de438a460d8fca183639a860d966a1836595860d83ae1832089c10f0227044c39a40b9994202e60d480b987ee02e605c87178d8a1c5e56983988173324405ccca1017327b405ccc9f017306a405cc52d0173323c05cc78d0173329c05cc3f7017327ac05cc9fd0173296405cc8d90173010405cc62701732edc05ccbb501731c5c05cc32701730b3405cc68d01731b8405cc0b90e5b0a9c396cc930e5b1ed4396c3c30e5b1aec396c5470e5b1acc396c40f0e5b32b4396c5370e5b0eac396c9b90e5b2b2c396c981114d1c5e648871791b21c5e16e871781ea1c5e1538c92835332840d4c9eb035327f40d4ca590353329c0d4cc91035323640d4c6270353123c0d4c505035311540d4c4ff035306a438bc2e10e2f0b7438bcc8f0e2f1e3438bc3a10e2f1e3c38bc10f0e2f03d438bc2a7192503d664880f5991e03d63c680f5992a03d63da80f58f5203d63d980f590d203d61e680f5903e03d65da80f5878603d61eb80f5981603d645380f58e5a03d639180f581ea205a0d4c3a7035332440d4cca7035332840d4c9fb035327b40d4cc9f035323640d4ca590353123c0d4c505035311540d4c919035313fc0d4c091035301040d4c627035318c40d4c78f035306a438bc44d0e2f0c9c38bc6a10e2f1a6c38bcc870e2f0b3438bc6e10e2f1c5c3f8c7f1115f0de4457cc93115f1c54457c8a9115f151c457c8af12772ed449dc3831277002449dcc091277078c49dc4811277073449dc21d04d10b361f882cd95ba0b3656a82cd8b4a0b3616688378a6e20de3218837908220de5da84648e2f324438bc68d0e2f1a8438bc6270e2f236438bcca10e2f123c38bca590e2f141438bc4550e2f13fc38bc78f0e2f0e8438bc10f0e2f27ac38bc9fd0e2f02e438bc7f10e2f0de438bcc930e2f1c5438bc6bb0e2f151c38bc7b50e2f1acc38bc7a90e2f2ed438bc40f0e2f207c38bccad0e2f0f0c38bc3ab0e2f302438bc9b90e2f229c38bc0bd0d8714dc361cacb0e050c9e648832791b20c9e31383278dbe0c9e37183278b320c9e1f883278e2e0c9e4508326835332440d4c8d90353028c0d4cc87035306a4361c69b0d871694361c6e30d871664361cd170d851fc624787f18a0a1fc615384548f1f1fbc3c7c7e90f1f0a4c3c7c505091d1c5e2d2871785261c5e15387178fda1b0e4508c928d631a54358c74d0dbd1a661e68c948b3f16942cfc2930b3f341c3f2457d82ea15f634a857d8e2e1b7a292c2930a4b0a2c3f243798fd20de64508379854e324a193cd17192501066538041864e01064a3804191c60106020837992fe32420aec6b10b3d010619380418e96010664580418eba010665080418e8601063ac8041928e01061f88041928601064718041874e01062f7804180820576654815d863a05760ae837986f214966478525850a1496292857d8afa1a663cc869999221a6631886998b221a663ca86998f2e1a663c286998a461a66295869990721a662e38699990e1a6611a869998021a660508699992a1a660f2869984ce1a660fe86988afb0e9c2bec8e30afb322c2becca10afb17bc2bec15d0afb14942becc8f0afb32442becca10afb17bc2becc8b0afb189c2bec5910afb171c2bec1670afb30042becbb50afb0a9c2becc930afb0f0c2be459199161646313859182ea16461e487788a4b323c292c2850a4b0fdc292cc910a4b15b4292c63107410de665083798bde0de60ae837999160de61d3837986f214965bc852596fa149664f852592821496230852582ea14960528525815614960518525990e14963c785258a4a16463f6859196561b0a1bccca106f317bc1bcc15d06f3322c1bcc3a706f30de42c8c3a10b23096c2c8c1750b2320e42c8c4610b23327c2c8c9e70b2316443f8c7f1106f)))) (q (q (q (ReplayFast.packedGroup 6 0x323c003c369000f321c003c26f000f1a84003c0e7000f1e34003c715000f189c003c97f000f31c4003cb3d000f1494003c271000f298c003cbf7000f0e94003cc5d000f32a4003c0f5000f02e4003c1a7000f0104003c3a7000f324c003c2e9000f0a8c003c5a5000f144c003c7e9000f0b74003c0d7000f043c003c1bd000f0424003cc95000f0ca4003c0ef000f327c003c461000f0e44003c0a3000f05f4003c471000f11e4003c47d000f0324003ca05000f0334003c0cb000f0454003c0f3000f1b14003c213000f1974003c733000f23f4003c3d7000f001c0a5c2cd02970eb40a5c3b5029714840a5c03b02970a0c0a5c1f702970c140a5c76b0297054c0a542138cbe084e33182138caa084e3358213852e084e08f8aa481e70424079cc9301e732a4079c5ab01e7302c079c8ff01e70ddc079c1e501e7229c079c53501e7001c079c65d01e707dc079c65f01e7084c3e140c99416032650480c98cd203261d180c98cc2032632a80c98ede032614b80c9823e03260af80c9954a032637080c98d8a03263b280c991fe032606480f38cba229a077cbab01df1e1c077c1e501df11ac077cc0b01df271c36240d394c6034e64880d381a603be26280ef81a603be14280ef994e03be05c80ef81ea03be06980ef863203be14980ef834e03be64880ef91b203be1d380ef8c4e03be64780ef851603be29280ef8fda03be59a80ef965603be21f80ef929e03be15b80ef849a03be30680ef8ece03be19380ef875603be08380ef992a03be41c80ef88be03be23080ef887a03be36280ef993e03be5db80ef93ce03be24880ef81de03ce1538c9281df327c077cc9101df2364077c62701df1824077c58301df141c077c6e101df1b8c077c0ef01e703cc13fc0e704ff09fc247c17f091f21740f0443f992210fe5b0843f8d0210fe1538c92864f323c193c227064f09342be42cd92ba0b22069c0f501a702e4069cca701a73244069c8d901a70104069c3a701a7189c069c0d3059b0b34193c3f7064f15b4193c505064f13fc193c379064f0c9c3f443798f1a0de6318837985c2323a193c1a7064f0a9c193c5b1064f324c193c8b9064f327c193cb5f064f2dc41e142cd97320b365b582cd91de0b3664782cd85c20b3631882cd89921dfa069c0b901a7069c069cca701a73244069c04101a7034c166c799059b1e34166c795059b1e5c166cc8f059b321c166c2e1059b0284166c5a5059b099c166c2a7059b064c166c1c10353324c0d4cc8f03530b840d4cca7035332440d4c8d9035332540d4c86903531a7c0d4c22903531c8c0d4cc0b035330340d4c3c3035305ac0d4c54703531a840d4cbb70e25034e05c80d3994e034e64880d391b2034e02080d38352034e06982cd83260b3619882cd85ba0b3615382cd992a0b3664982cd97560252078d17301e310fc10340d38082034e64880d391b2034e65380d38172034e07a80d38352034e07880d38c4e034e37180d3834e034e06982cd992a0b3616e82cd83821692164cb3505932ed4363427f950e09fe4d6870281a73244069c69501a703d4069c0b901a7329c069c8d901a70104069c27f01a70cc4069c2dd01a70a9c069cc9301a705ac069c09501a721a4069c7af01a71ea4069c7b301a71ed4069cbb501a70794069cc0b01a509fe648827f994e09fe46c827f817209fe07a827f8d2a09fe073827f834e09fe13f82c98e2a0b265da82c9854e0b2664982c98e3e0b261e182c98f5e0b263d982c998160b2606982c985ba0b2616482cd908a0b360bf82cd993e0b3605282cd8f6211aa069c0d3059b069c166c3a7059b1c8c166c42b059b164c166c807059b1fe4166c0ef059b32b4166cc8f059b279c166c8350b2109fe648827f90d209fe1538c9282d7324c0b5c8690e3d03c6078816b854e324a078c0f102d71b240b5c0d302d70e9c0b5c6b702d7069c0b5cc9102d723640b5c62702d71ad40b5c59902d72edc0b5c86b02d721a40b5c89b02d722840b5c8a502d7151c0b5cc9502d70b740b5c5a502d713240b5c2e502d71fa40b5cca902d714140b5cb3b02d710f40b5cc0302d715bc0b5cb8902d7159c0b5c72702d730ac0b5cab702d72ae40b5c16b04ff0e4413fc58104ff1bec13fc0bf021906a605c81a9834e06a665381a9992206a646c81a9808206a631381a98dbe06a637081a981ce06a634a81a98d4206a60d4827f991e09fe170827f8f6209fe2d2827f82fe09fe153827f832609fe649827f8a8e09fe0e08982835332440d4c8d90353189c0d4c6df03531a840d4c37103531b840d4cca7035301040d4c1a904ff327c13fc9f104ff279c13fc2a704ff324c13fc6b704ff1acc13fc54704ff2a1c13fc27f059b160c166ccad059b210c166c4c90fd909fe64f827f8c9209fa086c583021b32b4086c10d0fdd06a665381a9992206a634a81a9990e06a607a81a9817206a60d381a9874e06a623081a9814606a60ba81a985ba06a60d482cd854e324a15bc0d1056f035c11341a9992a06a664881a991b206a615b809481eb02e407ac1a701eb329c07acc9101eb236407ac62701eb296407ac9ed01eb2b7c07acae101eb2b5c07ac6b101eb044c07acc9f01eb1b7c07ac6e101eb0dc407ac46101eb039c07ac6a101eb321c07ac0a301eb129407ac2e101eb0b7407acc8f01eb325407ac78d01eb) (ReplayFast.packedGroup 6 0x782259c75d09673284259c433096729a4259cd59096731d4259c77b09672eac64844ad993a12b63ae84ad994212b603c84ad9a4212b63a584ad991612b66ac84ad994e12b65bc84ad993e12b623084ad96f212b65be84ad991612b625684b386ce321a083cc9d020f1d74083cca1020f01e4083cd21020f1d2c083cc8b020f3564083cca7020f041c259cb7d09672de4259cc9f09671184259c4ad09670d9c64341b383660792083c74b020f1d74083c75f020f3564083c079020f32740834427826e05f220dc0a502f90d4e1aa835381ea0d4e86183218c7a0c861a9832190f6421a12dcbc70529041e6508107884e041e20d81079a42041e219810794d2041e6458107994e041e63a81079096041e083825b82ce096e1cc825b8ef6096e5f9825b8a0a096e599825b9672096e2f1825b8722096e64a825b8a22096e648825b8a32096e3c6825b81ce096e12d817c820f329c083cbab192101e664e80798eba01e63a580798ebe01e66538079864201e664f807996f201e6259807881f303e4083c1070e69159664985659222140e2a3871e8597329c165ca87059512ce65084b3991612ce65384b398ea12ce64884b3975612ce0b384b387c20682239c17d08e733dc2524391981603320d0cca1034312cc0d0cd37095501e66538079864201e664f807996f201e66ac807998ea01e66548079992201e65d58079873601e6600807980f206863c681a18a32068642581a18e2a068636a81a187221f9203ccca700f331d403cc75d00f3328403cc32100f3327c03ccb7900f31d2c03ccc8b00f3324403ccbab00f3059c03ccca900f30e6c03ccc0100f3300c03cc64300f32a6403cc1a100f3327403ccd5900f313dc03ccc9500f31d7c03cc36700f3321c03cc07908e70b74239c27508e70f84239cc3d08e71594239cbf908e71b5c28c41a1993a06866ac81a186ce068664381a180ce068664881a19756068665481a18eba068665081a18ebe068663a81a1926a06860aa81a187c2068628181a18aca06861c381a18a6a068619e81a183c2068623981a181c206860d0839c80f331d403ccbab00f3328403ccc8b00f3059c03cc57d00f305ec03cc14100f304e403ccc9d00f3019c03ccca100f30f8403cc4b300f3140c03cc35b00f30e1c03cc0790ec515f6650857d991615f60b3857d993a15f6072857d998615f60bc857d8a2215f60aa857d87c215f6281857d80f20d6a29acbbd0a6b29245fc41a1995206865dd81a18e5206860d08bfa8a5f089c297cd0f106111de63a8477877211de0e0827486430c84425447388ee11ce239852f8ec214be00181de87a3300c0f0436799220d9e5d583678f3a0d9a190c75f06431d2c190cc8b06431d74190cc9d0643237c190cca106431184190c3d1064312cc190cd37064332a4190cd590643329c190cc75064314bc190cc9106432eac190c6b50643039c190c69b0643321c190c0a306431294190c17d06430c8429accf70ed914be3c68c908a4b329c292c81f0a4b0794292cc010731132665384c998ea132665084c98992149665485258bc6141e45c8ca089933284264c4c90a0f17ac45c44c9994e13265d584c98ef613265fc84c9903e132661e839a891731fc24543b38a5a0eca248cca109230f84248c4350955123e38e848f82be1c7a21fc8e90dbd0fae65083eb87d612aa1efcc6310510eae31383ab8c1a1fb21d1c293074714941c8c7ef072304241de434f99420d3e52c834f8eba037a1a6c2a719250cee54a8c8a8673449419cc34f22d5006e643801b856a006e00d8442862f0c5c4b7432987b23282058c375016302c4194c347190d0c9e79983278ff63cc207ad0c501eb0cec07ac64701e906a60d4905486331a6464943058c3a0c16313830580c6321a166c69703c10ade2f682b7993e0ade47582b785620ade15382b799260ade64882b784de0ade13882b786d20ade1e182b78fea0ade3c682b781ce0ade64382b7879a0ade64a82b7856e0b361ef82cd8fd20b3631388cc856f322c15bc2dd056f327c15bc505056f10f415bcc9d056f0f4c15bc337056f12b415bc56d056f119c15bc293056f0c8c15bc607056f211415bc629056f1f1c28842838b9602d213fc1bd04271f9c109cd5f0fd106a64b8905282a729040a9ca4d03c1052e6ab86e6822b223c08ac339190d03d6893834c819b3244066c0cd03c903ce5e18bfe81df07e465440df8dbe037e06f86e081a73244069cbab01a7092c069c8dd01a5035e7c280d79f0e035e3d180d790ea3252069c7e30e2903361ce80cb90e21c52064cc9301931c7c064cd710e3502e637080b99aa61b8a020cc73008317c465040079922001e46c8007994e001e05c8007800e01062f780418bd201064bf804198ba32a2003c0b9000f069c003cca7000f3244003c8d9000f0104003c0d3000f25fc003cbab000f3174003cca9000f001c064c2e101932014064c19301930ba4064c1c10193324c064cc9501930f34064c86901931e64064c78d01931e5c064c71301931ec4064c1a90a89001e653800781a6001e648800791b2001e5d5800794c6001e59e800797ee001e05c80078082001e3138007991e001e3c680078a4a001e38a8007800e032604a80c9914a032664a80c98dc2032616e80c983820cc2003cc91000f329c003c0d3000f2eac003c8d9000f)) (q (ReplayFast.packedGroup 6 0x10cc019c6cb00671bb4019c3a7006700cc0aac0450341042e63a810b9922042e5d5810b80e6042e079810b8b56042e531810b992a042e154810b9832042e332810b82aa042e085825b8f16096e5ff825b97e6096e12d841b873a106e408841b978a106e13a841b854e324a12dcc9104b7325412dc29d04b715f412dc0e104b501ce2d5807398ea01ce6508073992201ce5d58073991601ce531807386ce01ce6438073895a01ce0b3807383ae01ce605807383a201ce64a807380e6106e20d884a82ab31d40aacca102ab32440aacbab02ab322c0aaca6302ab0d9c0aacc8702ab12b40aac16702ab106c425412388e6322a039cc9500e731d4039cca100e73244039cbab00e7059c039c36700e7321c039cca900e7298c039c0e700e71ddc039c0e500e70364039c3fd00e7145c039c29d00e701cc091c8150247178c091c41f02470554091c2310247327c091c3a702472a64091c6dd02471664091c36f02470bbc091cc93024716ec091c54702470784091c12308ef2f1c23bc98b17fd01ce64a807398ea01ce6508073975601ce0b38073995201ce13a807388ee01ce2f4807385ba01ce0aa8073897e01ce039851084ff329c13fcc7504ff324413fc74b04ff1d7413fc75f04ff356413fc07904ff298c13fc14504ff0d9c13fcc8704ff12b413fc39b04ff16ac13fcca104ff2eac13fcc8b04ff059c13fc64304ff034c13fcca904ff24d413fc2ed04ff178c13fc27f0b43075c2d0cc0b0b4332542d0c41b0b4303942d0c0d90b43145c2d0c4d50b430dbc2ccc3a50b3316845fc441b9916106e20d8599909a1666252859981421cc220dcc8b08370b7c20dccf70837106c209427f8b5609fe650827f992209fe5d5827f991609fe0b3827f81e609fe478827f992a09fe154827f983209fe332827f84fe16663c4859884ff324413fcc9504ff0a7413fca6304ff1e2c13fcbff04ff2fcc13fc89d04ff324c13fc29504ff038413fc2ab04fd18363c58bfe81e73244079ca6301e71c54079c71301e71e24079c39d01e71a34079c6a101e71e2c079c0f303c112b664884ad975612b665484ad994212b664584ad98ea12b65b984ad96c212b65bc84ad993e12b62f184ad88c212b620f84ad87b212b605184ad88e212b623a84ad82ea12b633c84ad82fa12b667b84ad992a12b606684ad8b861dea019c61f006718ac0194427a0d6109e448867086ab42341aac355084f0c84256408b9916022e655808b8116109a2cecca10b3b178c2cec56f0b3b08c42cec5410b3b14fc26d458988f232aa0d0c98d034332840d0c57f034306842c4c2310b1311c41b944c98b561712074c0e90b3912ce64984b38a8e1c6a1c9c6ed072735d4354427f94c609fe59e827f8c4e09fe1c9827f84fe2ffa147cca1051f322c147c0ab0ea1034e03c80d38e96034e6ac80d38ebe034e3ae80d392c2034e069828f99420a3e645828f994e0a3e63a828f99220a3e5d5828f851e12ce0b284b3981a12ce32184b3992a12ce5bc84b3993e12ce230860c851f329c147cc91051f2eac147c715051f31d4147c18d051f147c147cc9f051f20e4147c60d051f3254147c8710991034e03c80d39ab2034e4b080d38b82034e0a280d39952034e53180d38eba034e65080d38e96034e3af80d3994e034e63a80d38b12034e0c680d3993e034e31480d3992a034e32980d396d6034e5be80d396c2034e2f180d381a60a3e4a0828f851e12ca329cca70ca731d4329c39b192118a66508629991618a62308629994e1836648860d86ce18365d5860d8b02321a2c4c9610b131d742c4cca10b131d2c2c4cc8b0b1335642c4c75f0b13329c2c4cc0d0b1332542c4c5890c1b2de4306cc250c1b327c306c4610c1b1604306c367190d1626653858982ca162663a85898c8616265d58c908993329c264cbab0993298c264cc8b099331d4264c39909930634264c81f0993327c264c77b099316dc26444ad81e212b644a84ada18603d20c6c18d194d05166538145828a12b65d58c90851f0a3c13a418d96f206365438536828b05140c6cc95031b01e40c6c75d031b32840c6c74b031b322c0c6cd59031b1d7c0c6cca7031b31d40c6c18d095b0e64256c167095b190c256c165095b3004256c4ad0b131624306c78b0b33322c2ccc3670b331c542ccc6b50b33321c2ccc10b0b33039c2ccc4730b2302942c8c0a10e651626531858998ea16265ff8589977a15f62be8c90895b298c256cca7095b31d4256c4ad0b132ffc2c4cbbb0b130e7464844ad964e12b61ce8c90831b05140c6c079031b298c0c6c75d031b1d2c0c6cd59031b1d7c0c6cca7031b31d40c6cb61031b12b40c6c18d0b1316242c8c39d19211626650858996f2162664f8589991616262308589992a16262c0858986ce321a2c0cc8b0b031ddc2c0c0a308e5051603c814594c605166ac8145994e051663a8145980a05160a28581873216065b9858196c216062568581831a0332259c5eb0f5512b65b084ad903e12b63c58652828b329c0a2cbab1921041e09d814480f3329c03ccc9d00f301e4083c4b3020f3274083c75d020f3284083c4ad020f041c2c0cca90b0301e42c0c4330b0335642c0cca70b0316042c4cbab19211606653858198ea160632185818732160629a858182ca16066008581992216061ce857d8d6a15f6070857d8d42) (ReplayFast.packedGroup 6 0x323c184cb3b0613189c184cd1b06131a54184c25b06131994184c6b506133284184c86906131e64184cc9506130b6c184ca63061302e4184c6df0613226c184c8a106132294184c74b06131f9c184c28706130cc4184c26d061332a4184c2eb06132044184cc9f0613247c184c54706132e8c1844811991e2046053881184ba20461fb8811994e204662f86428ffb30243fec6f70ffb060c3fec3c30ffb1c943fec7e70ffb1d2c3fe480d9812203637b880d878620362d28807850e1f9a400cc9110032eac653413b827620061be8801905a15fa3fec287066118b61f8862d8c5a1b8220ccca10833296420c420b87e2082e10580df834e037e31680de8ff70b843fdc5a50fe30fc43f8c62d0dbd096e52c825a8def303437bcc030ded1f8e64887e38d2a1f8e45183fc873f2cec1cfc84f073f1e341cf47d38d5e12d21f3cc8b07cf2a7c1f34731844e1cc607d87308f8f42f43e3c3a721750d3e650834f84b60d3e313834f99160d3e003834f869e1f1e06f87c787e216923e0ca63036d1efe16d87bf9076325238dcbd10e351ef62cc8c9c8f7732843ddcc730e0d027604e83ac8387190c0e1c1c30a3d1ed665387b58a3e1ed66be83988f67200465347afa0b61ebe31e87afa0ee422a3d5cc970f57318c39d47a3994e1e8e63d8642869f234c1a743cb917a0f2a203c407194d1c8634c87218e4205f23d0cc950f433f7c3d0c3271019086617482198432324a1c1cc930707062c1c1476f992a1dbe1eb876f8ede215a3cec01903c51e3e0d387d28f1724e43c4ca5d17e51e1e1ff891e88471eec211c42304591dfe01c877f997e00c20aec15d0dc11dbe0c1873888072da4653432b87e20cae143832a85e32354178c76d05e30bc43e0415782ae0b421dcc699077311841dccc9f062b100c65342f1862a0bc61f882f191aa0bc663482f18e760bc63b682f1992a0bc649582f185e2324a189c31307730a1c1dcc3b904e91db61f8876d862a1cda24fc8e5093f324424fc795093d09fe52e827e8ecf31ec3b3ca910a6d1d961c98c9c8ec71a8448f43e78cae1af21d3c3a707cd1d7e52e875f85ea1d7e2f88ca081bb323c06ec0ab01b91d463a589528e9f10dc3a7ca6119411d162198745993a189a246c48d191d00566478015850a0372007c00f002b0054655472d951612ba28ec51d19411c9e1ff86bc8e3b31ec1b14717814e327a376d06d0ddb224483546c78d8e3252373cca70dcf2a14373cc030a6d180e64a8603981a180a365c5110d97077c365cc950d9704ec363cc050d8f24542154383978a0e0a361c1930b49108e6458423884612ba358c4310d6315bc358c8b30d6313a442946a78d322142352c837194d00a60148f2a8d4700a479440a9815225a234cc839194d0fc63af83f187e2325a344c2a7192d19c63df8c8e8cd71d9c64746158c2a322a2e1c5c31941114e2298c8a8cd323644bf43df87be329a164c7970591122e2458c9685fb0bf46534665929a3242330c6270f79170647385c08afb1e5c2be465f8546325a126c287049919764228c8a8cab1e643a742378d4e08de5d882368ca70a7416b4427a0e2109e8398427884e41b2127c249049f093c315c59b0ae918a61538c9686eb04fc5fd41358d4a04d609a83748ba31a542e8c4b5121d121664384858d46121631184848b7f324c2d0c5d50b4334642ed45998bd622da254c9ed095312a457745078a0e325a2becb710afb255c1644355a0be0d5682d8355a0ea0d568388355a1220d52200caaf0801141e42d850791a20d8a266c5eb0d1112b608a84ad8b7e327a229c74b08a71a5435e429398ea114a143c28705270a4c64b448f9916123e3a686bc86f72a541bdcc8b06f70b7c1bd4477992e11de3ae8473992e11ce488873688372cf420dc8e517e50fb628283ed966e0f720b2c3a502cb16ac0b2cc3d02c90d9e64b83678eba0d9e473836284ff1d7436f425b8c4e096e46c86b082cb32a40b2c2ed06dd055664b8155918e055648e87368297052c36f4145991e051605382628253329c094c40f0c85042e654810b86de042e6a185d081b7036c2b640f3891e03ce1f6871e81b7350c2b940d38736034e0b2864280f3329c03ccb7900f32a1c3214073992201ce073807381b601ce41786b48067329c019cc7500671d2c019c75d00671d7c019cd590067322c019cca1006701e4019ca6300670514019cca90067034c019cc9100670d9c019cbab0067321c019c4ad00670e6c019c6430067059c019c27f006701cc019c03301e71ddc079c0e501e70364079c39d01e7145c079c77b01e7177c079c5b709a900ce3a580338eba00ce3af80339ab200ce039803394c600ce1b38033990e00ce2568033995200ce085803398ea00ce6ac8033992200ce5d5803381e600ce3ae8033994200ce3a58033991600ce0b3803386ce00ce643803394c600ce3af803390e200ce47f803390e600ce3c5803397fe00ce5f980338bbe00ce01981298b8204a62be81298d6a04a62c88129978604a60a881298daa04a60be8129819a04a636381298f0e04a64ae8129993e04a62838129886604a63548129874e04a60d08129899a04a60228129997a00da019cca10067177c019ca630067322c019c7a100670e74019cbc3006706ec019c1e1006704a4019ca990067327c019c0a30067141c019c17d0067))) (q (q (ReplayFast.packedGroup 6 0xc2613783098d6a0c2638983098f2e0c264348309992a0c2618484858d7a1216229848583820cc2184c79906130a14184c0a506131954184c54506131a7c184c3f70611120664884818f0a180219cc52d06730f6422641dd9922077600081dd9916077665381dd854e077664981dd8d2a077647581dd83ba0ce616d8339992a0ce643483fc83bb32440eecc8b03bb1a540eecc8f03bb2fac13741b9990e06e63ca84848003000465341ad96c606b65bb86c2803b0ad400ec01d088505c61708171834e05c623083c8800323ac000c2a700030ce4000c0e700033244000c69500031a6c000cc87000300040b8c0cf02e3028c0b8cc9302e32fac0b8c3cd02e332540b8c10d02e331cc650414fa21e053e2009110821b069c086c4610245033e3c680cf8602033e2968c8e817f1bfc64a4001992200061538001992600064758001800202fe17080bf85ba02fe64780bf992a02fe3c680bf97d60252000cc910003327c000c57d00030ce4000c69b0003321c000c6a100031a34000cd1b00030a9c000c8eb0003000405fc799017f1e1405fc78d017f222405fc883017f131405fc301017f323c05fc3f7017f14ac05fc0a1017f099c05fc0bf019f0874067c38b019f07f4067c1e5019f033c086c6c5021b1a64086cd83021b0d7c1e440cf8b56033e6c780cf9082033e2e280cf8b1632a205fcc93017f325405fc0bf019f3034067cc0b019f151c067c1e1018b0f0c062c71b03c902fe36280bf8eae02fe6c180bf86be0cd2000c2b100033244000cc9f000315f4000c2b300030ce4000c6a100031a34000c0070003189c000c2a70003324c000cd1b000323ac000c6750003186c000cc95000321a4000c3cd000330a4000cc2b00033084000c48100033284000ca590003000405fc3f1017f18b405fc70f017f053c05fc6b3017f1adc05fc547017f05c405fcaab017f249c05fc42b017f02fc062c8a9018b0434062c0cf0fdd000624080019942000664a80019926000643480018d36000664380018d42000634a80018d1a00060738001866a00063918001885600060628001835a00066478001814200060bf800186fa000637c80018a8e00060f0800181e600062b180018dc200060a6800182a200061e18001837200063ad800183ba00060008582835b324c0d6cc95035b21a40d6c7230359120664a8481992612064348481834e120619a84818e46120621584818276120664781ad8ff206b61eb81ad890206b61e181ad835a1fa209dc69b0277321c09dc6a102771a5409dc68d0277039c09dc0a102770f2409dc13b02fd186e475861b8562186e159861b9a36186e153861b9926186e19c861b8cea186e648861b993e186e2be861b8d1a186e313861b8f06186e172861b97d6186e3f8861b8ff6186e0d3861b8b4a186e4a2861b928e186e38a861b8fda186e340861b9142186e370861b896a186e543861a8ff731cc65047f199221fc62be87f196be1fc63fa86c28f07317465446c3887a261233ac2b10ceb23ac33ac2870a250ce6158833991d60ce619c8675992219d62628675850e144a19cc339194d191e21e86478fd2191e3c183c2867323ac19cc2b306730a9c19ccd1b0673137419cc9470673324419ccc930673189c19cc7f106730ce4323c8690c8f3254323c2dd0c8f07042d24611a0ca184683c8611a0f6184683586119122417a259c4b511590e7e230828e86f7099c1bdc2c502f10ce65f58712866b24f4361430990d20c2664a83098d8a0c261c5830998121842180c4c506f10bae25a82eb8f0e0782105c64704170cd4105d1270671056e400815b8562056e159815b854e056e649815b9a36056e475815b8612056e0ad8ca681bf0fc406f415b8d32056e1b4815b990e056e2dd815b9922056e1cf815b991e056e59d815b8c4e056e38c815b9916056e170815b800e056e050815b8416056e259815b900e056e0bc815b8792056e252815b8602056e35a815b81ca056e434815b8f32056e64a815b86f6056e33a815b9952056e175815b974a056e142815b90b6056e0ad87fa8e332a2c38cca9d0e3312d438cc547017112ce62f84b3995212ce63b84b38d3212ce1b484b3990e12ce2dd84b38c4e12ce64884b385c212ce00384b3841612ce33a84b38e3212ce54585d086132004184c8eb06130ac4184c2b306130da4184cc8706130a9c184cc9306131fd4184c5bb06133244184c39f0613323c184cb3b0613189c184cd1b06130c24259cc8b09670b84259c00709670284259c8110967329c259c20b0967201c259c82f096731e4259cc7709673284259c67509671184259cc9f09671b14259c57d09672034259c4b509671d8c259c54709670784259c6e3096707ec259c0e7096715fc259c17f096704e4259cc95096721a4259cc0b09670f0c259c1e509672f442594675991619d605086758cea3242417c627105f2cec417cc91105f0e7c417cc8f105f322c417c2e1105f201c32148178282205e28b881783be20562c6836e8ceb129433ac1790ceb0c0433ac03f0ceb039433ac8690ceb19d440ac141192920466488811873e2046647881199162046170881196762046313881199522046653881198be204632188079026201e403890a86132004184c8eb06130ac4184c2b306130da4184cc8706130a9c184cc9306133244184c39f0613) (ReplayFast.packedGroup 6 0x6b606b81ad9f3e06b610881ada11e06b682481ad8c7e06b631c81ad81ea06b616181ada18606b62e781ad8c7a06b67d381ada11606b67c781ada0ea06b622881ada0be06b679d81ada0aa06b679981ad9e6206b60dd87dc802b00540d6cc87035b23ac1b4413b8a0a04ee59c8898802b329c00ac015027716ac09dc13b035b06b464e43198d320c66548822c835b329c0d6c329035b071c0d6c2850359071e47581c79922071e68b81c783820c620d6c8eb035b0d7c0d6cc8b07d9005665380158b56005609d8015993a005664880158f3200563c680158f2a00563cb8015990e00561428015835a00563ca8015990e00563c680158f32005665380158b5600560e38015802a0d3e64f834f869e1206645848186f212061fb848186be0e6a0d6cca7035b23ac0d6cc91035b0c2c0d6cd17035b07040d6cc93035b06b4240cc95070721a4389434f994e0d3e2d5834f86520d3e49c834f98ea0d3e62e834f99420d3e654834f953e0d3e362834f87ee0d3e32a834f91660d3e2e4834f86620d3e34a834f86be1af200ac0a700290ca63da83298a3e0ca634c822c838f329c0e3cc71038f0e6c0e3c7b5038f1c5c4a841ad991e06b664881ad992a06b664981ad90d206b60d681c78706071e39181c78856071e3b881c78fba071e0e3832984ce0ca6362832981420ca63868c8a82770ca409dc8eb0277324409dcca7027716ac09dc13b069f0a1c1a7cd07069f1314289413b992204ee64a813b994e04ee000813b94c604ee475813b869e04ee639813b98ea04ee62e813b994204ee654813b890204ee645813b86be04ee0d3813b832604ee68b813b992604ee3b4813b879a04ee434813b8b7604ee23d813b87fa04ee09d84858d4212166478485843212163cf876e8903298c240c8eb09033244240c695090309b4240c5a5036d0d3e000834f91d625e2194cc9106531364194c34f06510d7e639835f98ea0d7e650835f834e1692089ca630227144c089cb3d022725e4089c6270227044c1afc94506bf0d7c2cf43ed89023242194cc9106530004194cca706530704194ca63065323ac194c4850653322c194c4b306532fcc194c39b06531ed4194c51f06530fb4194cc9f06532a5419444b3992212ce53184b391d612ce63984b398ea12ce65084b38b4a06da242cca7090b0004242ca63090b23ac242c48509671694259c1a7096732840894485994e12161238b3c89031a5435a434f91d60d3e143834f9a0e0d3e262851283bb21b4389415b81e21032000cc91000323ac000c00102b7056c0eec2dd03bb0b6c0eecc8b03bb323c0eec1dd069f1a54137415b9922056e153815b9926056e64a815b90d2056e0ad834f99160d3e332834f9756329a184ca9f0613208c43e415b8002056e153815b9922056e649815b992a056e475815b85c2056e647815b994e056e3c6815b97560252077c14d03c1000647580018562000615980019a36000615380019926000600080ef82b603be077830999220c265d58ca68393162c2e241ad832606b648885a482c3329c0b0cc0b0a6d03be31380ef800e03be06f80ef992203be1b480ef8fea03be2dd80ef990e03be0778161991e05863c6816184e2058604a81618d6a05863bb8161992a058635081618612058664f8161835a05863238161869e058634c8161894a058642681618b2205862a48161839205860eb81618326058617281618ace05862988161829a05821a7cc9f069f0c5464743098b020c2634c8309994e0c26321830983860c265b986c281df16ec077c62701df001c077c0df01df3244077c28501df0c24077cc9f01df298c077c0cf01df1ad4077c71501df1a84077c3c901df05c4077c86901df1a64077cca101df1c1c077c34f01df03bc64a430986d20c26643830981420c2614283098fea0c263138309800e0c2606f830999220c2618484818792120634c848081df0b940774481994e12064928481838612062be86c2861316ec184c62706133244184c6b506130c04184cca706130fdc184c64306132a1c184ca990965056e000815b82b60c26158830985660c26313830999220c26153830999260c2668d830991d60c2664583098d2a0c2612d830989020c2665083098612121613884858d6a12161b484858b76121664784858f2e12162628485990e12162428601993e18062c1860187fe180617586018a3e180665386018386180621e87fc8b07045c2c1c11f0965140e65385039926140e0c985038d4a140e37b850286133244184cbab194d077615881dd854e077664981dd8566077664581dd8002077664781dd994e077647581dd992207763c681dd8c12077634a81dd8902077631381dd976a07765db81dd8e32077636181dd896607765b081dd981214da000c15b00030acc000cc9100030a9c000cd1b000323ac000c00103bb322c0eec69503bb329c0eec1dd06130c242c1cc8f0b072fac137430999220c2664583098d2a0c26313830999260c2614283098612160e2c186018d5e180643686018dd218061f88601866a180638f86018fc6158a2c1cc910b07096c2c1cca10b071a542c1c6270b0712cc2c1c4b50b07045c2c1cbb70b0709bc2c1c7870b070da42c1cc9f0b07321c242c0a706710c26142830999260c26648830999160c2634a830989020c2612d830999420c26545830997d6)) (q (ReplayFast.packedGroup 6 0x4c60f081318a8e17e2027c161009f325c027c4fb009f013c098cd550263329c098cc7902631db4098c27502632154098cc8f02630f24098cbab0c15013e650804f98fa013a096c2e9025b324c096c1e1025b151c42f404f9942013e0b0804f9aaa013e350804f8d1a013e027812d891a04b60c9812d825a04c6172813185d204c664a8131992604c6434871e825b3284096c9f5025b1a84096c68d025b32a4096c239025b2a44653404f9942013e4fa804f82c2013e6aa804f8d2a013e350804f8d1a013e073804f809e04b6654812d85da04b6323812d85ca04b6174812d992a04b6649812d90d204b6096813187e204c636b81318d9204c6252813182fe04c62b181318d3204c63838131829a04c60f081318dfe04c60b6847a825b0b94096cc95025b0ba4096cc93025b21a4096c2ed025b3284096c9f5025b3554096c6a1025b1a34096c131025b04b4298ca430a631aec298413185d204c664981318d0204c6385813182621d6e3f9847a8e3f324c38fcca10e3f27d438fcca70e3f2da438fca910e3f0b2c38fc1e10e3f151c38fca430e3f158c38fc14d0e0d191e3238c968bf32f3c2b145318f6e158a0d6cb390f1505860b081ad994e06b62d581ad96d206b6638839a822b04540d640d781ae1e82213c115084d0c5e298831683e314c40f841e78a62079a10bc531042d002e08a800a858304541604579822a17e215cc0d705710096012857981ae15e238dc0d71f1d1c6608a90488e2f1f1c860402980523d0a054c0a91e1d1c3e0148f448df3035c7c946b781ae3e5a359c11520951a7e08a904c8ceb1f1c86145578f8e43122a4c0a91e19013e650804f93ea013e073804f8472013e02785498d3215261f884a4891b123464b4481994e12062d5848196d214da0b0c161090331c465344039952100e22f84038d6e15fa05fce83017f1e9405f416182c2100e64b84039aaa100e34a84038d42100e346840381ce100e2ab8403834e100e24084038cea100e25284038792100e2018549814a152233acca70ceb2da433acbab02cd12062408ca68aaf155c33ac68d0ceb1a8433acd550ceb328433aca5d0ceb328433ac9f50ceb329c33aca910ceb1eec33acca70ceb2da433acbab0ceb0e2433ac35d01df05b4077455782c2155e64b85579a36155a268cc8709a30114268456584ba15960ec838a8aaf32842abc9f50aaf1a842abc68d0aaf329c2abcb690aaf2a442abc2390aaf14dc2abc6810aaf0fc42abc6d70aaf16942abc7070aaf10042abc5570ba905860b0856598fe159635085658d1a1596653856596d215965d5856581a615960f08565949215961258b38891700cc245416182c2159663c8ca6809f3284027c9f5009f1a7c02741618cea05866aa81618d2a058635081618d1a05860738161994e05865b481618c8e058637c8161834e058615381619926058626181618d660586252816182fe058634c81618c16058622f8161910e05865da81618d96058664a8161859605860b0856587861592261c0a509871ec426146f9994e1be65b486f98df21c3e052870f8f62130a37ccca70df31a3437cc6a10df3191c37cc6950df3039c37cc5070df30fc437cc4a50df32eac30546b38d2a1ace35086b38d1a1ace07386b3894a1ace0bf86b38b8e1ace30586b388b21ace22f86b3910e1aca323cca70c8f3284323c9f50c8f1d74323c6470df32a443404675994e19d62f58675994219d654886748d3f04b434fca4307b518f6636863d975618f629a863d83c218f6543863d98061a7a240c4810c7b17bc31ec5e90c7b2a1c31ec63d19511b2e65486cb8272205a35bc51710291ace60186b3905a1b2a357c97b09491a8e72680ac8d3f2da461c46818e161a06098868182da0782246c75d091b3554246c7b1091919d6642867593ea19d652e88f28c8f329c323cb690ecd18f65d5862d8a6a0782240c5ef090317a4240cca7090332a4240cb6909030104240cbab09030e241b5c53507a108e60fc8239809e08e636b8706809f08e4650404d809a013e02782d6847331ac43c421199420846643821183f208461ed8211872e084664f8211847208461b58211866e0846216848083bb32440eecbab03bb230c0ee40f58f8e03d683280f5a0c203d683d80f5a11e03d631f80f5844203d607a8211842218b6861862d8dda1eba30dca57083518360d2860d833232aa304c46119410d4e3e383528c03323c300c0ab04c10f2e1e58c908b0f0e9c2c3c69912e50d4e84683528a97322c2a5c6570e2112b622584ad8afe09aa225c4750a950d062c38341920a324a012c029004b112c012c341004b3254012c025095b0c9c7a6434180520d062258341804a0d061128f4a805302a4014c02906833c341a0c341095b324c256c6a303df07bc78b434181520d0601483419e1a161206bc0d7192104562568115993a045608a83418682327a225cf43089517265d786b489df13bc64b459f98f2167e42d81aa8b03069c2c0cc970b03238c2c0c84b0355159e1fb839a8ac3298c3064145991e05163cc8145828a158605385619a1a076a054c0a90a633b1c298c3f11d89025664880958f1a0252259c1e10967151c259ca430dc1121652181e0868315841a0c341190d120601b8481808a077a1a7cc91069f21a433241ad8f8e06b683281ada0f206b632081ad9922) (q (ReplayFast.packedGroup 6 0x4c20f4c4bd07b905260ea8149992e052634681498d4205266aa81498d3605266438149805e05260498149994e052665081499522052620c8149993a052627e8149829207a665481e982da1a120eac1d503d30c740f4c02f03d3329c0f4cca103d31d740f4c68d03d31a840f4cd5503d31a6c0f4cc8703d3024c0f4ca9103d30d8c0f4c28703d31a140f4cca103d31d740f4c41903d332740f4c4fd03d32a440f4c3f703d3297446b41d5805e075665381d5994207563ae81d58832075664e81d589fa075634681d58d4207566aa81d58d36075664381d5812607560ea81e9829207a665481e982da07a665381e995221a120b6c4bd033505266538149994205265488149829205b60b681e9897a14da0eac02f03ab329c0eacca103ab1d740eac41903ab32740eac4fd03ab1a340eac6a103ab35540eac69b03ab321c0eac09303ab2a440eac36303ab0a1c0eac16d03ab32a40eac19b0d0906fe3bf8c8683370fdc0cdcb79033715d40cdcc8f0337166c0cdc0a104b905b6653816d994205b6548816d83f205b60a4816d8e1605b629b816d874e0f72049cca10127329c049cc730127329c049cca101272a44049c16d012717b4049c5dd0127024c0cdcc97033732a40cdc75d033713bc0cdc149033732540cdc53703370b7c0cdcb79191d05b6653816d994205b6548816d975605b652e816d8f6a05b65fc816d81de05b6382816d8eba05b664b816d8bca05b61b58ca88127329c049cca101272a44049c5ed01271774049cd3f0127325c049cca901271d74049c4ef012707e4049c36301271064049c14901270f6c049cc9501271c2c049c287012714dc049c74f01270e9c049c3f701272de4049c35b012715cc049c51b0127323c049c09302db02842b2414d83b209720a4cca10293300c0a4c48507b504c66498131980604c2033c73500cf23b438a402f994e00be638802e809f329c027cc0d009f2a1c362402f809e00be017806785c2019e647806785ba019e64a8067994e019e5b480679aaa019e35080678d1a019e165806783c2019e0338149873605265d581499492052612581498ef60526596839080cf00bc033c2b100cd03fe4b5839280cf013c033c02f00cf0b84033cc8f00cf0b74033cc9500cf329c033cb6900cf3554033c78d00cf213c033c73500cf07b4033c59300cf219c033c22f00cf16f4033cc9300cf1b64033cc7100cf329c033c2a7049500be653802f992e00be63c802f805e019e1f88506805f329c017cc97005f31e4017cd55005f00bc033c85500cf00cc1b1402f994e00be64b802f98f200be0a4802f992a00be07f802f80ce00be0a6802f8d3600be643802f9aaa00be34a802f81ce00be647802f814200be0b6802f86c600be13a802f8dae00be36a802f8d9200be3ae802f833600be0e7802f975600be653802f992e00be63c802f96d200be0b3802f82fa00be0df802f894e00be64e802f8bc600ba0dfc911037f0aac649419b8d42066e346819b994e066e5b4819b98f2066e165819b83c2066e6aa819b9756066e48a819b994e066e63c819b8f6a066e3d9819b82c2066e2d5819b8f2e066e3c2819b882e066e433819b83ca066e2ef819b9236066e3f3819b837e066e0de819b86de066e23f86f082db325c42d41618f6a058647887148293013c0a4cca70293325c0a4c2df029335540a4cc790293323c0a4c855029300cc1b140ff994e03fe64b80ff98f203fe6aa80ff995203fe07f8149992a052639d8149922a052636b81498daa05260a4827481ff1a3407fc6a101ff355407fcc9701ff329c07fc63d01ff019c07fcc7901ff2da407fc14d01ff013c07fc69b01ff321c07fc69501ff039c07fc2df01ff323c07fc85501ff0d8c07fc27501ff1b5c07fc6c901ff1d7407fc75901ff1d0c07fc0ff02c3048c0b0c0a502c312e40b0c73102c322240b0c79f02c312640b0c52502c314340b0c741193903fe48e80ff992603fe48a80ff924203fe02780ff85be03fe64780ff90aa03fe67b80ff994e03fe63c80ff96d203fe0a680ff8d4203fe34680ff8d3203fe30580ff8b8e03fe24080ff911203fe5da80ff980603fe61e80ff988603fe0ea80ff8e6a03fe0f080ff8de203fe32480ff83f603fe2bf80ff853603fe16780ff8c6a03fe4ba80ff92ee32b2033cca700cf325c033cc7900cf3554033c4fb00cf09d442d402f990e00be033802f89a200be3b9802f805e03fe19e851681f7058407dcc9d01f70e4c07dc13501f725ac07dc96701f725b407dc9cd01f726f407dc1e501f732b407dc0fb01ff03fc0b6c6fd03d105860c88161833604d20a4c6a102931a340a4c04f0293329c0a4cb69029331e40a4c8550293323c0a4c2df029332540a4c2cb029307840a4c1fb02931a6c0a4cc87029302840a4c14d029335540a4c6950293039c0a4cca9029318f40a4c235029330140a4c69902930e640a4c17d0293101c0a4c88702931b1c0a4c5950293041c0a4c40902930cf40a4c34b029332740a4c9ef029304d40a4c6ab02932e440a4c14902c30544394414d99420536653814d96d205365488684809f329c027cc71009f013c0a6c161029b05340b6cca902db0b940b6cc9502db329c0b6cb6902db35540b6c6a102db1a340b6c2cb04310536653814d96d205360a6816d89ee32520a6c04f029b329c0a6c1c102c1) (ReplayFast.packedGroup 6 0x26404fc09f039f32ac0e7c059039f0a840e7c01f0071072605081c982ce07261fb81c98336072649981c983b607262a881c9892a07261e685be818f024c063cc97018f329c063c0c70393323c0e4cb7903930ee417640c7992a031e06381c9994e07263da81c98b56072634681c98d4207266aa81c98126072664b81c983da072634d81c9990e072634a81c981ce072605081c982aa072609c81c98392073e18981cf8656073e20183c883931a6c0e4cc87039302840e4cc950393325c0e4c0930393329c0e4c1c9039f139c0e7c4f3039f05dc0e7cb79039f0ee417641c98126072634d81c9990e072605081c9992a072606381c9994e07263da81c98b56072609881c98d1a072635081c99aaa072601781c9992e07260f681c9833607260b381c98792072628581c989f60726176808381060726295814c810705dc041c0830391031e3da80c78262031e34680c78d42031e6aa80c78126031e64b80c783da031e65380c78d36031e64380c78d2a031e07380c7988e031e62280c7987e031e60080c79806031e28580c78e6e031e13a80c783c2031e36b80c78d92031e3ae80c78e86031e0fd80c78de2031e4c780c7991e031e5bc80c7862a031e1dc80c790b2031e25280c78e8e031e3f080c78146031e64e80c78852031e4b580c7890e031e1f580c7873a031e33880c78e66031e4ab80c7818e1b72098cc970263329c098cd5502631a84098c68d026332a4098cc6302630754098cca702632eac098415582aa05fa0bbc38b02ef0a6c0bbc1cd0a89055667e81768263325c098cca7026332a4098cc630263024c098cd5502631a84098c68d0263039c098c7b502633004098cc050263300c098cc9502630784098c1fb026304c40aac28702ab0cac0aac36302ab09d40aac6d702ab1b240aac75d02ab30f40aacc4302ab1bc40aac98f02ab323c0aacb7902ab0c540aac3b902ab1a9c0aac74702ab0e740aac96b193904c66548131994e04c664b813198c604c63da8131980a04c664a81318d4204c63468131980204c62d581319aaa04c60178131812604c60f681318d3604c66438131845e04c60e7813182ce04c611a813182620556165815589ce05562798155898605561768155991e055614c829a82631a84098c68d0263300c098c1e1026307ec098cc0502633254098c5ab0263325c098cc6302631a6c098cc8702633554098c6950263039c098cc9302632474098c15502632f3c098c5470263142c098c275026304c418ec6d7063b1d0c18ec123063b0f2418ec7e1063b1d1c18ec883063b0a7418ecc8f063b10a418ecc9d063b164418ec2d7063b135418ec7ff063b1d8418ec4870de10b2e01782cb81260b2e34682cb8d420b2e6aa82cb992e0b2e0f682cb994e0b2e65482cb98c60b2e3da82cb8d360b2e64382cb98020b2e60282cb992a0b2e0e782cb82ce0b2e165831d991e0bb634a82ed81ce0bb626182ed8b021292165c02f0597024c165c68d05971a84165cd550597325c165c1ed0597329c165cca90597318c165c7b505971a6c165cc8705973004165cc0505973254165cc0305970784165c6950597073c165c167059708d4165c5ab0597039c165c0a105970a64165c3c9059705dc165c50b05970504165c139059730f4165c37305972924165cbff05971fdc165c7ad05972cf4165c56f05970d6c165c523059714ac39f429b87160a6e0f1829b8a46098211acca9046b329c11acc97046b318c11acd55046b13ec11ac50b046b1cdc11ac3c9046b00cc64741cf87ee073e5b881cf96f2073e2cc81cf8a36073e28a81cf991e073e64e81cf9092073e05081cf83b6073e12e81cf839e08d60ec82358e2a08d61c582358c4e08d60fe823583ca08d608482358fee1fa2117cca7045f318c117c7b5045f300c117ca91045f1d74117c1f9045f1e8c117c4a9045f0fdc3de41ed994e07b62f581ed8bc607b665481ed98ea07565d581b38a6a06ce1e887b48127329c049cca1012731cc049414992ca1b1207cc68301f30b9423740bf817e3a02062cc93018b1fd4062c715018b1e5c06240938d1a024e35080939aaa024e34d8093990e024e0178093812603e665380f9994203e654880f981f205265d5814994ba052634281498f6a0526125814997f20526282814981de052638281498e0e05263ae8149874e05260f48c9681f3329c07ccca101f32a4407cc1d501f3325c07cc0f902930b840a4cc8f02932de434240f983aa03e634680f98d4203e66aa80f98d3603e664380f9805e03e604980f9994e03e665080f9952203e60a480f98daa03e607c81b3995206ce0d981ed8c8607b644481ed910e07b665381ed952207b632181ed976a07b629b81ed87e207b664b81ed854e07b664981ed83da08be158822f8a0608be2d2822f850e08be4a7822f83ae181a0f6c53703db325c0f6c8050a0506ce64b81b382da06ce27e81b38002327207cc14901f31b5407cc6d701f30fc407cc1d501f3325c07cc68d01f31a8407ccd5501f31a6c07ccc8701f300bc07cc09301f3329c07ccca101f32a4407cc1f901f31c1c07cc3a701f327b407ccc9d01f313f407cc1e901f314dc07cc64301f3300407cc88901f3221c07ccbb501f307b407cc28701f30a1407cc28b01f31fbc07ccc8f01f316f407cc0f9036507b664b81ed8d1207b62d281ed8326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20e5bc80838126020e63a808382ce0bb2021cca700873174021c0790c5900b6010802d805a010e27e804380023272016c093005b0084016c5f1005b069c016cca7005b3554016c695005b039c016c02d00870a14021c4c5008712f4021cc8f00870934021c15500871294021cbab0087117c021cca7008712f4021c2870087069c021c6a700871b14021c043010716ac041c083018b259464a40839952020e17286ca805b024c016c02f005b0084016c5f1005b069c016cca7005b00b4041c5a501070004041c2a701073274041c3e1010707a4041cbab0107324c041c093010700bc041c021010717c4041c1a70107329c041cd5501071a84041c68d0107020c062cca9018b0b94062c13d018b3254062ca91018b013c062c869018b1b14062c1e1018b151c062cc0b0189020e04980838042020e0d38083994e020e02180838792020e3a08083991e020e63084048087329c021c6990087059c021cd8f0d8900b6653802d975600b6049802d805e00b6010802d8be200b6653802d8d3600b6643802d9aaa00b6350802d8d1a00b6098802d995200b60b6802d854e00b6649802d805a010e0218083992a020e02780839222020e434808383c2020e2a38083978e158a021cca90087024c021c0210087069c021cca700873554021c69500871a84021c68d00871a6c021c0e70087130c021c4a50087020c021cc7b02cd00b6049802d804200b60d3802d826200b6654802d8d3600b6643802d805e00b6653802d8be200b60b6802d9aaa00b634a802d8d4200b6346802d81ce00b6647802d814200b61e4802d82aa00b634c802d8f4600b60168043992a010e18780428263024c098c02f02630084098c1a70263329c098c6a102631a34098cc63026308bc098c7b502633014098cc0302633254098c1e1026307ec098c98f0263323c098c3b902631d04098c001193900860498021994e008634d8021990e00866aa80218d4200863468021992e00860f6802182620086010816598ea05965d581658f6a05962d5816582ca07260e481cb8a0a072e12581cb84ae072e36b81cb94c6072e52481cb874a072e61f81cb8e6e072e64e81cb83c2072e27d81cb89ea072e06981cb80f2072e2e281cb87ee14520b2cca702cb16ac0b2cbab02cb325c0b2cc7502cb1a6c0b2cc8702cb35540b2c69502cb039c0b2c28702cb0c4c0b2c32b02cb0d8c0b2c27502cb1b5c0b2c03302cb311c0b2cbf902cb323c0b2c3a502cb05940e5c0a103970f240e5c377039711d40e5c1550397166c0e5c57f039725e40e5c4d11939072665381c9804207265d581c9992e072663a81c98262072634681c98d4207266aa81c9805e072604981c983da072634d81c9990e07260cd81c981a607260b381c983c2072652481c9849607265fc81c982be07260e481cb87e2072e0cf81cb86ca072e37087de83931a540e4c0e7039312942614021994e00865d58021992e0086653802198ea00820b0ce4d02c31afc72740ff993a03fe2be80fe827b0f5409ec433027b0f8414141398b8a04e62c581e2826714541e240478c721c62021c45f00871a64021cc870087323c021c0a1008707b4021cca70087066c021c04f00871b14021c1e1008716ac021cc0b008707ec021c403008704cc021c1070087011c021c0430273097409cc2670273134409cc52b0273327409cc4b5027304e409ec91b027b244409ec377027b02641504139993a04e613981398afa04e611481398e7204e643880ff887a03fe07f81e482671e64099c59b02670f2c099c56f0267324c099c4950b41042e12a862a818f212c2dc409f8a7e027e1e7856e81070554041c141010704e4041c373010704cc041c13d0107329c041cb79010707b4041cc8701071294041c1a1010722fc041c699010715fc041c3a701070f84041c3e901070f3c041c49501071b14041c1fb01071634041cc9d010716ac041c1e10107100c041c5db010705cc041c2f301071b44041ccab0107256c041c78d010709e4041c59b0107072c041c84b075500b6073802d8d2a00b634d802d990e00b6647802d814200b60aa802d827200b6653802d931e00b61e4802d834200b62c6802d88ea00b634c802d8d8a00b62d5802d810600b62ed802d858a00b62a68260804304c4010c68d00431a84010cd550043024c010cc97004307b4010cca700431a54010c69b0043039c010c7b5004316ac010c0c700433014010c02d00430a1c010c31300430cac010c363004309d4010c75d0043246c010c8f700432444010c3770043042c010c553004311f4010c1a10043008404fcc8f013f2de404fc315013f216420940218a82008629f8021990e00860508021851200862cd802182aa00860228021826e00863b58021804200e2016cca7005b024c016cc97005b00b404fcc8f013f2de404fc3b905d900b6063802d9aaa00b6049802d805a027e1dc809f8792027e0d5809f8a16027e40c8160805b039c016c695005b024c016c69b005b321c016c0a1005b0554016c7b5005b329c016c0c7005b3014016c5ab005b04c4016c68d005b1a84016cd55005b00bc016cc97005b07b4016c1c9005b0f24016c3f1005b0694016c199005b142c016c473005b13ec016c91b005b0ddc016c53f005b1504016c53b005b166c016c25d005b099c016c52b005b00b404fc431013f) (ReplayFast.packedGroup 6 0x254007cfb9001f17cc007c637001f002c007c205001f1a7c007c161001f0b1c007c2f7001f0c5c007c0a9001f3c94007cf3f001f11a4007c6f9001f3eac007c5e1001f17ec007c203001f1acc007d065001f18ec007c043001f2924007c1fb001f178c007c441001f020c007c3bd001f0f84007c4ad001f2fdc007c069001f006c007cbc3001f0544007c00f0217079c085c1f102170794085d05502173c84085c44f021715f4085d05f0217035c085c2b9021741b4085d07b021741d4085c63902171734085d09102171c64085c1ff02170884085d05b02a903fe65380ff98ea03fe12380ff8f660ef2065c09b01973254065cca70197325c065cc7501971ed4065c7b301973034065c1e101972924065c24b0197010c1de409f9096019a04dc2dd01370b7c04dcc970137323c04dc06710950036010800d81260036653800d805e003634d800d9aaa0036350800d8d1a0036073800d801a026e16e809b85c2026e64a809b991e026e5bc809b8136027e27b8ca881370b7404dcc9501370b8404dcc8f0137025404dcc93013718a404dcca701370b8404dcc8f01372de404dc2dd0137325404dc1a7013717ac04dc31f0137031c04dc13d0137212c04dc09b013f1d04085400f9d06003e0838e80801b00bc006c093001b0084006cca7001b1a6c006cc87001b3554006c6a1001b1a34006c0e7001b325c006c00f001b032c006cc8f001b0284006c249001b0a24006c277001b344c006c2df001b3254006c02d001b32a4006c09f001b2d7c006c00d01ff303407fcc750f690036143800d802600362f5800d990e00360f0800d81fe00361f0800d89fa00360df800d8aee003629f800c8027325c009cc7b081500361f0800d886600360fd800d992e00362f5800d801a004e3a0801398ea0caa006c169001b15fc006c0b5001b0034009c01309b5027e64b809f8042027e065809f991e027e16f809f992a027e016809f9952027e007809f84ee027e144809f8492027e34d809f990e027e050809f850e027e049809f994e027e6aa809f8d42027e346809f81ce027e09e809f8292027e63a809f86ca027e3a0809e82ab109c1a94149809e05260f0814983f605262f58149994e052664381498d3205260b481498afe052636281499816052607f8149886605261f08149837e052605a8149801a0526009814988fa1622065c00f01970a1c065cd5500cf325c033cca700cf31d4033c03306c5003e017800f8126003e010800f9aaa003e350800f8d1a003e34d800f81ce003e00780678196019e64b80679096019e3c68067994e019e5bc8067827a019e1ef80679952019e06380678bd6019e04d80678216019e2cc80678e82019e12c806787e2019e033872e82171e34085cca702172de4085c04f02173274085c0ff021715f4085cca702172de4085c18b0217302c085c7f9021719f4085c66b02171b14085c9c102170964085c6fb0217150c2ba409b8f1a026e653809b96f2026e027809b8bd6026e643809b8d32026e0b4809b8d8a026e0a4809b9816026e085809b813603fa09ecca7027b2a443d140cb992e032e65380cb98ea032a098c5eb02630f6448c411388a21c6a065cc950197325c065c00f0197329c065cb790197024c065c3b901971a54065c0e701971604065c4c30245003e64b800f8042003e653800f9aaa003e350800f8d1a003e647800f85be003e64a800f801e032e27e80cb98ea027e653809f8f6a027e3d9809f981a03fa007cc97001f329c007cc75001d026e643809b8142026e2f5809b87aa026e1f0809b8b32026e256809b837e026e04d809f8a76027e295879c801f1a84007c68d001f0084007cc8f001f0b7c007cc95001f032c007c04f001f00bc007c093001f17ac007c69b001f321c007cc97001f00b4007cca9001f093c007c09f001f329c007cd55001f039c007c643001f059c007c7b3001f2a44007c0ff001f321c007c0a1001f17ac007c3d5001f1664007c741001f06fc007c541001f14ac007c1a5001f0664007c00f086103fe64e80ff83c203fe25a8082819700bc065cc9701970084065cc8f01970b7c065cc950197024c065c3f701971664065cc9d0197329c065cb5f01973554065c6a101971a34065cc750197298c065c7b501973034065c1e101073274041c627010703fc021c785019500b6653802d98c600b660287b48043024c010cca700433554010c69500431a84010c68d0043039c010c021005b069c016c5f1005b00b4021cbab0087010c041c0c5010732a4041c11301072de4041c08302631694098c21902630704098c04f1929044e34681138d42044e6aa8113805a044e65381139756044e06281139952044e07381138d36044e34a8113805e044e04981138042044e02181138be2044e0d38113990e044e64781138792044e34c8113822604c60b381318d8a04c61af81318dee0862089cc8f02270284089cbab02270fdc089c23302270974089c1db0227166c089c8b302273274089c1130263189c098c7f110c5031665380c598ba06ca021cca700872eac021c5f10087069c021c28700870a14021c4c500870a2c021c4bd0087144c021cc8f00871a9c021c24d00873274021c043018b1b14062c685018b0554062c4a5018b0f84062cca9018b117c062c44b018b1444062c9651929020e65380839756)) (q (ReplayFast.packedGroup 6 0x23ca00fc01f004331c4010cbab00431a6c010cc870043002c010cc9f0043028c010cd5500431a54010c0e700430084018ccfb00630b84018cc8f00632dac018c3990063190c018c69900631e34018c84f0165008664b8021803e00866388021975600866aa8021804200c6647803185be00c664a803180620576283815d90b60576021815d9672057636b815d8daa05765ff815d8c4205763f3815d8f2e05760de815d83ca057660584d68063007c018cc7100633554018c0210063323c018c2df00633254018cc97006300c40aec27502bb24440aec2ab192500c664b885a8043122c64b401f9aaa007e00f80218bd600862f680218bba00866508021992e0086654802198e600863ae802189de008664a802185be008604f8c8e803f2eac00fcd55003f007c010c2dd00430b84010cc950043323c010c09500430a9c649401f9aaa007e04f801f992e007e63a801f9756007e34d801f990e007e005801f993e007e051801f9aaa007e34a801f8d42007e346801f81ce007e647801f85be007e296801f992a007e00f8021994200861b3802194ba00863ae8021804200c614380318e6e00c62778031890600c648d8031995200c664e8031967a00c6313803197fe00c63398031874e00c648c8031806215c200fcc9f003f325c00fcc75003f118400fc3d9003f007c0aec28702bb0cac0aec00d0b85027e04f8c9682b714b40adc28502b7120c0adc001193904ce3038133981212ca098cc8702630cdc098cca10263028c098c0e702631b64098c6d5026301ac098c7cb02631c14098c037026332a4098c40102630114098c36f0263163422d4119850e046642d85a48217323c085c5ed021714b4085c2850217120c085c0011939037e0ce80df800e037e31380de805700ec015cca90057321c015c13900571754015c05d005732ac015c02b0217014c01b40b3824602ce25280b3992a02ce1708964815f300c28f4099818e026619583dc80b3327402cc34300b310b41c340579206327a02acc9f00ab180402ac51500ab323c02acca100ab1d7402ac0a300ab113402ac48300ab1f6402ac3a700ab327402aca5900ab015c02ac13300a9015e64f80578a0a015e3c080578162015e05983ae80ab32a402acc6f00ab07e40aa400d801a325a01ec15b192d00e67998039843e3cc2018cc930063323c018c52d0063321c018c59b006310c4018c26300630164018c0550063015c018c031007300e401ec2a1007b0d0c01ec11902b9007e64f801f990e007e051801f991e007e296801f992e007e230801f8262007e0a6801f87b2007e2f5801f8b32007e266801f8fb2007e1d8801f875a007e16f801f8ae2007e048801f8976007e64e801f815e007e030801f868e007e0f1801f83e6007e0e6801f84c6007e10a801f807a007e04c801f843e007e02c801f80ae007e01c801f803e042e654810b8f56042e48a810b980a042e1f8810b8eba042e395810b82fa042e2ca88be803f17ac00fc461003f325c00fc10b003f0fc400fc75d003f05f400fc8bf003f007c0b0c59502c324440b0c8690e71042e0b0810b9926042e00f810b8b1e042e52c810a82c3325c0b0c91102c321a40b0c47302c31c8c0b0cc2302c330340b0cc0b02c30b240b0c1e102c3151c0b0c3c302c307940b0cbd11175007e2f5801f9926007e2c7801f8542007e2d8801f803e058630688be82b7318c2174155994205561d3815587a605561cb815594b232720a6cc8f029b17ac19c4017889e005e31c80178572005e38c80178b9a005e830801783fe005a07fc0ff052d05266478149839a052610e854482170ab4085c15d054103fe3e180ff8cce2f6a00bd07b01e1004664380118886004615a80118022005e00b8caa81e30b04078d07701e3109c06bd09101ad007600e8c8681af08841a940cb991e032e05080cb829a04ca005cca700172eac00540c5994e0316601818c8137056c2cb40938a5a1332041c5fb00d3080c359402f87b20eca010cc97004331ec23b400f9e66003e3ee8f30801b1d7438e400b8042002e049800ba33e002e653800b805e002e34a800b9d3a002e34d800b9aaa002e350800b8d1a002e006800ba31e002e062800b9952002e2f1800b86ae002e2cb800b881a002e078800b8136002e64a800b8196002e0d3800b85c2002e647800b96f2002e027800b83c2002e04a800b9926002e007800b8546002e78b800b801601a61528e66801f329c007cc730809002e7ef800b9f3e002e012800b9e96002e64a800b991e002e193800b8052002e15f800b8d6e002e7d7800b85fe002e04a800b9f72002e2f9800b8c6e002e005800f9492003e021800f81fe003e80c800f840a003e34f800f82c2003e163800f85ee003e18b800f8152003e792800f9e7e003e234800f8df2003e7d5800f8bc2003e2fd800f8406003e359800fa0ca003e31d800f8f1a003e653800f96f2003e2f1800f8882003e890800f801e01a60c38069831601a61f28069981601a623580698cd601a63628069938e01a64e88069939a01a684b806981ea01a638c80698c7201a606b80699e4201a67848069845601a67808069842e01a63e680698f9e01a61078069826a01a600d806987c212b2007d121001f3f7c007cf9f001f0094007cc95001f0c9c007c029001f0afc007c6b7001f3ebc007c2ff001f) (ReplayFast.packedGroup 6 0xcdc011c4fd00470ed4011c56f004700ec011c0610047016c011ccab0047014c011c0370047008c1c6406381ce018e34a80638016018e64f80638d36018e64380638146018e01080638166018e00f80638066018e185817e8067002c019cc9f0067119c019c699006700ac019c01f00670084019c19300671a84019c68d0067018c019cc9500673014019c83b0067221c019c42b00670df401940638016018e64f806388ce018e34c80638d1a018e35080639942018e0fc80638056018e0108063803e018e6aa806385c6018e0a180638a22018e0fd806383c2018e37380639806018e38180638a3e018e0e28063910e018e5da806388ca018e06480638d92018e366812e80b3008402cc307003d012e653804b8042012e00f804b85ca012e64a804b85d2012e649804b90d2012e2f6804b8056012e0c9804b8d36012e643804b8016012e64f804b8146012e6aa804b8d2a012e350804b8d1a012e073804b8096016605980599942016602c8063894a018e272806387e2018e0ce80638622018e1be8063825a018e07980638966018e0aa8063819e018e06f80638f9a018e64e80638742018e19b806380d6018e47d806392be245a02cc04b00b3008402cc01f00b30b9402ccc9500b30ba402ccc9300b321a402cc5ed00b300ac02cc00b00b3327c02ccd5500b31a8402cc69900b3119c02cc0cf00b30164031c31100c7037c031cc9d00c7120c031c3f700bb140c29b40598042016600f805985ca016664a805985d20166649805990d201660158059832601660058059993e01666aa80598d2a016635080598d1a016607380598cba01661be805983c20166079805983f601663528059820e016623d8059984a1c52025c02100970c1c00f4033905a041a015cca7005700ac019cc73194100ae010802b803e00ae34d802b990e00ae005802b993e00ae051802b8d2a00ae073802b860e02ca010c02b00430084019c01f0067325c019c4fb00673554019c27510b500ae010802b992e00ae63c8ca680430084015c01f0057325c015c4fb00571a6c015cc870057002c015cc9f0057028c015cd5500571a54015c6a100571a34015c0e700571cdc015c31300571db4015c75d00573284015c461005717ac015c3d90057048c015c17d0057090c015c2310057012c015c07b005700ac019c52d006700cc647402b992e00ae27d802b876e00ae2b8802b80ba00ae02d802b8b9600ae654802b85f600ae3b0802b860600ae24984888043325c010cc75194d007e653801f81ce007e34a801f8016007e64f801f8d36007e643801f8146007e00f80218d1a008635080219aaa0086010802b8056016605980599942016652e805998e201665d5805980b2018e59c806397fe018e0318099881e02665e38099854e324a031c64300c7070c031c51f00c70154031cb6500c703bc031c6d500c71c1c031cb9900c71894031c87f0fcd016607380598d2a01660058059993e016634d8059803e01660108059856200aa02ac51f00ab03bc38240318ca63252015cc710057321c015c0a30057325c015c50700570fc4015c75d0061008607380218d2a00860058021993e008634d8021990e00860518021803e008634680218d4200866aa8021804200ae059802b994200ae639802b94ba00ae2f6802b975600ae02a802b82b600ae1ac802b819e00ae02c802b850e00ae148802b84f600ae1d0802b8a2600ae64e802b866e00ae1e9802b80c600ae252802b89ca00ae02b802b813a00ae1da802b832e00ae1fb802b8a9e00ae294802b873200ae321802b929e00ae2d5802b881e00ae0eb802b805602660fd8099905202665de8099992a02665ff80998a2202665998099885a0266330860e80c7039c031c69b00c71a34031c6a100c71a54031cd5500c7002c031c01f00c70084031cc9f00c72eac031cc8700c7028c031c0b300c73284031cc7300c7042c031c69900c7190c031c1c300c70fdc031cb73056d01662f680598b4a016615380598002016615980598b6a01662db805987e201666498059993a0166330805987a60166259805987ba034a02acd5500ab1a6c02acc8700ab002c02acc9f00ab039c02ac69500ab028c02ac01f00ab1a3402ac6a100ab008402ac0b300ab328402ac10b00ab31cc02ac5ed00ab2eac02ac05500b31d7402cc0c700b3033c02cc84b00b3170402cc95300b3327402cc3d300b3018c02cc4a500b3139402cc22d00b3026402cc39900b304a402cc73500b307ec02cc8f700b3075c02ccc9500b3144402cc42d00b30164098c661026324fc4b140638016018e64f80639aaa018e34d8063990e018e07380638d2a018e0518063803e018e34680638d42018e01080638166018e65080638216018e02a8063819e018e2e08063993a018e1e9806380c604c642581318eba04c663981318bda04c65d581318d3204c628f81318c8604c62d5813196e604c61a68131813204c6099813182621972059c1a712f9015607380558d36015634680558d42015634a80559aaa01560058055803e01561588021993e008664380218146008664b802198ea008602a8021813e00862d7802080ab325c02ac28700ab0cac02ac00d006318242524021993e008664780218a5a00860518021829a008606e8021889a0086650802183b200861d3802194ba008602a80218d32))) (q (q (ReplayFast.packedGroup 6 0x1e3468007800e008e011802b995200ae29a802b83c200ae601802b81a600ae28f802b87ee00ae34c802b80ae00ae64e86688047001c011cca700470084011c01f00471a6c011cc870047002c011cc9f0047028c011cd5500471a54011c0e700471794011c023005702cc015cca100572974015c24b00571414015c03700571a64015c02b00771a1401dcc8f00770fdc01dc285019500de00f8037994e00de5d58037800e00de6aa803781ce00de34a8037801600de64f80378d3600de6438037814600de01080378d1a00de3508037804600de0598037994200de52e803797f200de12580378a1e00de2f28037894a00de1f88037833a00de339803780aa00de5428037881e00de10c80378a6a00de0af8037841a00de4ca8037993a00de19b803780ae00de035803787ee00de294803791ea00de01b803b873200ee02884c88057007c015cca700572eac015c00700573554015c0e700571a54015c00b0057327c015c69b0057321c015c0a300570084015c68d00571a84015c023005702cc015cca100572974015cbf90057092c015c77b00571794015c69900570154015c1c300571a14015c51f00571b54015c75d00570e74015c3f70057207c015c0ef00571c54015c7f500571eec015cc9300571fac015c65f0745008e65380239756008e643802385ba008e1708023992a008e6478023804600ae650802b94ba00ae3bd802b849600ae334802b993a00ae015803b8d3200ee02b803b87ee00ee1cc803b87222cca015cca700572eac015c77b0057070c015c6850057063c066402385c2008e647802385ba008e64a802399f6008e65380239756008e6438023993e008e051802388c2008e3af80238ef6008e3348023993a008e25b802387ee008e1cc802387221e9a003c01f000f329c003cbab000f0084003c69b000f321c003c00b000f327c003c0a3000f1a54003cd55000f039c003cc5d000f31cc003c041000f32a4003cca1000f069c003c10d000f05c4003c461000f0f64003c75f000f3254003cc8f000f00ac003cc9d000f008c003c3ad000f2cf4003c627000f0254003c0b1000f324c003c2a5000d00ae650802b88c200ae0d3802b883e00ae23c802b88fa00ae45f802b990e00ae051802b82fa00ae1ec802b866e00ae135802b808a00ae09b802b806e00ae02f802b80a600ae1c0802b811600ae13d859c80471484011c52900473254011c4610047069c011c75f0047329c011cbab00473274011c02300572cf4015c0cf0057189c015c04300570254015cbf70057084c015c5130057324c015c1bd0057043c015c1f700570a94015c00700571aa4015c151005702ec07f4023992a008e65380239756008e151802399260252010c01f00431a6c010c00b00433554010c6a100431a34010c021004732a4011cc97004731a4011cc870047329c011cbab004714d4011c1e10047300c011c0d30047147c011c3f700472a14011cca1004700cc011cc9d12f100860108023804600ae64b802b803e00ae34d802b990e00ae005802b9aaa00ae350802b8d1a00ae653802b975600ae253802b993a00ae015803b806600ee650803b94ba00ee3ae803b86ce00ee3c5803b86ba00ee5ce86728067327c019c0a30067118425b402b994e00ae5d5802b87ee00ae069802b83c200ae524802b9672092a011cca700470084011c01f00471a6c011c68d00473554011c00b0047008c015cca100570d9c015c2870057325c015c75d00572974015cc9f00572eac015c24b00572fe4015c505005719cc015c3a70057036c015c52d0057323c04f4023994e008e6438023993e008e23080238cd2008e04f8023993a008e1168c8e8043325c010cc75194d007e653801f8d36007e346801f8d42007e34a801f8016007e010801f8056007e011801f8076007e025801f9952007e073801f993e007e643801f8146007e059801f9942007e0fc801f803e00ce0c980339aaa00ce019805987e201660ce805981be016664e8059866e016602c805b8d32016e542805b881e016e2ff805b89ca016e1cb805b874e016e258805b813a016e1da805b8102016e02d805d841a0176259805d87ea324a02dcc8700b70cdc02dc06b00b723ec02dc03700b7084402dc08f00b70144276405999420166654805983f2016611c80598f960166521805983c20166373805998061402019c69b00671a54019c00b00670084019c03b0067012c019cca90067039c019cc9f0067321c019c0a3006702cc019c4a5006700cc32e404b994e012e010804b803e012e185804b81ce012e346804b8d42012e34a804b9aaa012e005804b993e012e34d804b990e012e051804b803e012e010804b8056012e011804b8076012e0258059991e01661728059992a016617480599926016643480598166016665080598326016632e805989f201664c1805980ba016640980f280970b94025cc9500970ba4025cc93009721a4025c0b300973284025cb6b00970174025ca85043100ee010803b860e007a011cca700471a34011c04b004732a4011c6a10047039c011c6950047002c011cc9f00471a6c011cc870047028c011c02100470164011c0b300473284011c1f9004717b4011c02b0047007c011cd550047018c011c4a500471394011c3f10047065c011c1a300470c44011c0df00470554011cc9d0047) (ReplayFast.packedGroup 6 0x23646a808d975602363058130810f05cc29c407b8d32070a037c877112d016e252805b953e190a01fcc91007f323c01fc03f00b7325c02dc2e100b7238402dc00700b70a14022cc97008b2eac022c5a5008b0704022cd17008b3254022c383192500fe046803f842a00fe64e803f992200fe5d5803f991e00fe46a803f833200fe022803f841e00fe003803f828600fe35a803f87c200fe1b4803f990e00fe050803f85ea00fe116803f848e00fe3ed803f827a00fe3b9803f895600fe121803f892200fe037803f887e00fe3a5803f80f600fe02d803f807e077a024c10b00932ce4024c4ab009310dc5f9404583320116648804591aa01160468045842a011664e804597560116647804587ee01161f08045800e01161b480458286011635a80458e260116643804581fa01160508045806601160318045837e01165b48045965201163bd8045898e01165fd80458f16011609f804594aa0116654804582a6011619480458006011602280498092021e00c80878b56021e0f08087810e08666068219862613aa0cccca1033332440ccc8d5033302340ccc215033332740cccbab0333323c0ccc21903330b840ccc2df033332540ccc3690333066410fc329190d086665082199922086646a8219811a08665d58219991e086627c8219800e086652e82198d6a0866389821981fa085e648821791aa085e5d58217848e085e0e183bc84272354109cbab0427070c109c05104270ef412341999922066646a8199800e06660cc81c791e21c4a098cca102630d9c098c75d02631e2c098ca5d02632e74356408d992202365d5808d991e023663a808d98ba023664b808d99520236170808d850a0236402808d85ca0236109808d8262023668b808d838e023664a808d811a085e64982178f32085e3ca82178f2e085e4348217990e085e3b882178142085e60582178eae099a10acc910cd1084e64882139756084e14282138602084e0e385a4842321a4389420f8d32190a106cc91041b2354106cbab041b001c106ca63041b0ff4106c6b5041b1e4c123420b85021d4a102ca99040b1a7448f420391c6167a03bcc6300ed08062308201993e080663c820196d2171a0fccb3b0c4104d664e8135993e04d64ac81358c4604d64558135826a1cf20fbcb5f03ef2dc436141ed918a04b20f4c1e103d31a5c17541e7807a32a20d9cca703672ea40d9ca990629026e04d81b283c7165c0d941d78c9606ca0e7c56f039f073c2b641d58aee0756689856e839f14ac21841cb874a072e61e85c48393329c0e4c699039312540e4c389039316ac2ed4067992e019e473806683670d5c0d9c053088906b678480a8834b302c36241a3994e068e60686c483331d740ccc8e70e6d026e04d8ca880af321c02bc0571939065e3378662831f23a43c4418d992e0636425840a811f30240f0404d809a023e047817e8313190c0c4cbf303130fdc309417f886205fe0bf81e282772cf409dc13b1939061e2cc83f282ff13a42b74165991e05961c58544805300a40b2417d8e1e0592054c0a91e4d05ee2a48f2682ef02a479241718a923c920b6c217045505a6100871882cb0afc35b4161857a1be20aec4690df1056e0bb8c8e8273177409c40519afe014206fc8d901bd0556029835e82a712b4650412d825a325a087c10f192d03be0778c908087010c648401f803e323a090c1210b050546529876282930a4c65341438f32118a09bc28710c104ce1fb8b7e80ab14ac02a405b80b6322a098c053066900fe01f84d0825f13ec3b6412d922209d2058cfa701633c84058410f8e961cda086ca5d087d042e47481ac820f41e4083c61120d903fe15d871a81eb18fc2ab40f3840a1a7a06bd07101ad03be46084e281a71b8c069cd5b0dd1033606680d3991e034e04c80d391d609ba066cca7019b2eac64840cb923a254a064c00b089d009e2248027804e0cca04ac0950d3d031e64880c78f1a222a05dc6410177088405dc87b211d00ee64f803ba13200ea059c8731929014e2f3805380a632a203bc077192d02c679d811281470b04051c427014741dc051d08d0147421c051c32101470d44051c67501471c5c1054077918a01da04fcc97013f22f403b409d97561ad204cc0071921005e64a80179fbe005e00780178586005a04ac6370409022e1fb808b84a6022e2e384a481031914040c2f701030c5c040cf09010308ac040ceff0103085c040c29f0d45018e5af806396e20792030c0a50e41017e64b805f909609d202ec1e500bb0ef43aa405b82f6016e668817c80b3325c02cc8e500b3216c01e405583b20cfa029cc5d194d01465208051994e01460a98051881e0146606851e80973284025ca590a39010617b831680770e5407a4037994e00de5b4813c805704f464f40239e76008e0898fa68043325c010cc75194d007e05081488017085c18640078042001e00f80078d36001e64380078016001e64f80078146001e6aa80078d2a001e35080078d1a001e0738007994e001e003802398e2008e011802b816600ae650802b94ba00ae1258b388047329c011cc7100472eac011c2dd00470b84011cc950047323c011cb6b0047034c011c39900470784011cc0b00472924011c4f10047105c011c1890199001e00f8007994e001e5d580078d36001e64380078016001e6aa80078d42)) (q (ReplayFast.packedGroup 6 0x3254038c2df00e3127c038cc8700e30284038c79900e31574038c56904b900ce6508033840600ce63c80338c1600ce4758033811e00ce6478033992a00ce16f803386d200ce6438033814200ce2f5803380e200ce019807d8a7a0602038cc9100e331e4038c08f00e33254038cc8f00e30b7c038c8eb00e33284038c60b00e3080c038c85b00e3001c038c6b500e31e64038c36900e3321c038c0a100e3058c038c5eb00e31c4c038c29d00e30364038c15300e3076c038c07100fb15ac03e4071811e01c66478071992a01c616f8071897e01c62b5807082a732440a9c8eb02a70da40a9cc8702a731e40a9c08f02a732540a9cc8f02a70b7c0a9cca102a7182c0a9c20302a7216c0a9c00702a71ad40a9c79902a702840a9c16302a717ac0a9c71302a70a740a9c15302df023c0b7cc8f02df32540b7c2df02df12fc0b7c55f00e1058e27d81638626058e3a8837a810f327c043ca87010f021c61c41538b560e620a8c8bd09c503de07b8151992a054614e8151913605460758151925a054614a81518cb224ba0a1c43302871d140a1c1f9193903560a080d581aa1aba098c131028311640a0c14102f104c605081318cf21aba030c2df00c333dc030c6b500c3089c030c64300c3039c030410b980232a2074c8f10731023e648808f800e023e3c6808f91a2023e5d586b480b708446494057838e3252025c3c71925012664e8049992201260038049814a012605580498142012664f8049990e01265b4804993de012630f804992b201262ad80498dc60126343804987520126355804982c6012654c80e880673274019cc8f006700cc024cc910093234c024c007009331e4024c0130093216c024c62700931de4024c00100931044024c4a500932eac305403f83f6023a019cc7900673284019c75d006713e4025401991a200663ca80198c4607e2009cc8f00273244009c01300330064019cc9700670b84019c8e100670a14019c0e700890066009801981ce0066648801997560066647801991aa006663a8019803200ce0b7803385be00ce35a80338e2600ce64a803381fa00ce17a8033848e00ce3bd8033832200ce0f28033806600fe605803f8ace00fe334803f893e015a00ccc750033324400cc8d50033004c00ccbab0033323c00cc0490033006401fc03f00b7328402dc16700b70bd402dc24700b7141402dc05b0217042c098c3e102632264098cc9f0263190c098ca9f026305d4098ccc30263321c098c79502632354098c0e702632eac35a410b9922042e00c810b8092042e63a810b9756042e01f810b9942042e0b3810b85ea042e64e841a82132a640a8405b9942016e63a805b9922016e46a805b9756016e143805b850a016e689805b8822016e3fb805b82ea016e02d8109847a097a01fcc75007f324401fc8d5007f2eac01fcc8f007f1e2c01fc505007f00fc084cc9d02130234084c899021304f464f408d850e02361428366807f297401fcc75007f324401fcbab08350066648801991aa006663a8019975600662538019993a00660858019803200fa03dc29d1929016e07386b480933244024c8d50093004c024c0e700932eac024cc8f00930fdc024c04900b7016c03dc07b011b18c435a407b98ea01ee648807b91aa01ee073807b975601ee143807b850a01ee1b3807b882201ee1b1807b80f60236594808d811a042664f810980c604263c286b4811b0e7c650407b98ea01ee648807b8cd201ee64e807b91aa01ee5d5807b848e01ee483807b85ea01ee36d807b993e01ee03d808d96e2242202dc3f700b7324402dc8d500b72eac02dcc8f00b70e1402dc28100b7037402dcc9f00b72d7c02dcd7d00b7083402dc1311939012663a80499922012646a804997560126253804996d2012664e8049993e01264838049848e2ce2009cc910027323c009c0130093325c024c2e100932384024c00700930a1402240198c163282009cc9100272eac009cc8f00272354009cc750027001c009c0190027004c024c66900933274024c2f50093091c024c6b500930da4024c7850093321c024c3bd00930284024c22d009300cc02d403f98ea00fe085803f994200fe1f0804880670b7c019c7b31929004e00c80139922004e003801391aa004e5d58013802600ce17a8033848e00ce3eb86b4802731d4009cc91002719a4009cc9d00270fdc009c0190027001c009c8d500272eac009c6b500270da4009c7850027321c009c01300673284019c3e1006700cc01fc4ab007f35f401fc74f042d004e648801387ee004e1808012803331d400ccc9100332eac00cc6990033190c00ccc910033001c00ccc750033235400cc03f00332eac00ccc8f00330fdc00cc07b0033023400cc6690033327400cc6b500330da400cc7990033065400cc7850033321c00cc05d00330ef400cc0a1003332a400ccbf300331e2c00cc1bf0033328400cc3e10033182c00cc15300330064084c301021324a4084c28702130d8c084c6db02132424084c3bd02131e14084c897021304243f7408d992202365d5808d98ea023603d808d87ee023634c808d91aa0236647808d83a60236106808d993a0236098808d96d202360468143993e050e13e814385c2206a098c20b02630a04098cca102632974098cc7502632354098c2470263141446b408d8d32023663a808d9922) (q (ReplayFast.packedGroup 6 0x3cec051c00b01474194051c1130147113c051c63b01473e9c051c2b90147173c051c5cd01470b0c051c169014707fc051d06101470b04051d07b014741dc051c0f101474244051c207014703d4051c5d701470824051c3bd01472ffc051c0a301cb1b6c072c79b01cb1ee43f340939942024e00c80938126039619588be81b3325406cc01901b30b7c06cc0a101b3151406cc22301b3007c06ccc9101b3234c06cc7b501b316ac06cc0d901cb02ac072c4fb01cb04bc072c31301cb0b14072c2f901cb00f4072c1cf01cb066c072c17901cb162c072c53b039102ae64a80ab815612fa06ccc0101b3311c06cc1e501b309d406cc1fd01b30a1c01e40ab827202ae36580ab869202ae22f80ab8af602ae072840880b7324402dc8d300b7001c02dc04900b70fc402d408f97563242038c2df00e30284098405b8142016e16f805b9922016e469805b800e016e21b805b8e8a016e20e805b8dbe016e3a58130805b00b402dcc9100b7001c02dcc8f00b72eac2704059992201660038059886e016620e80598866016664e80598dc6016630f8059990e01660508070805b3244016c02d00b3001c02ccbab09c100ce6498033992200ce003803381de00ce36980338f9205aa016c059005b3244016c8d1005b3284016c019005b00b4019c0ab00671184019c14d00670a1c019c32b00670c94019c421051d00b6648802d993e00b6019802d975600b2019cc9f00673244019c00700670164019c8d100673284019c019006732a4019c08f00671c4c019c6b500671ed4019c7b300670da4019c873006721a4019cc0d006723c4019cc870067324c019c50b00670284019c2a7006700cc02dc73700b709d402dc2f900b71d6402dc74300b70a1c02dc7d700b71f5402dc19b00b7016c06cc64301b3059c06ccc9d01b32a6406cc17501b305e406cc4b501b3078406cc3a701f5023e5d58c9080b3324402cc8d100b3328402cc01900b30164047c52d011f1184047c3d9011f1334047c32b0b8501f6438888c80b3327c02ccc9100b3001c02cc8d100b30b8402ccca100b3006402cc05900fb010c03ec71300fb1ad403ec7b500fb1ecc03ec87300fb1e5c03ecc0d00fb23c403ec1e500fb09d403ec50b00fb0a1c03ec7d700fb1f5403ec05b00fb327403ec4b500fb1d9403ec1bb0ac1016e3a3805b8d320fe202ccbab1921012621b80498e8a1b7a019c847006500664758018806f302461c4019809200666488019800e006635a801980b20066648801998f2006628380198092006600c8037806e016e0678c9e80b300643ae40499756324201ecc8f007b097401ec52b02c900ce4898274803331e400ccc910033328400cc0330033006401ec50b007b234c01ec1ab007b00f4024c8f100932e6c1cd403d992200f6469803d800e00f65d587128033023c00cc019007b004c01ec099007b324401ec8d5007b2eac01ec033007b328401ec03d00930cb4024c5e9009332a4024c4f700930fdc024c3790d6900f6650803d803200f6047803d802600f6019803d80b200f62f18ca8803300cc00ccc910033235400cc007003303a400cc05b0033324400ccca1003331e400cc0e90033182c00cc0d9003301f400cc4390033001c00cc08f0033323c00cc4370033235400cc4330033327400cc0330033050c00cc019007b012401ec85b007b1d1401ecb3b007b1e5c01ec799007b321c01ec275007b00f4080c12d02031f9c080c6e3020313ec080c91b02031c4c080c87502033284080c745020310a4080cd33020310cc080c437020316c4080c5a70203324c080cc9d02032cec080cca10203048c080c83302030a84080c105020304040a9c47102a706840a9c5550f89048e64e81238a56048e1a281238876048e64f812392b619ea038c07102450126650804980fa012621c8049886e0126648804991aa012600380498e8a012636f80498e9601260a18049811e012664780498866012602481539a66054e170815382ea054e2af830081d32eac64840d9811e036664780d99942036603e80d9886e036664880d991aa036621980d98872036602480d99a66036601980d998f2036665480d9922a036660280d98402036606c80e990b603a613a80e98ea203a617080e982ea03a62af830080b70aac02d40d981b203a664880e9800e03a646a86b481b32eac648407d91d601f603e80d996d2036664f80d9917e03662f58ca080fb216c03ecca100fb00cc03ec07d01b331e406cc0d901d3182c074c4ab01d3157c074cc9101d3001c074cc9101d300cc074cc7901d31ad4074c71301d315ac074c37901d303a413a40d99756324203ec5ef00fb177c0f34033994200ce1018033994200ce019807d96d201f664f807d88c201f6047807d991e01f6055807d91d601f664a807d992201f603e80d9886e036606c8153848e2ce206cc43701b3023c06ccc8f01b30b7c06ccc9101b310e406cc41d01b310a406cc51101b3001c06cc17901b31d2c06cc6df0e8901f6019807d96d201f664f807d917e01f6019807d811e01f6647807d992a01f616f807d80fa03663cc80d98ad218ca03ec09900fb23ac03ecc9100fb2eac35a4033992200ce5d5803280e30b7c038c0a100e3050433c4033806601c66508071811e01c6038807d8026080a038c8eb00e30264038c6b500e3023c038cc8f00e3) (ReplayFast.packedGroup 6 0x2eac02ccc7500b3016402fc19f00bf004c02fc3b900bf124402fcc9d00bd018603c80618366078202fc01300bf31d402fcc9100bf235402fcbab00bf1e3402fc41b00bf038402fc8c900bf017c1df4059992201665d58059800e016602c84e080bf01e464f405999220166014805991aa0166003805998ea01666508059991e0166009805987e2016609780598a1601660d5802f822200be5d5802f91aa00be35a802f87fa00be07e802f98ea00be24f802f8cd200be3eb802f8faa00be643802f993a00be5fd802f8dd200be194802f987a00be47880f6805331d4014402d804a00b62fb802d8af200b6322802d810200b6020802d815200b6790802d82fa00b67a0802d9f5e00b60ae802d8be600b67d5802d8c6e00b62f0802d81e600b62fd802d80d200b6832802d8c7600b6013802d9e7600b6089802d9f4e00b62e7802d858600b6023802da0c200b683d802d81e200b60ff802d8b9a00b615c802d889e00b6005802d83e200b677f802d853e3932014c029005b0acc016cca1005b00a4016c19f005b2434016cc9f005b00b4017c02f00b31ed402cc5ab00b3016402fcb7900bf0c5402fcc9500bf324402fc8d100bf1e3402fc05f00c3212c030c07300c31c54030c06100cb13ec032c85900cb14bc018405991d60166014805980b20196654806580ca019e143806780ee019e1568c9280cb3284032c02900cb067c032c90d00cb327c032c02d00cb00bc032c7b500cb0164032cca900cb3004032cc9500cb323c031405b991e016e16f805b9922016e3c2805b8f2a016a02cc02d00b300a402cc02f00b3328402cc19f00b3243402ccc9f00b3323c02cc43900b1012e64f804b8f6a012e4ac804b8c46012e361804b83ee012e0e1804b83a2012e2c3804b90b21b72017cbab192100a66488029800e00a64698029811e00a6014802f991e09ba014c029005f0ac4017c08f005f3244017c007005f234c017c6b5005f00bc025c81900cd00be650802f805a00be047802f992200be469802f805200be00c802f805e012e64f804b8f6a012e140804b992a012e025806599520196600806385be018e6488063800e018e35a80638e26018e07e806386d2016e3cb805b8c62016e643805b83ca016e295805b8142016e0fe815a80973284025c02d0097023c025cc910097001c025c8d300971ad4025c713009700a4025c019009700bc025cc9f00971ed4025c5ab009703f4025cc9500970a74025c79900970194025cc9d0097012c02dcc3f00b730042b0404b9922012e00c804b805a012e047804b800e012e469804b8d6a012e3cc804b992a012e389804b853a012e014804b9942012e017804b993e012e3da804b8b56012e032804b8502012e16f804b84ca012e025805b80c6016e643805b8142016e00f805b8336016e2a2805b8156016e321805b82ce016e097805b858a016a032c28100cb3254032c2df00cb3284032c20b00cb0f54032c3f700cb14ac032c53b00cb059c032c38b00cb00f4032c1570e8d018e65080639922018e04780638032018e0148063805e018e64f80638f6a018e003806391a6018e64e80638d6a018e389806381fa018e15580639926018e2dd806394c6018e64e80638c3e018e0908063840a018e371806383c2018e45280639812158202ccc9100b3001c02cc8d300b31ad402cc71300b303f402ccc9500b30a7402cc79900b30da402cc79700b30364643404b9922012e00c804b805e012e64f804b8f6a012e2d5804b8502012e64a804b85be012e07e804b853a012e469804b886e012e20e804b8852012e219804b8a22012e16a804b85a2012e27d804b825e012e10e804b8096016665480599806016660080598562016202dca9f02f1016664e805985be01663cc805999220166003805984ea016617c8059903201660388059990e01664ac80598c3e016610280598c5e0166371805983fa01660758059807a01660f08059848a01660ac805992961aaa025c43300973274025c41d009710dc025cc9f00973244025c0f90097073c025c2ef00971cdc025c2f900970e9c025c4a10097324c025c07100970164025cc8700971b3c025c6bb00972294025c95900970814025c7910097012c02dc6ab00b7021c02dc1b100c500a60168029992a00a616f8029992200a6003802991a600a604780298d6a00a6389802981fa00a614e80298f3200a673380299f3e00a6650802989c200a61b480298f2e00a66438029814200a600f80298a8a00a6111802980b600a60498029993e00a63da80298b5600a60148065850a019601e806583fa01960f28065980201964208065815632a2014cc910053234c014c0930053327c014c7b50053425c014cfe100530094014cc9500530894014cf4d005300a4032cfaf00cb0bfc032c0a100cb3c5c032c2df00cb1e94032c64500cb467c032d12100cb3284032c01900cb45cc032d01700cb15e4032c0d900cb32a4032c1d700cb125c032cc0100cb08ec032c1e500cb05c4032c1fd00cb3cfc032c03d00cb0574032c28700cb0cac032cfab00cb09d4032c36300cb1084032c09f00cb0504032c5f500cb248c032c92100cb310c032cc3d00cb1d64032ce9d00cb01c4032cfb900cb18dc032d11100cb0104032c06501471784051c0f301473c24051c341014717ec051cf21014702b4051c0690147))))) (q (q (q (ReplayFast.packedGroup 6 0x1c017c009005f31ec017c02f007f0b8401fc03f0097190c025c3f7009718c435a403f992200fe548803f993e00fe06786b4805f3244017c007005f1ad4017c009005f31ec017c75d005f3244017c737005f001c017c02f007f147c01fc1c3007f016c02b402f801200be3ae802f992200be003802f805200be547802f805e00fe1568c9280672eac648402f950a00be548802f8a8e00be64f802f860a1baa014cc910053001c014c009005300a4017ca5d005f2eac017c455005f09fc017c7db0d6900a6014802f805e00ce1978033807e00ce004803398f600ce1958033831a00ca017c009005f0164017ca43005f297c017c019005f3244017c007005f1d74017c02f00973274025c4fd009700fc025cc7b009700a4025c32b0097012c02fc78d00bf101402fc89700bf327c02fc48300bf198402fc3f700bf034c02fc0eb0251012e004804b80b2012e527804b8032012e648804b800e012e3ae804b805e012e64e804b89fa012e01f804b98f6012e014804b8656012e647804b9132012e64f804b9522012e09e804b8f6a012e0e1804b87ee012e1ee804b8b32012e1d3804b80961a0202cc00900b31d7402ccc9100b30dc402ccc8700b3001c02cc02900b3006402cc02f00b3327402cc03f00b331ec02cc32b00b3016402fc31900bf1384647405989fa0166321805987ee061a01fcbab192100a60048029805200fe143803f864a0032014c03f00533244014c007005300a4270403f807e016600480598eba01666488059800e01660178059993a016602c805f8066017e3c5805f821a017e3ed86b480670024019cc910067001c019c75d006731ec019c5ed00671774019c737006732a4019c91500673254019c0330d6901666478059801201663ae805998f6016600c80598026016627e80599132016664f80599522016609e805987ee016652e81868097323c025cc910097001c025c7130097018c059403f97563242019cc8f00670b7c019cc9100671e64019c05b006718c4019c0dd00673004019c3f700fd00be52c890e80532eac648401f83220792004cc9100133284004c009003f17ac00fc8d5003f178c00fcca9003f026400fc0cd003f014c00f4021975600863c280218f2a00863cb802180ba0086643802198020ca200fc669003f327400fcbab003f0da400fc3fd003f1ad400fcc87003f03f400fc797003f0ca400fcc0100b9002601480098a0a002665080099922002646880098012007e3c6801f9096007e00f8021848e00865d5802198ea008621b8021835600865fd8021917e008609f8021993e00860708060803f16d401440099922002646880099942002664780098012007e009801f98ea007e178801f87e2007e0cf801f8a16007e0d5801f800e00ba004c029001313cc004c4e70013323c004c03300130b7c004c009003f007c010cc8700430284010c15b00430a14010401f89ce007e279801f80ce007e27e801f993a007e27f801f9922007e468801f8a0a007e311801f8fca007e4a28020801300a4004c4e7001313cc004c0330013019c004cc8f00130e2c004c2df00133244004c4fd00133274004cca10013017c004c19f00132434004cc9f001315f4004c8d100131414004c059001313fc004c07100130ab4004cc930013002400fc7b5003f1ad400fc715003f1fd400fc5ab003f039c00fc29d003f0b5c00fc04b003f0c4c00fcc87003f02840ad400989ce0026279800980ce0026648800989fa002664e8009994200260cf8009921a002664f80098afa002627f80098a0a00265db80098012007e643801f8372007e311801f92b2007e3f2801f8fd2007e143801f8786007e3d4801f96be007e03b801f81ce007e348801f803e00fe052803f826a00fe2c3803f8e0214da00fcc8f003f0e2c00fc2df003f067c00fc545003f098400fc073003f00fc0454009991e002616f800989fa002664e800989e60026273800989fe002664880098142002600f800982b600263c08009850e0026004889280ef139c03bc4f300ef019c03bcc8f00ef0e2c03bc2df00ef324403bc4fd00ef327403bcca100ef067c03bc90d00ef327c03bc57d00ef13fc03bc50500ef1f9403bc77900ef07dc03bc6c300ef0a1c03bc55900ef01cc03bc4ab00ef263403bc10b0b8d01ce647807385be01ce0cf8073992201ce06a807382b606e2038c02900e3139c038c4f300e300cc038c06700e33244038c05f00e30ab4038cc9300e30544038cc91000d019e647806785be019e64880678f32019e3ca806787760592019c05f006700cc033c2b3004100ce02f8033856600ce6488033992a00ce46880338066019e2398067855a324a019cc9500670ab4019cc9100672344019cc93006707b4019c9110065017e02f80678052019e27e8067993a019e6488067800e019e468806780ce01c664f8071917e01c61f884dc80cf31d4033c02900cf13f4033cc9d00cf3244033c62700cf323c033c00700cf1de4033c4f300cf139c033c8d100cf1414033c06700e31ad4038c71300e30424038c7b500e31e64038c07100e73254039c2df02c901c664e807190e601c66068071896a01c60f080718dc601c60ac876480cf2eac64840658b9e01962ec80659f72019615c80658b0a032202fc5b30051016621b80598872091a014cca100533244014c02900b3) (ReplayFast.packedGroup 6 0x31e65080c78632031e0638c8e81e33244078c4c501e3236c07140ef86ea2fca074cca701d30fdc074c52d01d32074321409d813a3242073c26301cf343464a40e5814a185203dc87500f5038e64880e3800e1ad2006c2e9001b0b9400640e1800e03ba006cc93001b329c006cc91001b3254006c869001b2eac00640df830a037e0c5823a81434184050407f80fe325a057c0af194d00de08d803681bb329c06ec5ab0a3d036e65380db952a190a042cc95010b13641544045808a324201ec23f010900a6014803c80ff239c03f40498872012206bc05301ad03661f78ca0805f00bc64a40618e12018205fc301192102ce46a8246806f047c01b40738f321ad202ec6b500bb03f438940558be2015665080559a360156648805591b6015659c878a80073244001cbab000500de05f80378166322a01ac193006b0b9430140319922001e34a80068027322c009ca95091d000e00180139922004e47580138566004e00c80138f1a004e64780138002004e64e8013854e004e649801398e2004e59c8013801a004e4418013802600c61f8803181b200c63728031914a2ffa00ccc9100330fb400cc0070d69004e00180139922004e15380139926004e006801390d2004e64a80138382004e2d480138b46004e475801386d2004e64380138002004e64e80138f1a004e64780139106004e16d8013802a004e0188013843a004e08c80139922004e142801380aa004e00c8013808a004e2e280139916004e3a58072801b3244006c3fd001b1994003c0071915000e00980039916000e06d800398e2000e4758003894e000e64e80039672000e5f98003831e000e06a800394aa000e52480039942000e30b8003806e000e64980038546000e648800384e2000e0498003910a000e64780038f32000e3c280038f2e000e643800381ba000e02e80039952000e321800387ee000e5b4800386c2000e64f800388ba000e1f78003814e000e19b80038a3e000e28b8003806a000e001800d801a037e0f080df9212037e60680df850e037e0a28c9481bb31c40e1403781b600de0098037991600de638803791d600de2538037993a00de59c803797e600de06a80378c2e00de524803794aa00de415803798e200de6488037812600de2dd8037907e00de0f0803796ba00da009c0db00273244009c0070027004c06340db98e2036e47580db81b603763c780dd97e62ce206dc0db01bb323c06ecc8b04e1036e64880db98e2036e47580db9672036e5f980db894e036e64e80d98f1e036664580d98d2a036652a80d99492036618d80d9864603661f880d998e2036647580d9910a036604980d98e26036664380d98f32036630a80d9814a03664a880d981b2036e34c80db953e08b206cc72501b330e406cc0ed0995035e2d680d797e6035652f80d5886e3282058cc9101bd01960b6806581620192042c21d010b088c042c17f010b02140e740d391d21372067c3e1019f0f64067cc9d019f247c64f407d992201f634a807c819b0fc4066c1af019b069c066c5331915032e52e80cb94c6032e3ba8ca08193322c064c6570e4d0086010852681673a0c059c6ef1d0102be54580ae804717ec011c2d300473f7c011c5cf0047089401140aba0c602ae82d80aba0f2035a051cd0d04c5028683b80a1a0ea0286376905a813f002419d40939922024e46e83ec80733ee401ccc930073323c01ccf4d007300e4016408f993a023e835808f83520d52046cbc7011b29145fb408b991e022e296808b87a6022e06d808b89ea022e274838e810f14ec043c4e903a901fe48a810e80f31a2c1664077850e01de142842080e731a40654071994e01c65f98071831201c609d881c80d7046c396405b80b621ba033cc8b00cf0f9c033ca9f00cf20f42a24063948e018e35d80b880c31c34030c6e900c31b7c030c12700c3051c071405f993e017e54f86bc80b7322c02dca9d00b71a5c35e40598d32016654a8059953e016664f8059994201662f5867e80af322c02bc64f0fa10146653805196be0692025c3cf009714fc2b8403fa0ca041a019cc9100671e5c302402f897e00be68682ce805729743bd40199922006600c804480430024653400d8c3a00360358c86801323ac004c009001b3244006cbab001b1ad40034009992200263c68009991e0026004800d98f60036046800d819a0036648800d97560036004800d801a0086015802185be0086318802181320086648802197561ad2006cc95001b0084006cc91001b0034017c009005f31ec017cc8f005f212c017cc8f005f1e34017cbab005f010c017c0e1005f0144017cc8f005f1e34017cbab005f1dec017c7a7005f207c3354021992200860048021801a00865d5802198f6008630d8021993a00860178021804200ce35a809880430084648402f992200be006802f975600be004802f98f600be30d802f993a00be00c802f805600be654802f805e00ce1e9803381b600ce282878a805f3254017c009005f327c017ca91005f0264017cc91005f2eac017c6b5005f3244017c009005f0034017cbab005f31ec017c785005f1c4c017c873042500ae1fb802b8a5a00aa014cc8f005307640ad400d8012003652e800d80120036014800d805e0036143800d85660032017c033005f3244017c007005f1384017cc8f005f00cc017cc91005f)) (q (ReplayFast.packedGroup 6 0x19a03bc077017d024e04980be80af002402b406180c202fa038c071017d00b6084802c801704240054161821205b2020c10900810206084808082b7096c05f415985fa02fa0abc34f017d055600483e682a707a405f41518012152a0a7c885017d0536004848e8293052405f414b8ba202fa05cc0b9017d051e00484ae82870f8c05f41418a6602fa09fc931017d04f637a80be827304240f8413584e202fa098c619017d04be23680be825b002424e412b884a02fa094c0090e49049e1ff80be8247002438841218cae02fa08eca9d017d046654580be822f2a7c05f4111952a02fa087c749017d03fe3a680be81d7354c05f40e98d1e02fa057c693017d028e37980be813f002426f409980121b0203fc0090d7901ce46580738c4e0262035c0bf00d70024035cca700d7047c035406f817e01be54a806f98c21efa02ec44100bb053c650405b8226016e07f805b9e9a016e193844e80ab0154648405981d202fa02acca700ab2eac02ac05500b3323c02cc8e700b3001c13740558012015605f805580e601564738055821e015600380558e960156074805580aa016622980598e4a016632180598a3e0166412805991f2016664a805981461ad202ac0bf00ab329c02ac8e700ab027c02acca100ab016402ac42100ab17c402a4059817e01660048059994e016604f80599942016654e805995160166074805980e60166037805991ce01660878059800e01663a580599096016649b805980aa01662f580598bc6016612580599952016603f80598a6a016664a805983c201663ef80598dd6016602d805981d60166051889680ab02fc02acca700ab2a7c02acc9f00ab015402cc09f00b3328402cc3d900b303a402cc06f00b3239c02cc10f00b3001c02cc74b00b315b402cc50500b3017402cc24b00b3327402cc62700b3012402cc6df00b304ac02c4073817e01ce653807391ce01ce08780738e9601ce4a980738e6e01ce4258073991e01ce057807380aa01ce0748073822e01ce64f807380e6044604f8111994204462f8811187b20446088856c80e702fc039c74b00e7239c039c95300e7212c039cc8f00e702bc039c0e900e7043c039c00700e701cc0854117817e045e3a5811791ce045e4a981179096045e6478117815e045e653811781d2045e0878117800e045e54f811780e6042a088c0bf02231d2c088c8e70223254c088c84b0223323c088c0af0223329c088c0e902231cdc088c06f0223043c088c00702231414088c05d0223092c088cc9d0223189c088c6df02230404088c10b00e702fc039c00900e702bc039c74b00e7239c039c95300e7212c039cc8f00e7043c039c00700e502be5d58ca680df329c037cbab00df02fc037c06f015f239c236406f817e01be3a5806f800e01be653806f990e01be473806f80de02be4a980af909602be64780af821e02be53180af94aa02be52480af975602be64e80af81d202be057811181ca3252037c06f0223323c088cca70223001c088c8e702232eac137406f80de321a072c00901cb1c4c072c6b501cb1854072c8210145017e004805f817e017e052805f814e017a051c0a501471e64051c0a30ca901be05f806f89f601be653806f91ce01be087806f800e01be3a5806f822201be531806f94ba01be52a806f949201be5d5806f993a01be650806f81d201be065806f865201be2cc806f8b5601be03780e5916a03963d680e58122039627a80e584ae03960e580e5839a039605780e5992a03961c580e58a32039600480e58e2603960728262815f0024211406f817e01be653806f975601be003806f8be201be2f1806f884201be654806f815e01be61e806f980201be0f0806f84a201be1de806f8fae01ba088c0bf02232eac02a410f817e043e143810f864a1082086c009021b1ba4086c147021b21bc086c1270d79042e004810b8d7a042e32a86b481a7001c069410980123a6a05fcc8b00130024653401f91b6007e3cb85c8801b045c006c11d001b0ffc006c955001b294411b400980120036647800d82120036648800d8f1a003646c80e280130024006cc97001b0a14006c009001b325c006c2e1001b0424006c0bf001b0024006cc97001b007c006cc5d001b0554006c00d195104265d58c90820f1f6c36f40bf820e02fe1fb80bf801202fe64b80bf91d602fe05f809c820f3244003410591b2038a080ca950203209c080ca950203133c02c40fb992203ee003826e81f3057407cc16101f33d3407cc3271e75015663c805591ce015642d80558842015602a800281cf227c64840738e2601ce003807391ce01ce03980e78e96039e22980e78e4a039e05280e78a3e039e32180e79202039e1fb80e681ef3c8c07bc585001503d643980f18d723242063cc91018f001c1fd40b1854602c62238c928133052c04cc7d30dd10176282805d89fa2fca00fc01f00bb324402ec8dd00bb069c02ecca100bb036c058401f81e2007e648801f8732007e063801f8bda007e2f8801f8bca007e04c801f9942007e654801f91ba007e52e801f8056007e22a801f9802007e071801f80ba007a063c009018f3244063c8eb018f001c063c0e3018f0114063c2e1018f323c3c640b1991602c664880b187e202c60ce80b18f1e02c61b880b1990e02c632180b1992202c600380b18162031e64e80c7834e) (ReplayFast.packedGroup 6 0x8e09e80238c8a008e02080239756008e1b680239952008e220802397ee008e22a8023a242008e0188023a032008e733802381ee008e00380239926008e7dc80238546008e04080239f3e008e0198023813a008e0a780238086008e78b80238152008e7908023990e008e0be80239e82008e07c80239f5e008e7d580238be6008e2f0802385ce008e011802d81e600b6034802d814200b6055802da0aa00b6829802d837600b603a802d801e00b60f2802d809200b664f802d807600b61ec802d8a5a00b6053802d828a00b6036802d9fbe00b60ef802d803600b2024c11700a1006646d8019994e00665d580198f1a006201ec331007b001c09640318166329a015c02100570004015c0d50057325c015c0b3194d008646d802181aa008659e8021993a008621a8021800e00860158021992e008602a8021804200c65f48106805700c4015cc8f00572cf4015cc9d0057001c015cb3900572ccc015c7f700572ca4015c505005717c4015c285005704ec015cca700571eb4015c3dd0057327c015cbab0057059c015c0590057148c015c11700573174015c161005732a4015c07f0057073c015c1f300570794015c02b007b210401ecc95007b0b6c01ec03d00930134024c33100cd00c600380318f1a00c646d8031813a329a015cb39005717c4015c7f700571414015c13b005700ac018cca70063327c018c3dd0063302c018c11702c1000621980018092000664e80018002325a014cbab005331c45f9400991d600260048029994e00a602a8029992e00a62f88029826a00a6647802980ee00a60378029992a00a616d8029805200c62d2803183823242014c1350053323c014c07700530164014c00900530154014cc97005317c4014c06f00533254014c3f1005300c4014c02900af324c02bc2a700af324402bc07100af001c02bca4901c900c66538031823200c628f8031830600c60948031800e3242014c00900530154014cc97005306bc014c3f1005304d4014cc8f0053031c014c0590053329c014c5f1005301bc014cc950053323c014c07700530154014cc9700530b6c014c0890053327c014c1170053015c014cc87005300a4018c3e100633274018c62700c500a6647802980aa00a664b802985b600a603b8029812200a601480318062017a044cc8f01130f64044c091011315b4044c13901130224052cc87014b0294057c0af01a30504068c61d0219031e02a80c7992e031e00480c7994e031e2f88002817b18ec05ec64d017b1bb4831409f81ee324a037c05500df325c037c06f013f055c04fc2a7192501be039806f80de027e0e1809f8c86027e04f80bd91d602f60b580bd818e02f607e80bd832a02f60f280bd8cee1dea042c2a5192d01ce648807381d201ce47580e680df329c037c11700df327c037c11d00df0024037c05500df325c037c5f100df027c037c13500df323c037c1e100df0a14037c06f00e70164039c3d900e715b4039c50500e723ac077406f994e01be004806f8be2000a015c28502d10026004802b992e0152004c0090057329c015cca100570444015c1c30057036c015cc91005705ac015c0c700572374015c195005703f4015c02b03c90026004806f9922001a004c00900df324446c400980de00266548009826a00266478009994e00266508009822200260e1800981ba002628f800981b600266488009825e002635a80098e260026136800980f6002603980098012021607f8085948602165278085825202160a3802f82c600ba039c2db00e73254039c86900e70a9c649400987ee00266538009994200260888009991e0026004807381fe01ce32a8073825201ce3568073897a01ce0c18073920201ce05e807381a201ce0428073832e196a037c13500df323c037cca100df036c037c3f700df329c037c11100df01bc039c0ff00e723ac039cc9100e7038c039c4c5021500260048ca680c7232c031c07300c7018c03c416b992205ae46e80e2820f041c0714169992e0422047c047011d012646a804980420122070cc9101c3001c070416798ea015209dc2850275058636281619b1614da0acc16102b3362c0ac416582320596051812282c304640d140f7992203de00380f7994e038664880e190d20ff2005d06b00173e7c005c02500173f7c005c5f7001715e4005cc95001704f4005c64500170104005c1ad001705f4005cfaf001717cc005c637001703cc005c64d00173c24005c027001703dc005cf41001703e4005cfab00171784005c5fb001701a4005c03f001702ec005d0650017002c070cc9101c3016c070cfa701c3173c070c2c301c3011c070c08f01c3005c070c79701c1017602e81618efa32a209cc0a70051037e00d813880cb04f4032c64500cb0104032c16100cb3c84032c5cf00cb3e9c032c05b00cb002c032c0df00cb003c032c3d700cb3d34032405b8782016a084c055021331d465341019016325a04fcca7013f046404f4049800e012205fc2db0051027e606851e80ff16ac6534061814a018602f806180fe018604f8061990e018608080618c3a0182009c309017d002600480128203040405f40b1816202fa006c00d017d03de08480f681930024064406380c602fa032c10900c901f603e80be806b00d405f40db81b602fa0b1c6ef017d00e6084803880f301e405f40678012))) (q (q (ReplayFast.packedGroup 6 0x2c006cc9f001b028c006cc0d001b003c006cbab001b31c4006c161001b014c006cc73001b3174006cca1001b32a4006c8eb001b003400fc007003f0da400fc001003f007c010c06b00430594010c0d90043043c010c47f00431c0c010c0c300430714010c65b004304cc010c66d0cc5003e0078ca68037329c00dcbab003731d40044011992200466538011975600460b580118f1a3242005cc910017002c008cc970023329c008cc7500232eac004400d8236003608f800d87e20032005c2a70017467c005cca70017002c008d18f0023004400dc09b0037317400dc01b19210046653801199220046638801a801f2eac004400b9922002e005800f823e003e092800f824e003e003800f8022003e051800f8246003e4e9800f994e003e606800e80330a8c64b40118212004664a8011992e0046653801180220066010801997560022008cca70023001c008c11f00230494008c1270023323c008cb7900230544008c183001d0036003814680173244005cca700170034005cc8f00170044005c0190017006c005c02100173254005cc0d0017028c005cfdf0017014c005d0190017002c011d09700471944011c11f00470494011c127004700dc011c64500470104011c11b00470174011c8eb00470a94011c2a700470a8c011ce6700473c5c011cf9f0047001c011c07d00470384011c081004731cc011cbab00473174011c00f004705dc011c0250047007c011c14700470594011cfb900473c84011cca100474484011c051004732a4011c17d00470fc4011c9c3004717dc011cf41004703e4011c00100470ef4011cfaf00471c0c011c57900473eac011c5f3004711fc011c5e1004718dc011c0b5004717ec011c0f300470f84011c0cb004701a4011c0bd004741ac011c11517ed00860298021994e008608d8021823e0086171802185b60086003802198e600865d58021850a00861fe80219942008600a802180f6008601e8021814600ba00dcca700372eac0044019994e006663a801999220066653801997560022008cc910023329c008cbab0023325c008cca7002331d4004400f82c2329a006c00d001f060c007c11f001f0494007c127001f329c007cb7902c10036090800d823e0036092800d824e003604c800d824603aa005cf4d00173244005c14900173d34005cc9100170484005cf4b0017047c005c1250017049c005c11b0017325c005c00d0017003c005cc9500170b8c005c8eb0017001c005c14d00171e34005c0c90017048c005c5090015003e090800f823e003e092800f824e003e051800f8246001a006c2db001b3254006cca7001b2de40ac400b82c6002e650800b85b2002e005800d84820cc2005c053001717a4005c0c5195100167908f408003467c000c001000b0354002c021000b236c002cca7000b2eac002c36d000b32a4002c0d7000b2fdc002c029000b00ac002c031000b4064002c023000b04f4002c019000b323c002cf4d000b0a14002c01b000b3f7c002c00d000b0014005ce67001703dc005c02d0017001c005cc9300173ee4005c0b10017002c007c081001f3c5c007c047001f3e7c007c14f001f01cc007c043001f00cc007cf21001f0b0c007cc87001f173c007cfa7001f044c007cf3b001f3ccc007cf31001f003c008c8810023086c008c80300230194008c809002306f4008c52b0023009c008c0ad0023012c008c44300233934008ce4f0023040c008c0b70023004401ac28d006b07ac01ac097006b06d401ac5fd006b030401ac865006b327401ac13709a5001606a80058042001600080058046001600c8005991e00167a68005806200160428005992600164348004805b0064016cc8f005b006c016cfdf005b04f4016c645005b0104016cf4d005b0354016c021005b0004016c031005b4064016ce67005b03dc016cc93005b3ee4016c081005b3e7c016c0a9005b0094016c17d005b17dc016cfaf005b15e4016c5f3005b025405e400d81aa003646d800d80420036000800d994e0036014800d8056003600c800d991e0036142800d9756003606b800d97ee0036836800da0d600361bf800d886a00361fb800d8a5a003664f800d8c4e0036006802d809e00b605c802d82be00b603981e08047329c011cbab00473254011c01b0047323c011c78d0125006e000801b8056006e653801b8382006e06a801b91b6006e010801b9756006e5fb801b874a006e1b6801b9952006e06b801b8062006e142801b85b6006e402801b8662006e24d801b8946006e0db801b819a006e2e9801b993a006e643801b800e006e29d801b845a006e02f801b82aa02fa005c0010017463c005c0d500170084005c8db0017329c005cbab00170db4005c0290017026c005c03100170064005cc8f00173d34005c02300170214005cc93001721a4002c001000b329c002cbab000b236c002c13f000b10d4002cc9d000b0084002c0d5000b00ac002c031000b00a4002c285000b0db4002cca9000b0214002cc93000b0234002c585000b3edc002d18f000b078c002c40d000b026c002c441000b035c002c455000b4484002d019000b03c4002c12b000b0014005c03500171054005c1010017006c005c2db00170abc005cf170015008e06a802391b6008e01080238002008e65380238056008e00c8023991e008e14280239e9a) (ReplayFast.packedGroup 5 0x6601380198096006602a8018804f324c013c037004f3c5c013c03f004f399c013cc95004f3f7c013c13d004d0116653804580ba0116027804591d2011602d80458092011607b804580be011664a804587e20116075804580960112024cca70093013c024c04900c33244030c0e100c3001c030cc9500c3012c022405f80ba017e02d805f994e017e001805f87c2017e07b805f8286017e64a805f990e017e00c805f8042017e654805f8036324200cc04b0033013c00ccca70033006402fc21d00bf073402fc05f00c309a4030c067101d017601a8c8e80b7328402dc029192100860278020807b05dc01ec1ef02f500c664880318f2e00c201cc8d9029500660038c908023004400c4023802200f2001c0030045009e0138038808b0044022402b8056026a00ac01500450166008880480af00ac206405580220cc2028c2e50045013e1428022809b33bc011404b85b6008a024c1af0045011e17180228087070401140419a2e008a01fc2a5004500ee1748022806f0a8c0114035992200d60178134801b00345fa4033801a2fda010c021039d00c60828c90804b19140204017804e020a002c027000b3f7c002c025000b17dc002c579000b3254002c13d000b1914002c041000b001400bc637002f03cc00bc0bd002f00fc00bc0bb002f419400bc05b002f3e9c00bc5cf002f0b0c00bc08f002d00be5d58ca6805b1f04011402b801a463a014cca7005331cc007402780224062011c011192d008627a86b0803f324400fc713003f04a400fc1630981006e653801b98ba003a008c01b192100160bb800582fa00167d780058be600162fa80059f7200167d580058b0a00160ae80059e120012006c00d00233284008c011003f31cc6534011801e3242006c00d00232fbc008cbed00110036648800d803e003664b800d804200360d7800d87e20036008800d991e0036142800d994e00362f5800d801e0036069800d800e0036638800d98ba00360a7800d87fa003664e800d80c20036654800d990e00362cc800d87c20036458800d810e00361fb800d993e003605f800d825a003608b800d801a3252010cc9100430044010cc8f0043007c010cc9700430a14010cca7004317ac010c00700430114010c2db004318a4010c09f192900466538011802200866488021975603ea00fc01b192100465f68134801b24040b0400b801a002e64a800b994e002e008800b991e002e648800b8016007e64f801f8036007e007801f98e2007e64b801f80a6007e639801f85c6007e16d801f9942007e296801f850a007e198801f8202007e4758088801b329c006c119001b0044006cc91001b)) (q (ReplayFast.packedGroup 4 0x1401bc0b5006f115c01bc517006f0d0406f4035826a323a019c02d026100be01c8c90805b00bc64840298052324200dc01b1921009e0168c90800b3e7c002400180023242011c15b1921001e0038c9080433e7c7d5401f91b2324200ec01b19210066648801981d203d2007cc91001f014c007400d801a00666c58032802b016c00acca7002b006400acd5d002b292400aca55002b00d400acc8f002b007400ac00b002b046400acc93002b008400ac04b002b329c00acc91002b001c00ac02f002b010c00ac04f002b005400fc055003d0086005802199260086653802181c2325200ec019003b295400eca49003b329c00ec079003b078400ec01d00433254010c3fd004321cc648401d803a008600c80219492008652a802183c2008603c8021806a00866ae802180b6008665380218042008e07680238046009e0ee8c928047323c011c04b0047329c011c04700473244011c09d0047008c013c01b004f1e64013c003004f327c013c08b1951008600c80219492008603c802187fa329a00ec035003b013c647401980b600667cf8019a33e00666538019800600661f0801980ba00660278019808a00666498019808200666488019806a00660a780198052006600d8019990e00668908019995200660158019888200660108019803a) (q (ReplayFast.packedGroup 3 0x2001c0230007005464e4001805a000600080039926055a000c01900033284000c00100071104001c00f00074484001c033000704f4001c0250007002c001c03b000700d4001c13500073d34001c03f0007399c001c0070007055c001c015000700c4001c01f0007329c001d19f00073ee4001cc9d000700bc001c627000712d4001c3f1000702e4001c0110007000c002c081000b3c5c002c01b000b2cf4002c03d000b3c84002c013000b0164002c1e3000b00ac002c00d000b3d04002c0f9000b012c002c057000b057c002c021000b3f7c002c1e1000b054c002c5e1000b005c002c1f5000b033c002cc9f000b) (ReplayFast.packedGroup 2 0x2d000304d4000cc8f00030004001c04b0007006c001cca900070144001c003000b013402c40038002000e016800391d6000e00d80039952000e02880038096000e004800380a6000e0018005802a00166508005993a0016013805880033254000c001000b007465440018052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000000000100002000200000010020000000000000210000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000100002000200000010020000000000000210000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000000000000100002000200000010020000000000000210000000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 57, 113, 124, 153, 169, 188, 249] 0x200000000000000100002000200000010020000000000000210000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
