import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11b806)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac2682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e638c69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd65a5348)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c632c61883)) (.fork (leaf 0xea19431825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239462865)) (.fork (leaf 0xee1cc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x109151) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10f1d3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xcf597242)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14624c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c4c859)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2944682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0xde1b435863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x11718d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f89d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbc5712e0)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2744c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12581a)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1111c5)) (.fork (leaf 0x1ca1a432845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb355f2bc)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde19c27847)) (.fork (leaf 0x1722a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14e29451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61d439863) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec578ab)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x103145) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15a2744680d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xde1a433827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb956b236)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762b45582b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19431825) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee19c2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb155b2b4)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba15426845)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16224447889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd159b244)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c6584f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23a473869)) (.fork (leaf 0x15224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11e88c)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b23544c859)) (.fork (leaf 0x10a16f) (leaf 0x134838))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12689c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19631c61883)) (.fork (leaf 0xda1a432863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1de39c678c7)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac3182b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xcd593242)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4c821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220430841) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d80a)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e440879)) (.fork (leaf 0x1622b45288d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x6604c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3a473867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x340580a012223846010) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd4da2246)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca15422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239454869)) (.fork (leaf 0x13623c45883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f88e)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce39471863)) (.fork (leaf 0xf21d439865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2ac4782f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c234467851)) (.fork (leaf 0x1d21c434865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x15a2744688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8569236)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba16c2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x124898)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xca18c22825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5)) (.fork (leaf 0x1422744681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235469855)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x122894)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1121cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a631461883)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3946a8c5)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x121812)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12c828))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbd5732e4)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf61cc35863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca19422825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e434859) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1a228448889) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x13623445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4d82302)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61d439833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc5388f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722644b889) (leaf 0x144681286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe05b924c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x202304588a1)) (.fork (leaf 0xe619c31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d81b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ae354698c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b452825) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de39c678af)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xba56d236)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c69897)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda14426845) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca35462845)) (.fork (leaf 0xda1a432825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb255d2b8)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63dc79873)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd1d9c336)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x15226444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdf5b724c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c631c61883)) (.fork (leaf 0xd219431825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1cc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xce595242)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbf57723a)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45682d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c53867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb6565234)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x132834))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x13625449883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4246)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a433829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19626c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e61cc31853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12781e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x112a23)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x10e1ed)) (.fork (leaf 0x15a2444688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c31827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10613d) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e634c59873)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x124818)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d432863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239452865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2bc53827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f63d479873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x122814)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10413f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xdd5b324a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc35863) (leaf 0x128820))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762744d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x115623444))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3785f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3384f) (leaf 0x133836))) (.fork (.fork (leaf 0xda17426845) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b45588d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12589a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1181c5)) (.fork (leaf 0xea19422825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5a034)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021e43a839) (leaf 0x138840))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613425843) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16228448889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x11e23445883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc4581300)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x118a2f)) (.fork (leaf 0xe619c31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4e89b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d439855) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x10c145) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1101c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1ae34c63897)) (.fork (leaf 0xe21bc35867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762bc558a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x141852))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1a432845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x87)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xda19426845)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd1d9c244)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21a433865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c64869)) (.fork (leaf 0x19224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c437851) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdedb624c)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631c61883)) (.fork (leaf 0xd219431845) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744d895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x109159) (leaf 0xcdd94242)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12222408809)) (.fork (leaf 0x1822844f891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11d88a)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45688d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x6704e)) (.fork (leaf 0x1be27c4d81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb5d64234)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1da1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x12e25449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd55a3246)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623c45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc658523e)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023846f8d9)) (.fork (leaf 0xe618c29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2bc558a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe0dba372)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e2744d893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1e234467891)) (.fork (leaf 0x1d21e434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc678af)) (.fork (leaf 0x15a2744888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1a433847) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec3585b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19431845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x85)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x20230440841)) (.fork (leaf 0x15229c52889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd0d9a244)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1181cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11e80c)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0x10416f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12681c)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c631461883)) (.fork (leaf 0x103163) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da394718c5)) (.fork (leaf 0xf21dc39837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3184b) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x121892)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0xde19c23827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc35867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5d03a)) (.fork (leaf 0x14227c4d897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e42c839) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd45a1246)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239464869)) (.fork (leaf 0x19623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11f80e)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2fc588af) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe05b9370)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d432855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10a169) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d452825) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x10e18d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcad8e240)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43a83d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2744c895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd219422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x106a0b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb2d5e2ba)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd259d338)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be33c6384f)) (.fork (leaf 0xd219c32849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc357f2fc)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c434851) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10d197) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1b432863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023fc78881)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xf61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xced96242)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x15222414809)) (.fork (leaf 0x14227c48821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbfd782ee)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b45288d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e27c4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce38c53867)) (.fork (leaf 0xf61cc3585b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a626c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd5da4346)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21e434867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3945686d)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc758723e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12789e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4210fc90d043f243c074421d91ae087646d80ec84371a7410dc90f0ced046608b8119823203aa10cc82b043325644954217911a085e44880e8842b21dc51d4213865e084e19580e2841728b4105c3c90417020407b42078602081e18380ea840b3bd4782417982f23532101c1791a9508060bc8d4883ff05e46a341fb82f235120a3c14718c107de0a38c5e83eb051c62e41f3828e316a0f8c14718b105960b28c5283df059462841eb82ca313a0f4c1651899079e0b28c4a82cf059c61a41e582ce30ca0f1c167186107860b38c2e8397059c61641c9801630920e3c16f1799070e0b78bca838305bc5e441bd82de2f1a0dcc0a9175505a60b48b9a836f05a45cc416b82d62e320b9c16b1715054e5be815382e6054e0a98b6e834f05cc5b541a1944a0a1a044ca250111015e5148056833f0f0c51f4197850a065e4168a40832728bc0c9c09d03270f84085418d8e320636572871683130cec0714181947606062698181852e0bda0bec10f145d05ee6af817b9ac205ee423817b853228ea0bccd4102f300046a14177986e05de3468c38803b28bc00ec10b003b00740884171974605c65d2816d8bae28ca050c5eb0143028451a41679852059e0798c2a82cb311c0b2cc4902c71a8c0b1c6a502c728d40b1c1631485055661b8155951a30e20a8cc6302a331940a4c18d02931b0c518414798aa051e09d8c5681a7184c069c0d3146d042660a8109982604265f38109950e2fa2081cbfd0207040c5ff400b80160426607810997fa04265ff8109828a0426005810982b604260b78109981e04260848147977a051e5e6814797be051e005814782de051e0548147981e051e08481479822051e5fa814797ee051e5f3814797d2051e5ed81479796051e0bb8bba828b2f440a2ca8317a504265ff810997fa04265d9810994ea2ed2005c17900170424005c16f00172f3c005c15b00172f04005c16d00172ec4005c16900172e84005c1490017051c005c15100170554005c16500170514005c00b02cf3c0c0b3cf011661002e0058b3e828b05145a6416582ca2d5a0aac15516c905460a88b74828f051c5c2414982ce2e4a084c16f0213056c084c0a9021305a4084c16b02132f8c084cbe502132f44084cbd302132f34084cbbd02132efc084cbb302132ed4084cbad02132e6c084cb8d021304240a4c153029305240b8cb6d02e32dbc0b8cb6902e32d740b8c0ab16b504265be810996ee04265bc8109821205c20bcc16f02f3056c0bcc0a902f32fe40bccbfb02f32f9c0bccbe902f305d40bccbdf02f32f340bccbbf02ef2eac0bbcba302ef29bc5d2417597d205d65f3817597a205d653f8bd282e705cc0bacb5902eb03bc5ad417382922d720b8c639145d05be5e1816f82722f120adc0a902b705b45d740a982de02a60b880a982b602a60a980a9829202a65bf80a9970202a65bc80a996da02a65b780a996d202a65ae80a981522d6a0b8c16b171d05be0b48b9c82db05b40b7c16b02df059c5c8416d82d22e7a0b5cb8702d7000c5c44169972a05a60788b9682cf051c0b3c15b1705051e0a88147828e2dca0a8c15502a305445b1415582ca05560aa8b5482cb05940b3c16702d33c040b4ceff165d059e0058b3c82cb05145a5415b828e056e0a98b70828f05440a3c14716c105460aa815182a22d4a0aac15502b7056c0b2ceff02cb3bf4596415b80162cea0aac1451691054e0a3815382922d7a0a3c151028f051c5a8415182a2054e0a981559dfa055677d8b2a82a7002c59c4151828a2d1a0a4c14702932d3c0a4c14902a305440a9cef902a73bdc593415180162cd20a4c1451685051e0a381498292054677d81519df22ca20a4c00b166d051e5a2814594522d02005ca2516650026004800b95ba002a0a1c00902872b6c00541418012050656c800a827f002409fcad7001504f6004813d959a002a003c009000f2a9c0054005800a001e53080068277001409dca5f000d04e6002813994ba001a001c0050007296c00340018002000e52c800281e70004079ca57000503c600080f194aa000a077c00101df294c00140ed945603b65138a4c81d728a4075ca25149503a651380e994562922071ca2501c728a452340e19042000a06fc81f0005037640e800281b3206c00140d7902e000a06ac815000503363588006818f17ec00340bf8b7a000a05dc5b3000d02d62d780068163169c00340af8b4a001a056c57f000502ae2ba8002815315cc00140a7800e029e2b88004814b001c052c56f0009028e00380a38ada001204bc007012f15ac002408f800e023e2b480048117001c045c5670009021e00180878aca000203fc00300ff158c000407b800601ee2af800080f3000c03cc55d000101de00180778ab6000203ac4ef001101ce1f6800880e30a8c002406f85420012036c29f000901ae14e800480d309b4000406782fa0012032c1790009018e0b9800480c305c4002405f82da001202ec13f000101160588004808702bc002403581560012017c0a9000900ae05280048053028c002402780de0012012c06d0009008e0358004804301a4002401f80ca001200ec05f0009006e02e8004803300a40004017800a005e0118006802b001400ac021000d004e0028013803e001a008c00500230074003400f800a003e00d8006801b0014006c019000d) (ReplayFast.packedGroup 6 0x4460888a2e869700940754349948a0d2655f84a686670ccc5bd41c18382301a0e3c1c71d910d1e0e38ec6868b0704604417182e22e9a194c329176d0d0e0c38343831e0622013ca39004f00ec013c02705b10d066da8341861236da19fcce9067f1e4c67543359c0e0cd646e8e0885d328e4174c2d705d301bc16c42db8e5e0b6e0ee82db81da09f600280ea84b3349c12cc1551a49095667b825599f20956674825599d6095666e8255954a33520e4c2db147106e63fd87c083231f543e1417589be05d651d8175931e05d626b8a4282df0a5c23441679472059e16f816794ca0b6a0b2c15f02cb1fdc51a415b9482056e13e815b88de10ea0aac7ff02ab28dc0aac25502ab09640aaca3502ab201451741478d421c3a08ac4631485040e27082e882031a0c3b340db945e036e0be80db94e60452054c38301530dfc527400b82aa002e19a800b828e002e0b2800b82d2002e622800b82ce002e0dc800b8322002e00580a98152036e0ad80db82de036e61280db9826036e61380db97a2036e0ba80db8202036e5e980db97a2036e60a80db9826036e5d180db974a036e06d81038c3628b2080cbab02032efc080c10302032f4c080cbd102033054080cc1302032ecc080cbb5020304040e4c637145d040e5e681039776040e5e5810397c2040e5fa81038206302a0c8c19103932f6c0e4c1c9067f04245f841b9839206e608481b983720cfe5fa833f981a0cfe0058c26866b05446374155990605566408155866a0556638815582aa31ca19ac169066b310419ac1ef066b07dc0f2c15118d905a60f28169866a05a60e08169981a05a60b4833f83722fda19acc23066b070419acc07066b2ff419acbff066b308419acc15066b2a2460941c182d207065f981c197e207060ba816b82a62f5a0b4c15302d306445ee41538382054e19a8153867e054e0b4815382d6054e1998152867f05c45d4433586522ee2199c333066b28bc19acb79066b16845bb433396ee0cce02a8b78866334cc198c0071a690cbe6b6832f800a35ba15cca39057335ec15ccd7d05730ae451f429b85360cbe517832f9c720cbe1f28e36853738dc14dc2631c71092651c824985360926124832f94820cbe74d832f92fe3a7214dca3105373a6c14dc4c91d39092674d8249856e3a720e3c1c704933b14124c2e71d85071e1248a4082873b940a1c1431dcd070e77681c380123bba0dcc19103732f840dcc1c703730ca40dcc15b177906460e18191832206e60b881b883230ca45dd4171974605c65198171974a05c60b88191810a28b20a8cc6302a306440a8cc6302a3054414dca3705371b246324191946206466328191832229120bdcd6102f705ec14dca4305370a6c6af432d94660cb64ed832b8d161d9a194cbb30653027c5da432198260c8660a83218cd60c8633280ec863f36bc18fcdc3063f371418fcdb5063f36dc18fcda9063f2b046cf422f946a08be350822f8fee08ba18dc0ed060b04e407542b180020ac615883048623221c528430d94760c36438830d90f60c362ca830d85f60c36076830d90fe294217dc87d05f50c1613b827286071db451942fd9cfe0bf62428e8085f7220c07642f9863628e217ace7f05eb11e474042f1947a0bc617882f5963a22fa178c8b714790bbe18e82ef862a03aa0d5c1dd03550bb64e282ed963a27320c4c33703110bae3fd863c80db0dc4036c06d06ed0ba614b845e82930524174c6c9146d0b9e4f38a3285c71f5c171c7d505c71f6c171ca2d05c728c4171c03d01f10b4e05b8a2e85a311bc168c47101d50b3e10382d8859b22e451e42cb92522902164ce7f0593257474042c791ca0b1e47480ec856f12ec52242af94820abe23882af829a10ea065ca2f01970264065c0cb02210a3e521828f851e0abe23782af88d20abe5488462855328d4154c159055308340fe405580aa0aa62d18a3a842333a4108c21119d50a9e51b82a78d8a0a9e3aa87c2854b3b2c152c52d1d99090e51b82438fba090a124cec304933b14124c249054b277c51e4231946e08c63ee8231941208c2151ca3705471fe4151c74f0f8d0a8652182a189a6129a14fc7dd0f85090e51b82438d7e090e30582438ff6090a14ec23d13890a6664e8cb28227044c517428d946e0a3635f87ca850f230451e4245946a091640182458bc609163a98244848327bc1204285890e293a13cc6810ced04fe757813f827e3ac2138ce0704e30e1c70440a19cfe028674080a192d602864b680ec813f027c050c0a1145d09be6ec8dee84db390c136c13d1c89099e7678266821f28bc087c257021d09ae3c38a348283050476c426782823b5a12ec25d1479098e47c826387c628ea115c6bd04571a741154261929a290a122c2451469097e39f867684bb0d5412ecaad06ad094e73f825388e63a02124cec30493144c76241419da605060a08ed4848f1d5c123c75501d109164fc82458d421dfa11ec89d0479090e3e2824396261f2a120c9f514a108c635f8230847b226c0744239946208e63728239960a1b8a104cce904130824675423586460eba119c46504672acc23342318e9e1f22117ca35045f1d3c117c9f90efd08b61f784a6810b0214116c5d9147908ae079822b8e8e08ae33f867684531d1c114c9dd138d089e34e870e84470e14111c38101d508864ee822193c2)) (q (ReplayFast.packedGroup 6 0x6140c8c19d032306445184249863a092644082499116092618a831a840b1cac102c1d905b507be51b81ef8d9a07be3fd81ef8c2e1f02079c6cb01e7240c079c0f303df1a740f7c68304bd0236132808c80b70f9c02d40598a9a01620a9c15303dd05ce0a98173980605ce0b982058492306a0e5c1530397072c102c2051809071e20681c6827f04fc2084443881a1042220ce7b1d1910fe73e8e8a887b39ec745443b9cb239aa21cce591cd110de71382008867381470c44319c063862215ce051c2d10a67018e16884f37646f844239b62371a210cdb31b8d107e6d98dc8883b07d46cd41799a2205e220dcd1302f110666738cfa882f339c67e44159976333a005c00b195507de0058ca883df300c0e5415383de054e0a98bd883df2f545f741439dba050a0f2cedd1dc102e605c8c92834f02e4648400b8172002e0058c9482d3069c63d40b9882a02e60f280b983ee02e60f780b9817205a60b48c42882b069c63f4413834e31f20a1cedf028505067688140838f3b040e344119d7e071a1a3cebd068d103e75d8346827f3a6409f440d9d2e04fa194ce9506510a6e749832884073a4410142019c6a08020ffce3303fd09b6718826d84da0a6e14d8e3c84db09b472443319b460cbe0bd8d8c83eb35740fa41f39ab607ca0f5cd5903d50ae66aa81e882f707ec0bdc2b902f70cbc0bdcd5302f705ec6b1432f865e35c215cc2b91afd05e6691817883c334840f041bd9a3e06f212ccd1b036d07ee20581fb83f6096619882599a32096612c8d2886630cc469b440b9a061026676840199ae0ffe66083fd99620cce64d81f1990e079e0a88c74839730640b94151849205460a881cb83e2072e0f381cb9876072e60b81ca82a305446334249980208165ea8bea82e32da40b841c396ce05c20a1c2050287070c0a1c1431dd5070e0e18ef2840b0814124c2490667050c774424983863bc209fc13f04933ab4124c2491d4504fe09f8eb686530ca4199ceab066709247504329827e3ad2101c20306533aa4194c2491d3d080e09f8eb284030804101c29b1c8108061368e4c83ff07fc100c29b1c7d07fe1368e4a83eb07d40ffc1ff040305ec6b541ff865e35e20fac2b91b0d07ce0f981f583ea07fe0bd8d6883eb0cbc6bb41f3857236120f5c1eb03e707cc0fac17b1acd07ce1978d7483d70ae46c141e983d207ae0f581f382f635920f5c32f1ae507a615c8d8082f305e40f4c1e903d7096469841e9866234fa0f0c20303c307840f4c2591a5d07861988d3c837b08040dec1bd03c3096469641bd866234ea0dbc1ff036f06dc0dec2591a5506de1988d38834f069c0dbc1f5036f02e40dbcc3f03d5069e0a88c6a82e705cc0d3c1f3034f07a40d3c1e1187905ce0a88c6882e306f40b8c32902e305c40b9c1b702e705cc0d3c1a706650fd63478a3287e316241f8c03f14590f9620483e594860f961fe83e5920a29021d7cea5075f05d4753431192120c4634183118e8e09a2186ce2d061b067c715426384c60c361f28a2e85f71e2c17dca3b05f71e3c17dc79105f71e3417dc30d05f720ec17dc0ed05f7165417dc87505f70bec188427981e609e203ec0f100fb026c03e42d3947e0b4e47a82d391e60b4e16983ae87db276c1f6c907138d086e079821a86f30ddc1bccab306f10fae51983eb8ede0fae575876c8457243c11543e988be290a1f1c78514690f7e3b58a3287bb1da451943d98ede28ca1e6c78314690d461a88a3c879724ac52043c790e228ea07dc0fb14590f161d78a3e878718a451643bf8f8e28da1ddc7c3146d09ce45d8a3c8003000413943b3917a28f21d8c87b14750eb64398a3a86a70d4c51e435986b228f207ac0f5145903fe07f8a2c81ef03dc51640f981f228b207ec0fd14590b5e16b8a38805b03bc01642d585aa28e21d5c43f14810ea621d8a40874f118452143a388d2290a1cfc46714850e6e2328a4282ff04ec0bf41b5836a28c20d7c1af146106c60d88a30836706cc5184399894e2912134c0f30ced07f60fe8a34800f001c13442df85be28e216ec2dd14710b6616c8a38870724b45204381925e29021bfc6eb14610dee3728a3086e724c452042f785ee28ea004c00914350dbe3e48a3686d71d9c519410d821a28ba085c10b145d0da607885c086cf191c51743618c7a28ba1a2c641145d078e3e28a3683831f0451b416b88ea05ae23d8a4e807f00fc51c40b983c602e605c816b983a05ae60f816b982a05ae609816b821205ae0e0816b817205ae60e816b821205ae609816b982a05ae60f816b8ca605ae517816b97fe05ae601816b97da05ae0b5834597a20d160698bd2838328b40e0c11f03832ff40e0cc0303832fb40e0c16b028b2f440a2cbd3018b031451f40b9868a02e60e080b997fe02e65fe80b9828a02e60e080b997fa02e61b080b9868a02e605c836782d60d9e5f7836797aa0d9e0de836786520d9e0b88367836e0d9e0b9836786660d9e0d3836796ce0d9e5338b6886c307041b0cbfd06c30d141b0ca2d06c32fa41b0cbed06c302e40b5414597ce05165f68145828a05aa05ccbd1017302e45e9435f946e0d7e3e1835f96121f1a153ca37054f1f7415341ad835a28c21aec9f906bb1d3c176435794860d5e294835794860d5e0b0810286ab033c1aac0c901c50d3e64b834f8e4a32621a6c3fb01c5) (ReplayFast.packedGroup 6 0x119221bc109086f072c21bc0bf17f9107609d80ec882728fc209c235157d071e51e81c7896209ca0b8c171038d0c361868436840705c4101426d861a09b20bbc177082509660c1825883d7060c0f541f3830607ca0d3c183083905a60bb81a682a305dc0b44041808205460bb8150817305dc05c417b82ee05ee0c1817b808205ea18ec177063b010418e425f82ee097e020825e836f01040dbc177036f060c0dbc1b71ba107ee02081fb82ee07ea132c04104cb05dc132c2651a09079e0bb81e78082079a0cec177033b01040ce41cb82ee072e02081ca821305dc084c041021107c60bb81f1808207c60f88cde882b002c20a443b82e2110a09fc171027d0ca60b88328853705c414d41c3838610ea21cc1c3087107fe18681fe84030c34100ce29040113ce0e18e5489e3070c72b44ef8c1e13be30880e8837306e451b44ed87322a6a275c25509d732f466344e98f3e13a63cd80ec84c3290c130c0ed04c31164130c83b04c103ee07e80fb94c603ea273c89509cf225c07444e5945e139605b811080e30e3c038c07101d509266da8249849236da1c7c389071f0e3c5274085810a28ca271c74f09c727ec4e244df8e9e28d226dca3d09b70ef412e44d9982a13663298c12828b2f440a2cbd3028b051426cc60d145905ce51e81739bbe05ce138817289af28dc26bc74f09af28dc26bc2a309af1fe426bcb070f81133e3fd871883ef10440fbc1f701d1047e73f811f823e3a02266c041099b05dc266c19d099b0d3c14c44c9948a132626084c9830a0e62123ca37048f078c123c36f048f185c12344c59b42131651d84c59b8613166e284c5868213166d484c59b12364a11aca3f046b0ef411a44bf828212fe20784bf84ce12fa25ec73d1465120e4ae84838906290a1f8c7d5146507de52081f793b207de41482ca801705dc005c1f700170fc4005cc8500170ebc005c4bd00150fc60d3800a875f075c63841c3948a070e72781c387ca39420bbcc3702ef070c0bbcc3702ef30e40bbc3af02ef05dc51943af829e28c20e1ca4103870fd461c4171875e2912020c04102e305c40e1c3f1038501065188041947201060e18041808205c20c1c18314710c361868a38897f3b8c0a144bd82d202e225dc34f18e512d652184b5852e12ce26983e88207040c521411f92f2047e4bb80ec817f305405fc11f182500c605f8031815603a2016c04f005b00c40164197947a065e0cb84b38baa0b32258cae9050d0ade15b8a40819b0dac066c0cd07bd0a4e149800084670b4411943e3946a0f8e4fc83e2895f290c257c157095f11c411941739bce05ce6fd8e0e82a728cc0a9c3dd02a72be41ef410982a604260848172895b276c51944ab9b2636a2254cc9709531ccc64c44a7947a129e04184a7870a09720ebcc9703af075c64c44a59c0e12961c98e08894714a4251c29709470dc4251cacb06f9128652184a1822a1286558839e893739847394499813a042a24bcc97092f1cbc64c4495997e331a163ce07058f0b1c70444939486124e28c849388da0452248cc9709231cac64c436788da0d9a247c11901f10f8e51a83e38f1a0f8a246c085091b175407b4137982a04de6098137826204de09b80ea890b09a4074447b945e11ee12b810a88f337fc70941839a9e060e1418d5080a301440c1436788d6293a1a2ccc719b909461b3825195de0d12068ca2f01a30344128c25102150b9e4f482e785ce28f2063c36b018f031c181438194820e06260838194620e06345838192fe0e02135c26b146911d63ea828c88d302f4234c0c101c50a0e0cb8283850628f2233ca3908cf1304233c03d05ad0f8e34c83e288cb1f54232c6bf0f9906d651881b5835e06d654581b488c728c4231c2e908c7112c0d7446182ea118626983c688bf1b3c22fc18b03811176366845d8d9603a222dc18701c50f3636383cd8d8a03a216ec2d905bb2aac16e426b8bbe09ae3c7826b84d60f3658183cc88b3256422cc95b01d906660cc8459830a1166518845982920a7a22bc3e508af0fbc22bc40308af290422bc9db138d05b60b68a2c869b0fe41a64455947a1156227845588961156041825c88a709d400041838062060e0608183830600b2105c7db04171f5c105ca2d041702f4105444f839e113e0e98222889b08dc226c23f077d112e0e7844b83a603aa224ca3908930a04224c4c705ad0b9e17384498a262902223c033088f066c01644458c2a0da2208c907082324240744197832e28e2206ce13081b3854206c271081b37ec206cddd1bcd102e51b840b8d7e102e3ea836e8813290c204c46d081314641d14401945a100607f840194da03e21ffc4b707ff0ab41cc415f9486057e294815f82be0fa21fecde31bf90f9e6f18df6866736ec6e843319b1e369215ccd8f1b55096612c82b8865f33bc682431d83e2336218dccc319b10c566618cde83cf079c659415182a2323a16dcc77191d07ee0a88c8883d331dc64441b782f606de1988dbc82f705ec0dbc32f1b4d05ee0bd81b7836e07a60f481fb83f6355a0bdc17b1b2106de16d81b7836e0c562058d1c85b7099416dc4091a0d099612f8265880233c212fc1f104bf0ffc66d41f183e2097e1fe8cc483e3079c0f8c3331969079e0ce81e783e2327a0cec151033b079c6454151839605460a88c78832306640c8ca370323))) (q (q (ReplayFast.packedGroup 6 0x13645ff401f803e072601281c8883b0e3420ec8e5083900de012803688cb0a5c232c52908c915b651b856d8fae0d7a2b5ca370ad71d0c1af42ef9b6a0bbe1778db68ad306f42b4ccf31a1111fe6da847f88fe36da166c17304d907d651e81f58baa0b320dec1f5037909660fa825883c307d40f0441b83ea106a0bcc1f502f105ee0fa817a836f07d40db448f945a123e031848e859b28f4166c9dd059915262948549812a0dd220ec41d01d50da6042836986d215263a48a32880328cc200c5d50a9100de5168037806e1002188c69b0621159e522856787de159625c8398823b36bc08e4495866a37ca241ccf709070954241c33f092912062408483890603aa1f2c3e5148913a62748a328ac7325c2b1c735193115866da8561911636da2afccf50abf32f418d44c3898628e2239ce7f08e73a04239c96d08e50bde38c82f78e2e0bde02a82f782ea0bda0a7c14f14651576519855d8b9a15763a4836a8967290c259c4b30abb134c2aec06107450d862f283608ab708fc1b544b38966290a13cc90904f10fa652183e982c20fa22acc5391389155e04e855787ae0dc20facd1703eb08fc68a40b983ea02e605c85578aaa323205cc0b91949155664b85559932155654f8c848aa737342a9c5391b9511ce73f847388e63a022a8ca330aa31d0c2a8c9dd0aa317542a8c14f0aa31f5c1b5454f8cb2153e32f80ec84ef28e413bc4b704ef09dc16b402d831e00b22a6c7451465152e30a854b8c2e03a2270c1d509c3074452743a7945e0e9e1eb801c8207290c081c103074f13841d3c297074f2b3c1d34549946615264ee85498fca15263a384588a8731cc2a1c2db0a8728c42a1cca10a87328c2a1c1d70a8732140f443b38766067e0cf8a3880ab168402ac055145d14e619e8a3e859722ac16545379d060ca2278c7f9038110665228544882f106420bc41709e333a4278cceb09e33384278ccd509e32a9466940c79466031e4ed80c68873030c100c5090775070e10081c283d7080421c41bd837a07aa0b4c169194907d605c8ca6838713c40e141f389e2399a0c1c1f30307060c0fac1f51b3914d60f98d988a6707cc6cb4531818a14c63068a2e847f14c411fca33047f1fac11fc23f145914c651885318fce28ca284c0c50a1318645174113811e044a0fbc1f7148113b62848a44895b04d4256405d837e017223ac74307d900b6059802c888f28fc223c3d3088f0aac1e24381896e0e02222c475146d0ffe3a083ff8b9a1112192c3ff14890afe15d8446843308645204269857e09a2159c2b3064b1014192447f910211fe177847f9116107217ace7f05eb3a0417ac2f508fd11ce245847287e713b452242b187e60ac619b82b1852a0ac216ec2dd1471068614181a08113021404442db82ee0b6a048ca2f01230244088452f93ee273a293c9dd139514964fd89ca8a471014291c40701c5147e3a189c688b319fc1b5432d94660cb62ea832d8fca0cb2134c405052507fe71181fe8227044c52040d38d36034a089c45902271a241e540d38d0609a2027c04f0225031606280d381a628b228eca2f0a3b044428eca6b02250c3618684388a370b245214519833a14660f38519853214660eb8c8489e7383c136c4f304db3884136451792e23a02087ca2f021f014c0874125802a04960098125982a04966098125826e04960928517945a145e26c8a2e898b1fe451744379b4210de1798d9e85f336d417cc2f91b6d0c5e6db83179b6a0c5e18b8a3886cf36d41b3cac11b6d0c7e517831f87c20c7e029811285cf2914173c4c105cf1b3c1cc4211946e08460e0821195ea0dba09ac2e7146503ee07d8a2c825f0d9c097c12f026b04d41684209946a08266698209867e068e66e8cf282d728b40b5cbe9086d047618f84c48237084408dc209149d00ce01982d681cf046c073c11d01cf05ac08c405d80ba039e00c81a281cb0394073c0e70a2f0ba408c425599f2095612a851799a6337223fc47f149d0a1673f82859d020a1617e82848a2b33a428ac4e919d5140e51c85038392140e55482d8829f053c281c68d146111ce23985038912140e521850381d6140e4b585028a270ba4289c02701d514462788e64830f1f540c3c7db030f28c40c3c1870a09142e24e839e8a1313741ff43e994860fa626a83e88a0f290c283c4d5073d1206240850792ba290a086c10b021b29e4086435986ee0d66557837485070a0c51c4353947a0d4e1ac835394da0d4a256ca3d095b141c256c281095b12b4520429f946e0a7e1e6829e8a0f28f4283c3c906b105b603d816d80ee05b62838a36810b02140b645059462141626085048a0f1f54283c3cd0775141601e81ac859f28e4167c2ad059d027e04f8505813a08ba281c00301d9140651c85018792119a27fc149073113f651b84fd8e8613f63ea835e89f713ec51b44f589ea28ca27dc7f7081513e651884f9829e06c227bc7d509ef1f6c0d744f58e860cb21fac17d07eb00ac085414f829e0fd61fa8a40897b28fc29f44b19b3e12c66e081ed9b160cc20eec4bd03bb07b451a4117945e045e08b81dd81260442017c0f7005f00bc07c41d9992e076664c81d983b207760ee80ea88cb0f84232c09d06e108864ed8221844211961408a4080c706b4031c063035d114e08d8453823a293a192c32508a70a5422944438ff6) (ReplayFast.packedGroup 6 0x304a2d3ca330b4f1cfc2d3c7d70b4d01ce0398a4e8baf04240f445bd9b8614b22b0c03d0ac30f0407b455f8b2a157e2c9855f8ac2157e198855f8a2a15fa148c5910521119e7008e12808f011c168432f992e0cbe0ed8c98800b3354002ca35000b0cbc002c0050abd106e2de8c9683cb28fc2a241838836060a0bcc1790305069e0bc81a6828305040f2441588ce10522c8c4671bd914b62338dea82d305a42c840b9817216420f0cd0f03c112fe65184be85ef14ac17bca4305ef27fc17bc52d146906360c682f68917122c51b40c9819228ba28fc51f146d00ce0198a3887d30fa452141138146044a20ec5d7147d096620e8a36836706cc12c424d945e0936229824d849a293a0d1c03d03470f040d145ab982a16ae60985ab8b5604da080c1011465099613282588baf0aac2ebc585159115360aa8210857f0afc73f4091812228ba182c3050a990a6614c83148ba30c6c2e8c597053106ce65e8264836306cc0d8ca630361128e1e984a28a87150c25f45939b82164a20ec60b083b1fe420e45cb945a172e01e85cb85c6172a2e7c15506dd172e07c85cb846e0dba28ec1190a3917263fb8210860b0c1467942e187820b82149c52905270a5c149c3d305270a4c2e4c2bd0add13c651f84f1864613c61dc83c48347081c17040058532001600281a383460762095cc15025704ac609413b982a04ee609813b827604da245c54b09e112262f183fe8327064c5174305867e3352050ce7f01433a04050c0a1060b122c182c489060916ae002854e8b4b16ac517457399d215ce6758573841a169224bc3d70ae5043604e810d84b60432197ccd5065f33cc197c55f065f125c28a420f84b2083e197820f99d2083e675820f8a2a083e10785c9841a09f22c6c23f0b1902ce0e880b28b7f07cc73b41dd97ce077663981dd8b7e077614c81dd800a077228cc491049112c66da84b19b6e12c62b08518892f125c14c43678b260d9e1b384b08b8f36a42ca44c58722131605b84c4872314241c8c0c303810e2e703838b9c120e2e1c583918722293a0d6ca31035b00f40d64133826604ba2e2cd0d03c1170e73f85c389023a0220ec737083b1f5c1df4393872610721e1ca39078700f41e145c1994212fa2dfcbe70b7f28b42dfcc730b7f28c42dfc2990b7f03142dfc491064115be0c4856e85270a5c149c18905270a4c2b745bd840a32622cacdbf0b25064e12d8192827704ec2a743ad8b2a0eb22ddc1e9053116e66f38dfa857f0afc74045b7853233222dac29906350d1e70383479c120d1e252841c84cf0d1c133441d91d210722d9cdbf0b67164c6f345b18fae15aa2cbcc970b2f32642cbc1d90b2f04e42cb45af9bf613ca0decd09037916b614c85ad99923372148cdff052310cc148c40d05230c34148c1ff052310f4148c511052339dc148ce8705230a6c09f400185220002064c0c90b5b026408542bf89120afe24580ea816708ec0d7404d809a02ce05982be849b09340be45ab813a04322d4c0e90b1317941ff451f8ff6147e0dc851f961a078a199c33106650f0e51c83c387820b5a1d5c9dd0a3d0cae519832b93ca0caa1d4cce90753162467540bb81760f0a090c3ab02430ea4090c1350241168664285a08b4f1754080c9e5020116860fd85a08b3710f42cdc5110b350ca6194813e8b4b162407545a3894a168e075838d9c0e0e361c68e088b430a642d0c4bb0189166e73b859b9cc214de74385379ce614de29b813e8b2f1cac2cbc72f01d915f66748cf289330f5c24c4553827203b21d8c9dd146502c605883c2842b28ec10ac21507632b8c1d84519910203b2266cc13099b0494266c01f01d5103e207826680af015402b41dd83ba15f2062c1dd018b031428c442783ba109e06284cc8667154c19944158aa6109a137c55304dd01060628040863b031418ec1dd0639097e062825f83ba097a0fdc0c503f50996062826583ba09920f3c0c503cf07740f3419d818a0672084c0c502110a660ee829883e307740f8c0c503e10a960ee841480170774005c00b054b32ec6684141854a0502133c2a504cd164e2a98dd48b23077465c44bf83ba32da233c5531bad04860a7836a8123092c048c121012106de51c81b78782119a0bdc1dd02f7154c0bdc0c502f705ec0dbc333036f162c0db413f854a04fe09f84be8037006c17f43e98a520fa22c6ca310b1b00f42c6458f93b6147a2c6ca310b1b052c0d6c4c703590b5651c82d5898e0b522c5cd9f0b170d9c6d042a5854a162e2c5858d94861636765858d93fe3b32152c2a51469162e765858b8a563b3212acce304a916263c98589841e28d20eeccad03bb07746574587946a161e66a858799c213aa011c02301d5161651f8585878215d201dc03b059d160e1eb8a2e8b03144473b4033879200ca22dc18f08b515fe19782588afb03142bec34f0afb28c42bec1d90afb049428c457b99d215ee1068cea8347083c0d1ccbd034733ac0d1ccc7034515e651f8579878a2afa2bbc14d036115d651f857587b615ce05b83c4839303140e4ca2f03932ffc0e4c0bf033905ae522853e828b03140a2c1c902d503165e880c597a603160a280c5818a28ba2a6ccc90a9b33742af41dd83ba15362a68a368ae314cc6d6456f81c615be04d837089b31cfc26cc74101d1072e51f853e8393072c0e4c1090393)) (q (ReplayFast.packedGroup 6 0x28bc087c053021f043c0bec5cf02f9066e2f8819b9482066e519819b8faa066e345819b93ca066e0fb819b945e066e0e6819b8e86066e2ae819b865a066e516819b8776066e1f2819b920e066e1e6819b9482066e519819b8e86066e196819b945a066e0fb819b945e066e26e819b8352066e261819b8732066e51c819b83360b2e0ca82cb947e0b2e0c48584835329040d4ca33035307340d4c74303531f540d4c4f5035327940d4c68b035307dc0d4ca2f0353014c0d4c5f1035313740d4c2cb035323fc0d4ca4303530fac0d4c1a906ff1be41bf43eb86de0fae20c8a3e877729041ddc9e5077728e41ddc7430777271c1ddc5390b090b2e16589c6839b28cc0e6ca41039b1f540e6c4f5039b17540e6ca2d039b07dc0e6ca2f039b107451c41a982aa06a60c281a9873206a60d481cd839a0eee3fb83bb82c228d20fbca4103ef28cc0fbc9e503ef1a2c0fbc7d503ef17c40fbc55d03ef07dc1ddc3bb07d71b1c1f5c6c507d70f341f5c4e708e90eee51983bb8be20eee2f982bc83ef28cc0fbc7d503ef29040fbc9e503ef1a2c0fbc55d03ef13740fbc3eb03ef1b1c0fbc6c503ef0eec0fb43eb94660fae2f883eb8be615021ddc4c307772b5427f431f91fe290a153c3c1054f11a422342798a7215d20c9c33700010346137842880df1734195406980de01a606881448097012c034c2ad1471012e51f804b84f2012e517804b80a6012e025806980d2064e1f281938b52064e51981938faa064e3a181938be2064e14f81938756064e17681939482064e44b8193912a064e3458193879a064e15e81938402064e1f5819386de064e0c982a78eea28d214fca2f053f014c14fc3e5053f0fbc14fc3fb053f290c14fc355053f0d7414fc193146909e62d48279946609e63a182798faa09e6025827987ca09e62f88279875609e644b8279912a09e61e68279857a0892068c24317d1012e0258a3e81271d0c049c9dd0bdd012e025809386ae024e2f880938b52024e1e980938126034651780d18bee034602980d1813a034651680d18326034606882798a1209e61538279946609e63a1827993ba09e60b6827989ce17ba049c09304f31d0c51940938b52024e2f880938096024e1ab8093812609e636382798d8a09e627382798bde09e64ee8a32812717c4049c419012717cc519404b8d7e012e14f804b946a012e2d4804b8be2012e13c804b8096024e3a780938bde024e4ee8a3280d71f742ff404b947e012e517804b80a6012e26e804b87c2012e521804b852e012e17f804b80d6012e2d4804b8e9e012e2f8804b8966012e520804b895e012e1dd804b945e012e1f0804b8e9e012e08c804b898a012e18f804b8126012e0258a38877728b41ddc7dd077715141ddc21107770eec1fac15507eb14241fa44b3945e12ce26e84b387c212ce52184b3852e12ce3a784b393b212ce4e584b385ee12ce25984ef89de17f651685fd823217f626285fd863e17f604985fd809628e2277c7dd0c010a7e51f829f8be20a7e20c829f8be628ca13cc5a904f328d413cc74f04f317c413cc4dd04f3225c13cca3f04f30f4c13cc279053f0a7c277ca2f09df014c277c06b09df0c3c277c9f909df1064277c4ef0bfb1f742fe44ef853e13be51784ef8a7213be51684ef8b0a28e2187ca2f061f014c187ca3f061f0f4c187c539061f1374187ca43061f12bc187c297061f1024187c2ff061f0c3c277ca2d09df1f74277c2bd09df0804277c21109df05541fac3f509df0d2c0be430f945e0c3e029830f947e0c3e1e9830f816e0c3e08c830f8a7a0c3e29d830f85220c3e18f830f849a0c3e049830f861e03aa14fc5f1053f0af414fc5f3146509e629c8279912a09e644b82798e9e09e62f88279948209e613c829f8c060a7e517829f94720a7e2c2829f857a0a7e516829f89de0a7a301ca3f0c072254301c74f0c07106424542798d3609e2292c74f0a49141e521850782c2141a300c9d90c03271c300c4190c032424300c9070bff13bc1dd45fd877617f617685fd8c22087a293c7430a4d17ee0c285668bf311a41e242078b9e042a025c0eb0097081c025c04b05fd16a651f853e8acb06142b244598e7e116210bc2170b5117d60cd85f48bef28bc2fbc0530bef096c2fb45179d1e0a6a250c5171cfd01be16d806f869e1702035c06b00df01bc17f41579486055e0ab84a188e212822fbca2f0bef0f842d245f5832a038a2f9c7430be71f5411245f18bd628fa2f7c9cb0bdf2c944e342258776089657b836e8403089410045ed91fe0d722f5c54714890f3e51783cf84ae0322148c3b705230f3c2bc417582ea29120e4ca2d03932fa40e441ed8afe07b619f8a32823b365408ec11d03db36a40f6c41503db0a440f6c1ed0b25156e0da855b89f2156a15ec545147d000615e800081a7225c069c4e701a7104406945e98782111a2e3ca3b0b8f36842e3c3410b8d179e1eb84128bc31d3c4e445df8646177e1de85dd87ae177605b8578828713bc2b641418282050a066c0cd14650b8626082e086c31fec1b0c6cb06c311741b0c54b06c10b8601e82e0819b1754066c7d70199051e3fb81478d9a051e2cc8146890b117424245db88ba176e07485db8b3a176e3fb81468bb3018c07541b7947206de15a81b68afb13e41b54005800a15f2104c2090379153e60a854f8a9e) (q (ReplayFast.packedGroup 6 0x21c14ec9f70539004600883eb801a0192009c0170027004c03243dd946e0f763a183dd8fae0892147ca43051f14a414743db945e0f6e04e83a6874712dc1f942fb8b420bea1cdca3707371d0c0a143299d060ca675c8328872f290c1cbc3a3072f2a4c1cd432d85820cb2127c39709c104be520812f9cb604ba123c24f048f0554123c25b048f091c51743c5947e14f2097ce61025d0bae51782eb8b320bae30b82ea877728fc2a243b78e860ede4ed89cc82670b44090412f948604be736812f859214da096c12f025b04cc096c12d05a10d4651e8351877a0d46040835084d309d413441e38982140a0e0c1e303832c340e0437f8a120f12196c3bd0ae90cae292832b9646138a192c9f90bc10c3e04284f486172c44185c77906050c26700830988660c261868309887a0c2621d830982820c26207830985360c2674383099cee0c26288830983fe0c261388e1280df01bc51942b792fe0ada182c309060b222c51d425782aa095e12b830584b60c1651b830589be0842180ca370603182c2b6418b83160c063678a3685f7321417dca3105f731c417dc34f0b750b2e26582cb89a2114a14fc53f147d086e3aa821a852b28dc14ac743081506a60d481bc84f302141b542779c2209b2132c03f01f900ee51c803b898200ee006803b801e00ea014c02901e9093626e8564840f1d0c103c0e9040f1044103c683090907f651b81fd8f9e07f63f783be83ef28dc0fbc74303ef0d7c0fbc4fd03ef08fc03141f189aa13220ecca3303b327940ecc55d082100a601a802980520dda015c043005700ac1bb4181998e06062c3818199c6120a02ac0550303167c0c041b58a520df20d8ca31036328b40d8ca39036300f40d8c02f08c500265228009801206c651f81b18bd606c615e81b18e9e06c644b81b1912a06c60cd8a2c835305140d4c177035332340d4c5c1035333240d4c1f103530c145194009912a002644b800988ba0022069c40701a7101423440b3816628c203cca4300f30a5403cc40507d1002652280098352002651f8009801201e62f580798e9e01e65228079948201e644a8079857a01e6245807980f2034e0698a32835328bc0d4c0ad147100265228009801206a652181a989aa06a615e81a9947e06a655f81a98bd606a644a81a9912e06a62fd81a9946206a61e681a9835206c62f98a32835329140d4ca2f035302b451c4009947e00262f58009948a002629f80098bda00265208009912e00261ae8009843e002615e8009912a00263a78009801206a60ca81a9947206a60d481b1815a06c651781b18c2e06c615181b189ae16320d4c19b145900265198009947e00262f58009948a002629f8009912e002615e80098a72002644a80098e9e002600481a986ba06a648781a9912a06a63a78142801328b4004c00903530f340d4c5f303531f540d4c201035328bc0d4c01f03530f0451c419b88ba1722056ca3f015b14e4056c0b7015b0f0400f40679d0e019e14d8066801328fc004c5eb00132914004c2bd0013225c004c53f00130d74004c21f001317b4004ca410013243c004c3e5001327e4004cabf001314e4004c89500132c74004c74f001328c4004c18500131594004c17500131374004c7f70013066c004ca2f0013122c004c617001302b4004c2a300131134004c7d9001328e4004c1ad001300f4004c3c1001306a4004c14f0013098c004c3a1001300240d8c48d03630bec1ee41a9947e06a601e81a9878206a62bc81a984ee11a20cdca3f033714e40cdc0b70337007c0cdc3c1147106462a381918a7e0bb20beca4502fb13540bec4030691059e66a826482af06c4518413f945e04fe5ff813f817e07ea033c13f0be101960ec8065869e28c2030c06700c301840fe405f93f2017e17b805f946a017e04e806c804706d4011c0630045014e02f805380ca07f2025ca310097088c025c44f0aed007e51f801f87ae15e2000c001003f0ab451c40018be200060cd800182fa000651980018002007e1f2801f8756007e51f801f840e055a000c17d000328cc000c5f10003007c000c093000328fc000c3d30003012c000c53900030004029c89700a72254029c3cd00a71d0c029c7d500a7066c029c2bd00a717cc029c36f00a728bc029c15500a7014c0b3c0c902cf17d40b3c4ed1471007e519801f8e86007e0cd801f8be2007e26e801f803e059e0c88167864a28e20abc89502af0af40abc897021f0f342f9401f9486007e519801f8e86007e3ea801f8336007e2f8801f8096007e26e801f8a12007e0ab801f945a007e305801f8baa007e517801f947e007e029801f87b6007e51c801f896e007e27f801f821e007e0d4801f803e059e015816785a2059e195812082af14240abca3302af066c0abc5f102af012c0abc4dd02af28e40abc4b702af13fc0abc16702af0c040abc15703ef13fc0fbc5f303ef151451f4157947e055e51781579486055e0be81579466055e3a181578faa055e0cd81578be2055e1ed815783ee055e08781578a4e055e08c81578a56055a0e6c9d90399081e1fc829e83ef22540fbc89703ef0f340fbca4303ef28bc0fbc3db03ef014c0fbc19b03ef17c40fbc4dd03ef09e40fbc53b03ef14f40fbc3b703ef0a5c0fbc30f03ef10240fbc2ff03ef0c2c12641cd8822271a0d4c47b040d05f651f853e821f) (ReplayFast.packedGroup 6 0x28fc2a2413182fe04c605c813182ee04c60848131828a04c65ff813197d204c6121813082ff002c0bfccbd02ff332c0bfc41702ff069c0bfccff02ff07945224161821205da098c4691489040e0b08102823b28d408eccd3023b0cfc23b410b8752042e008810b8ac604c2080c00b0203105c080ccbd1995014e44b8053912a014e51f80538a8a014e5168053963a014e0cd8053946a014e0298101870604062948101948604064878101828628ca029ca3f00a728bc029c88f00a728b4029c89500a71514029c89700a7066c029ca3500a70274029ca3700a71174029c21100a70554029ccd500a733fc029cbff00a72f9c029c14500a705dc029c0b900a7002c029c52500a73ae4029ce1d00a737cc029cb1d00a714e4029c37100a701b4029ca3300a732f4029c7d700a71754029c39b00a7332c029c20100a70f7c029c45300a70404029c36b00a7105c029cce100a70f6c029c10b00a70444029cc7300a7150c029ca4100a73974029c14f00a713ac029c57300a710dc029c02b00a7331c029c2bf00a71714029c0eb00a73374029c18300a7014c08ec061023b083408ec2a9023b33cc08ec17f023b39b408ec1bd023b071408ec535023b321408ec41f023b07a408ec1dd023b0c6c08ec57f023b3a3c08e431f87060c7e294831e8a4b291414f4237847e08de11b82248a2b1b2c113441d8d9606e2113c7fb044d059e12f816683db367c0f6cda903db28ec0f6c41d03db0d9c6c440b18a8a02c62f88210815f02bc058416783da059a286c5e9147d09f6092827d825609f613e832089eb26342ed44ef948a0a7a276c29f09db17c404944e9850606da1bdca3f06f70f4c20941739be605ca13dca3104f709ec1bdc4c10bb100fe01f837b807a0dea26cc4b909b306141a4426b946a09ae39b826b8ff209aa1b3c5c706cf0d9c2ca448d89aa12320d2c6cf0691016e02d81a4880328cc200c40105f501be26c806e86631654198c5930663162c1984159913a0caa08aca43022b056408ac4710229137e51784df87ae044226ec0a709d1135e1f284d787de0f2a268c88f0a4d077e0ef838e80cf1444033412f9cda04be21e812e89930934520447d947211f601e847d898211f61e0847d856a0ba2222cc85088b0d3c14340db83021712023ca2f008f11bc023c471008f0464023c3d7008f036c023c117008d0abe52082af87de0aba16bc2d7063505960b1816582ca1c3a210c4b71489107e20f8421884211162c58dac865b05140f442bb948a0aee2608398800b00140de4287991a1702128c2511481085e1968a3e806728e4019c2bb006503de14380f7833e03da03ac0f900eb0ba403a418f8bba28fa0c3c6bf030f1b3c0c3c5671461052e0c78566804703e4011c02f0045030e51d80c391e6030e10b80c3907e030607083c6817b28cc05ec0bd018302dc060ca2f0183030c060ca3701831424060c7fb01831d0c060c445018328c4060c14b018317c4060c35f0183061c51c40bd818202f605e847d948611f6071847d856228e2146ca37051b1fec146447799c233da16ec56305b90e0e17b83838a4227321b9ca3306e71d0c181425186e6094657e8382826b094451741318af604c613e851481eb04d407ac50d0585020e0988083810603d222cca3908b30f2422cc03d0891114e22c8a3280df28cc037c7d500dd039e073845388ee114e23e8452840b3264102cc97040b33a4102cceb040b0ea4102c79f040910663458418873f05641cf44c5800615fa259cda9083b165420ec41d1b6d000e1d48002821f043c51b448d87de0d22033ce7700cf10fc033422d896e08b2097ce77025d0a861f282a191fe0a82235ca4308d7132c235c46b072d098e1318578879b053c1e6c67f03590af652282bd947e0af644a82bd912e0af62a382bd857a0f3651b83cd8e860f363ea83cd879a1236112848d945e123624684b3945a12ce0568a38891b28dc246c743091b1f54246c68b091b276c246c5d50ecd0d2e47f858e80070cfc001c515000728d4001c003069715ec07542dd89520b762a9806480eb00bc03ac34b05b901ce03a8072891728fc245c3d709e10f7e51983df93ba0f7e2ea83de890b10442c74327864e271a241c895039911ee44781cc874f28bc1d3c099074d11d6208847593b60b0a234c545147d08ce521823387de08ca07bc27301ef071c07bc08501ed10ce0098248884f27dc213c52f084f2c3c4e2441d8b2a10762af841d910236d220cca3108330f341bd44038a5215ba113c59f044f263411342918c160a461488a2c87eb14241fac60b07eb160c2bc43f18c160fc62c1837e829b28c40a6c14d07e3073c0ab42fb89ce0eaa0afca4302bf0a5c0af42d7828a0bea062c427018b0314518421d8766087614182d6814728f4051c08b0147028c10ec21d07e3223c13941e7814a079e05181e7817e079e2a78a2e82d305a40f3cc9703cf02e40f3c15103cf31cc0f3cc7103cf2a7464c41a983ce06a20cdc19b146d0a9e1538a3e80d701ac51b436186c228ba0a1c143146d0c3e1f8830e80bf27dc02f41f183e22912126c24d1489007e29c801e87e717cc51b4291852228fa170c56114590b1615a82e085872734161cb1f138d07060e08a3684371b2c10d405185860142100c5f1040108961128a36805b0b1401643eb9122162214ec07b053b))))) (q (q (q (ReplayFast.packedGroup 6 0xdc62db829884db0e54032412f83fe04be136812f8a2204ba01ac2db0069063665e818d868a06321aec4e701250d5652283558a4607c2197c89701250ac652282b1896e0ac60b282b1856217d2183c21f06b90bfe65e85b4831b13640c6c10b0ad1035606a818c85df2914177c3f70499099e47f83b68407099c101ce8f040508861ec822186e60886042822085a313bc75c41e383c628e207fc90701ff243407fca4101ff291407fca4301ff108407fc0ff02c90ae618082b98ff60ae65f482b988160ae6639810885273214149c045052707ec264424385da149211ac333046b15ec11ac3a9019d08ce66e84d880cf37fc033c42b00cf384c033c30d00cf07fc03341f9866a07e66f98dfa83bf13bc2f741db9462076e25c814c836b290c0dac4d5046506ae64b81ab993206ae19781ab83be01920c9cd9304850636520818d92020f2a0c5c499145d052e517814b87ae1472091cd950571040e0bb81038b6a040e092841a81ff052407fc18b146103e651b80f989ea03e63a5819a81c712c4071ca3901c70d0451d40cf85de28e203eca3900fb0ad422c40559136138a027c109009f11146394049886e28fa022cc85082900d62de803586e200d62c58da8803b28bc00ec09d003900862a28a3e800f001c010ca43004300d451c401b8b8a15c2003ca43000f0a5c003c3ef000f0e5c003c00700370b4400dc4d30037008400dca370037290c00dc29700370fbc00dc4d30037102400dc46b003728fc00dc2c10037011400dc60b003728b400dc01b00930124027ca37009f290c027c4d3009f28fc027c2c1009f061c027c547009f0fcc5194049946201262b38049847601261a180498a7a01260f481f8804328bc010c3e100430124010c021009f0ab451c402185fe00861838a388037290c00dc29700370fbc00dc3970037001c00dc2d1003714a400dc103003712d400dc163003728dc00dc7fb003728fc00dc2c10037134c00dc18700370f4c00dc18d0037006c010c04f0043008402ac547019d013e51f804f87a6013e160804f946e013e022804f8c16013e516804f8a12013e11a804f9486013e14b804f89a6013e1f7804f872e013e003804f85a2013e00d804f830e013e216804f885e013e2f8804f8a7a013e29d804f825a013e07c804f81fe013e1ce804f810a013e0278055948601561f780558326015626980558692015651e8055858201560af8055829601561d8805588b60156149805581360156447805589460eca027c0cf14610116521804589a6011651f80458582011651b8045830e01162a380458a3e28ca010ca31004312e40d5401b8042006a003c007147d00d61f7803589a600d615683a2800f0254003ca43000f14a4003c4d3000f0a5c003c3ef000f1024003c15f000f11ac003c3d3000f013c003ca43000f0b04003c3ef000f134c003c15f000f1514003ca37000f061c003c547000f038c003c53b000f14f4003c547000f290c003c529000f0fbc003c4b5000f058c003c103000f0f4c003c2c1000f0154003c4d3000f00d4003c545000f28dc003c187000f133c003c095000f0a5c003c46b000f0cec003c1b5000f010c003c045000f0e3c003c0cf000f28c4003c1db000f048c003c33b000f02f4003c23b000f001c03e4123945a048e1ee8a3281c7038c091ca4302470ac451c40e381c6048e0a581239462048e1f98a32809f28bc027c53d009f0d54027ca2f009f0f4c027c389009f048c027c37d009f013c0c4435583f20d56048835586aa13761588a3883f3293c29d400783f2001a067c3f3146500d62a28035948600d62698035858200d61f7803582be00d604a803587a600d614b80358a5200d601a80cf86fa033e0c480cf8296033e51880cf946e033e0c380cf9466033e1f98546809f28bc027c0cf009d13262db84c989760512188c6cb062112fe1f284bf91fe13221e7ca450a8903261e780c98a9a0322084c109097f170425fc4bf09bb155419644d9997a136651984d98ad213660de84d9867e136666a85b4891b13dc2be44839462120e263855a88ef1cdc27d44698b8211a61d7805a88a708f4213443787a610de15584f0883f17e451f439794860e5e269839680d3016c034c06917fd107651b841d8d9a147a081c103148510663a18419853e10662f8847480b7016c20cc5c1083312fc20cc5550bad10560b08415991a105625f8415888a105663985d6854b0514152c5b7054b0d3c63940db854a036a098c00b026306fc098c4170263047409843df80160f7e0df83df882e0f7e2c381308083058402043719b8a14b2192cdc50b210c6e6e28414862b14d420f42db8a6a36ba148c533083d090e2998dae83c333d40f041bd99ea06f20b4c169199902e605c8cca837f02e4666400b8172002a062c0c5062905de062831a828b03146644109828a0b6a02ec14502ed016e08482da803306fc00cc01900b7017402dc05b00ad018651a806194860186030839e838b071451b4211883a28da106c4d9148905962468a4482bb05740b2414b8296291203fc07f090507a6284829083bb023c26e41019b1604020e2c61102d9060e51881838faa1062086c3d7021905fe273832481b7105c06d41798a721432098c5c502f1036e06d8178820304c4080cc7302030544080c0b9020304040bfc1a702ff33fc0bfca4502ff) (ReplayFast.packedGroup 6 0x2914054ca31015301f4054ca3d01530264054ca4301531d0c054c5f101530a7c054c4ed01530cbc054c8950191029e11f80a78fae029a025ca31009728f4025c28100970b14025c32300970f04025c18500971304025c03d009702cc025c53d009714ec025c04b0153136c054c353015312b4054c0850153143c054c483015306bc22a404b809602a618c80a8819714241bd40c988ba06e204cca430133000404cca45013328bc04cca3f013302dc04cc3d70133104c04cca3d013328e4033c0ad09d9014e2ef8a3e801328d4004c00900a717c423b4009947e00265228009946200260c280098002002651c80098982002601e80098166002667f800998e600260a880098be200263a180098192002615c8009837e002608e80098b8a00260988009946a002614f80099d72002604c80099cde002602980099be6002615a80098a7a002629d80098012019e51e80679bbe019e13880678646019e74780678032019e0f880679482019e72d806787ca019e1db80678196019e65e8067998e019e10480679c3a019a065c74301971284065c2f5019704f4065c1e901970a8c065c1fd01971f641204009947200265228009856a00262f88009946200260298009946a00263a1800983e20026004845681932914064ca310193014c064c001019328bc064ca3901930134064ca3f01930ad4064c38501930cec1aa4099946a026652280999462026602980998132032652080c9874628fa04cc5f101330a7c1ce4053946a014e2f8805388ee014e00080539472014e52180538be2014e5228053853e014e0298099947e02661e08099856a026670e80998202026651a809984b202665f4809980ba02663a180998ff202661f1809984d602661ce80999cba026652080999d7202667368099867e0266669809999fe02666f98099946202666398099857202660c28099837e026665e809983b6026608e8099998e02662d580998b8a02661048099862a026604c80c980a603263a180c98be2032652180c9946a032652280c9853e03260f78372813328f404ccddf0133033c04cc27101330c8c04cc26f01330ec404cc14b0133129c04cc429013337fc04ccbfd013311cc04cc30d0133384c04cc177013307fc04cc57f013307b42cd4053945e014e2f880539486014e0008053948a014e51c8053947e014e15a8053870a014e191833c803312dc0b24001945a000600080198c1600663a180198fae00661af85f0800317c4000ca450003000400cca41003328fc00cca2d0033014c00cca45003328fc00cca2d00330c8c00cc01901330fd404cc3b91471014e51e805380a6026630880998c1e026620880998a7e02662d382fa80a71d0c029ca2d00a71f5c1af40198e86006651680198fae0d7a000c5f100030f4c000c2cd0003014c000ca4500030fbc000ca3f000328bc000c3d700031354000c743000328b4000c19900031424000ca3900030ad4000c4b70003122c000c4ff000328f4000c2570003000400cc20d00330ac400cc16500330cec00cc0990033032400cc0cb00330e9c00cc379003300640dac04303690666522819980a6066651f81998e860666516819983320f660b283d9896e28e21e9c5f107a728b41e9c3d307b318441ecc60f07b3087c1ecc4ef07b314241ecc2cd07b329141ecca2f07b328fc1ecca3907b30ad41ecc48b07b3100451e43d380a60f4e3a183d3947e0f4e51683d3948a0f4e51c83d3896e0f4e2f883d383320592166c053059b28fc166c3a31461014e2f88053947e014e52280539472014e15a8053945a014e3a180538fae014e02982cd947a0b3619182cd87720b361f8835e80a728b4029c74300a70c04029ca4500a728fc029ca2f00a70f5c029ca4300a72774029c74300a7014c0ef41ed9b2a07b60f682cc871f0f4c1c7c0510add0e2660a83898cd6304a033c31500cf0ec4033c26f00cd0e161e0814a86cf30541b3cc1306cf04ac1b3c66b068d0cf61898a3c864f0254193c38506b10c4e19c8313867a024a0a5c497147d00ae517802b816e052a014c02b0051077629c8326835f0c4c27041a399ba068e0a281a3871216da0a6c5090899038e6ca80e39b520d9a067c2ab019f28f4067c323019f0f04067ca31019f131c067c4a7019f0534067c2810345029e51880a7835e029e0ea80a7945a029e05980a788c6029e0d880a7812a029e1c780a787420dda00bcceb002f07746744015802e005600a80ce8117022c053c08f01c5003e052800f814e038a006c00d001f003c06743b19b160df21d4c7430753056423a43a3948a0e8e26a83a387de08321cec9f904cd0e5624480e88107020c5164389802616aa16aca3905ab00f416ac3c905ab0a0416ac45905ab2ad416a4373865e0c1a086c10d145d0a6614c84d886630cc46f34233991a11a20f0c88f03c3024c2f8417399aa08ca097c5b703c100d66f98035948600d65208035859200d665e80359cb600d66ef803589b200d62da80359b2600d601a812f896604be6ff812f82e604be206812e864b165419243099b260dca17fc30905ff0dcc6f341e199aa078666e81e185fe0782085c5690217042c26c418d99aa06360c68a3486e7362c1b9437d9b2600d21b9c37306fb12cc1bec4a90b690dce6c5837394720dce6d4837389660dce2ca8373886616d2119c5b70465)) (q (ReplayFast.packedGroup 6 0x7c023c009008f00d4023c529008f2914023c4d5008f1d0c023c001008f28fc023c04b008f28ec023c04700e3167c038c07100f328f403cc32300f30ef403cca3900f3130403cc03d00f30ad403cc0a700f3089403cc56b00f31c1c03cc6cb00f3069403cc50900f3152c03cc45700f3098c03cc0d900f3037c1e340718e8601c60238071860201c60f78071947e01c65228071946201c60c28071806a01c626a8071800201c651c8071898201c61e08071856a01c629f8071869201c61f2807181a601c617d8071836201c63658236808f28fc023c04700e3276c038ca4500e328c4038c18500e3007c038c00900e300d4038c52900e31354038c74300e30004038ca2f00e30434038c25b00e30274038c1bb00e328e4038c47d00e31304038c03d00e314fc038c0ad00e300ac038c4f900e313dc038c9cb00e3115c038c30b00c1012e03c804b8a52012e14b804b86ae012e203838e808f2904023c035008f28c4023c3a3147d00ce517803384b6011a00fca45003f007c019c04b006700cc038ca3d00e30af427640338be200ce025803380e200ce51c8033803e00ce345803391fe00ce4ed8033948a00ce01a803389aa00ce000803387e600ce0a48033947e00ce00c8033853e00ce1a5803384ce00ce49c803381aa00ce1e58033870200ce0878033850600ce1a4803381e200ce019852280e3012c038c01f00e32914038c5f100e301c4043c001010f28e4043c3c9010f2914043ca2f010f007c043c8ff010f276c043c743010f07740c74071947a01c615e84ec809728fc025c5f100970004025c04b00e328f4038c3bd00e30c8c038ca4500e328c4038c18500e3007c038c9db00e300d4038c4d500e30024038c29f00e32afc038c26700e324e4038ca3900e306dc038c4c100e300f4038c2bb00e30a0c038c45100e3135c038c4f900e3073c038c44f00e31524289404b8be2012e518804b948a012e000804b803e012e274804b809601c60c2807191fe01c64ed8071801201c601a80718a5201c626a80718e8601c61218071862601c649c8071879601c61288071829e01c63418071898601c60ab807183a601c60e7807183aa01c60e88071869201c60be8071880e01c6202807188a201c617d807181de01c62918071880601c604d807187aa01c61ba8071836e01c629d8070809728c4025c3a30069007e2f8801f947e007e520801f948a007e51c801f896e007e00f804b947a012e02580878faa021e01a808787de021e26a80878e86021e0008087856a021e27f808787e6021e21c80878bce28ba00fc04b003f00d400fca45003f290400fc3ef003f135400fc001003f28e400fc4b7003f28fc00fc9dd003f1f5400fc743003f0f0400fc2b5003f13fc00fc3f3003f10e400fca2f003f007c0ef404b806a012e520804b947e012e1d18a30806b17c401ac03500970264025c6bf07e500d62f88035800200d651c8035810e00d651e8035879200d613880359bbe00d65218035809600d647f803593b600d6639803582a200d65188035807a00d65228035898200d60eb8035820200d604c8035801200d63a1803599fe00d66f98035857200d618f803583ba00d60df80359b1600d60548035947600d66cf8035816600d6305803589de00d61688035947e00d670e8035831e00d65f48035873a00d615a803580fa00d60db803597fa00d60538035997a00d666a80358b0e00d672d8035850600d61128035998e00d62e28035822600d666e8035852200d61378035885200d61868035806a031e0ce80c7982a031e60980c783ce031e4c680c78dfe031e32f8260816728fc059c087016728f4059c00101672914059ca31016728e4059c7430167012c059c9db0167290c059c8ff01670774059c3c901670ad4059c00901670c7c059c03d01671304059c0a70ad502a602580a993b602a63a180a9948602a647f80a9810e02a651e80a983ba02a600480a9863e02a600080a9947202a61e480a9946202a601e80a9948a02a626080a9830a02a606580a9864e02a60fb82ce810f17c4043c0870153290c054c04b015323fc054c9db015328e4054c001015328c4054c03d01532914054c4c101530264054c00901531d0c054c31f0153090c054c0a9016728ec059c0b3018f1424063c617018f13bc063c1df018f28fc063c35d018f14e4063c3c1018f0ad4063c4e9018f029c063c683018f098c063c2d9018f044c063c219018f031c064c3cb019303b4064c933019324d4064c305075902ce52280b3948602ce3a180b3813202ce14f80b389da02ce19780b3912a0322053ca45014f14ec053c53d014f28c4053c185014d02a602580a993b602a651c80a9948602a63a180a9800202a605480b38a1202ce0bc81de81532914054c04b01531d0c054c0990153290c054c29f01530cbc054c34b0153225406440878132021e04380a9948602a602580a989de02a630b80a98be202a6079835c810f28e4043c001010f2914043ca3f010f28c4043c185010f012c043c1b7010f10d4043c5f1010f06b4043c23f0ad5012e522804b9462012e0c2804b8002012e51c804b8132012e521804b8e86012e520804b8152012e30a804b8c2e012e277804b947e012e2f8804b8096021e1ae8087810e02ce3a180b3843602ce22e80b3846e0f32054ca3f01532904054c0010153) (q (ReplayFast.packedGroup 6 0x1f61a8807d87a201f612e807d84fe01f6212807d82ae01f6127844a80e328fc038c74300e3011c038c01900e30004038c3cf00e327dc038ca4500e317ac038c53f00e30a74038c07100fb22740874071948a01c64e2853e80a72914029ca3f00a7007c029ca4100a728f4029c05300e301f451840538002014e02380539476014e47980538032014e4228053947e014e00f80539482014e51e805393ee014e3a18053877a014e3ea8053810e014e4868053921e014e2a5805380e2014e11e805380a603a2043c001010f2914043c047010f0a7c043ca3f010f0eec043c08701672274059c89b0167043c2f54087947e021e00080878032021e21385ea80a71794029c32300a501c652280718d8e01c62f880718a8a0892029c8d300a70da4029c38704b9011e02380538032014e0438053947a014e522805380a628ba023ca3f02d500ae73080b2803328fc00cc01f0033290400cca43003300ac00cc5eb0033006451c402b948a00ae51f802b803e00ae520802b948600ae26a802b87de00ae015804680ab362c148402b895e00aa023c04700ab28f402aca4500ab28fc02ac00100ab28d402ac5eb00ab14fc0384047803e011e5208047948a011e0008047808e0156521805587de015651f805587d2015605e805586da104a00cc3a3003328c400cca450033006402ac54500ab05241f94047808e01565228055947e01565218055803e015652080558746015651880558002015651a805581b201562a28055853e01561f9805581be015602a80ed81fe28e206fc7d501bf0a8c06fc615021d036652280d980a628ba06ac0a901ab37ec06ac30d01ab029c067c43d019f07fc067c09b019f1604065c14101973a1c065c29b013103260f9843e818f07cc73c40c58a2210fa059c5111cf102ae7008e14815337fc21840a79bfe3852005c00b082d026e75c843a81333ae4207408783c2000203fc385147d006600c8a4480f70ae451b407988ee28da03bc04b0189013603d807e809704240a24047947e17aa015ca2f00570274015c28f0055007e00f8a44808301042e0403584de10aa00fca3f003f000400fc53f003f1d0c00fc547003f276c00fc2c3003f23fc00fc3e5003f012c00fc357003f28fc00fc001003f14fc00fc743003f151c00fc9db003f0b0c00fc8ff003f290c00fc907003f0f9400fc545003f2afc00fc035003f007c023c3eb008f043c023ca31008f07c451c401f8002007e51f801f8a7e007e3a1801f8a8e007e4ed801f8586007e1f2801f91fe007e025801f806a007e268801f85ee007e283801f9486007e29d801f8a7a007a01aca3f006b000401ac53f006b1d0c01ac547006b276c01ac2c3006b23fc01aca43006b241c01ac909006b0f9401acabf006b28e401ac1f1006b28c401ac035008f152c2214035800200d651f80358a7e00d63a180358a8e00d64ed8035858600d6517803580ee00d648c80359cb600d651f8035957e00d600080358a7e00d63a180358a8e00d64ed8035858600d647f8035948600d61f28035947200d60f88035946200d670e803598e200d60a8803597fe00d602d8035837e00d65178035809a00d60258035817e00d651e80358d1600d63ea8035820200d66c58035877a00d66ef803589aa00d67378035920e00d648480359d1e00d62a2803599fe00d675c8035898600d60238035922200d627f8035832a00d6740803586de00d60358035842600d65f48035839200d60a2803584aa00d62e28035852200d613780358faa00d651c8035947a00d63a18035844200d63bb803480ef012c03bca3f00ef02dc03bca3d00ef14fc03bcabf00ef000403bc74300ef151c03bc9db00ef0b0c03bc8ff00ef290c03bc3e500ef28e403bc1f100ef28c403bc30f00ef1a2c03bc7d500ef0ef403bc90700ef242403bc54500ef14ec03bc53d00ef01e403bc89d00ef272c03bc2f700ef141c03bc0e700ed01e651880798e8601e620c8079830601e6055816c80ef08e403bc14304c9012e51f804b8002012e51a804b809601de29f8077957e01de2a28077873a01de1d4807782b201de4fd8077948601de03d8077876e01de1f2807780ee01e651f80798a7e01e60258079800201e651a807980e201e651e8079877a01e619580798a72063a03bca2f00ef043c03bca3100ef07c451c407193f61342025ca3f0a8d011e15b8398806b335401acddf006b28f401acd9f006b28ec01acd8b006b32f401ac18d006b364c01ac37d05fd00ce2f88033853e099a000ca45000300040f2400993ba0332000ca3f00030004004c0090067011c019ca45006717c4019ca3d00670ef4019c3230067063c019ca2f00671afc1f9401f945e007e12d801f813a007e05b80708013011c004ca45001300d4004c7430013002400fc3ef003f290400fc2bd003f115c2f84009808e00260198009857a002600f80098012012e522804b806a012e294804b8a0e012e29e804b8faa012e3a1804b8002012e2f8804b853e012e29d804b87da012e2c7804b809601de03b80798d8e01e60878079848e01e61008079945e01e604e807187ae01c6073811080971a2c025c7d503b100ce0238033800200ce0048033806a00ce00f8033948a00ce29480338a0e00ce5208033817a00ce019804b8be2012e1f9804b8292012e00c8a38808f17c4023ca31008f) (ReplayFast.packedGroup 6 0x2e129800b8e86002e000800b9c3a002e180800b990a002e027800b97fe002e747800b8016014651a805199aa014605e805187be014600380518b8a01466cf805180aa0146137805181aa01460b680519bba01460bb805199fe01465f3805180ba014651b805182f601465198051800201460278051801601461ef80519482014651a8051800e01466428051817a01462e2805180aa014613780519b3e014651d805182f2014651680518192014652180518be201463a180518602014651f805187ae01462d880518a62014670e80519be6014614a805182aa014600e805182aa014651a8051813a0146294805199aa01467478051946601463a1805193ba014651680518baa0146520805187de014651c8051896e014612980519cba01466ee80518aa201460ad80518ae6014665e8051819a01460a98051998e0146154805199ba01466c580518b460146124805081ab28c406acc7301ab0cb406ac11301ab337406ac00501ab0ec406ac0d501af379c06bc0e301af32f4008400b945a002e064800b82ee002e0bd800b9466002e521800b9482002e1f7800b9d1e002e5f3800b80ba002e51b800b8002002e027800b837e002e00580d78be2035e3a180d78602035e5ff80d7947e035e29d80d78a7a035e2d880d78c22035e30780d7990a035e70e80d79472035e25b80d784a6035e72e80d799fe035e0b680d79bba035e6f980d79cde035e3fb80d78462035e08780d78336035e0a280d79462035e63980d78d96035e44a80d79b3e035e6c580d78aa2035e19680d785f6035e0d380d782b6035e08980d781ae05f612a817d83ea05f62e2817d8c3a05f602a817d8ae205f660a817d84de05f6076817d815205f6186817d887a05f604d817d828205f604c817d853605f6743817d8b0205f60ff817d88f205f6703817d835605f60d4817d997a037a0bdca3f02f703240bdc17702f728b40bdca3302f728dc0bdc74302f7169c09e41798be205e60bb8179946e05e65168179945e05e630581798b6228ca0bbca3f0a8905b651c816d945a05b60b681778a8a28fa0b6ca3702db17c40b6ca3f02db0ee40b6c32302db0ad40b6c3f102db16c451940c98be2032651980c9819205b651e816d947205b6516816d82ee05b60b68a4482ef28dc0bbc5b102ef14c40bbca3f02ef122c0bbc2b5148905b62a28a3e82cb148c15d40c98be2032651680c9945e03260b280c98c160326064816d8b6228ca064ca45019105ae009851882cb28dc0b2ca4502cb28fc2a24159948a1512063c57b0ad100465ff8011818e0046642801198e60046518801197ce00465168011802205661c48126828b17c40a2c2c1028b043c0a2c14502b30544520401198e600465ff801197ce00466428011818e0046008820e82af37cc0abc27108f103d651780f5850a03d604880f5849603d607a811082a31b2c0a8c14f02a30d74521414f89a6061a0a4c22b06b905163a781458be205162a28145809a066a09ec5f1027b1514098c04d0735036651f854480232ffc008ca2f0023004406c41098b7a04261be8109802a042600781098b2e05ca076c05d01db0424076c1bf01db012c076c25501db1714076c37d01db16f4076c0ed035104a60258cdc824f15fc093c205036501f614c807d869e01f6102807d98e601f2089cbe70227013c089ca2d02270a4c089c5b702273054089cc1302270494089c6650835032e0658e5a811707fc045cdfb011501462b4805187620142006cdfb001b00342d940f59cfe03d674080f585fa03d615f80f5890e03d609380f4821b0434522410f8e9e043e3fb80b0821b134c2b340519b26014623c80519b5201460ff80518b2a01462dc805081ff14e407fc88f08c903d60948a4e818f3214063cbe7018f28c4063cc73018f0cb40634051885601462798051861a0142032c4a500c903c600a85d0818f16d4063c4bb018d03b600a80ed801e165a00bcd9f002f28ec00bc5c5002f15c400bc3b1002f16f400bc569002f005c12440538be2014a040c0811bcd028617b80a18a420bb2045ce6d01173974045c5810117290c045ca4101170d1c045c0a1011713cc045ce8701173984045ce5d01172904045ca43011739b4045c0a101150146730805080cb0e3403240df97fe037e51780df97ce037e51680df88f2037e05380df9bf6037e6f380df81c6037e1b3816681b304ac0b340c797ce031e51680c7818e16d2064ca3f0a89031e24880c782ee031e08180c7814a0c82028c0c700a3032402840cf9b1605ea065c2530a35013e02e804e816727ec05940bd82d2161a045ce73011502ce44789ca811703141944087945e021e5ff8087817e01da040c0e3147101f603b8568808f011c08440719b160c22029c42b00a7119c029c1eb019d014604d80ca808f0ebc14340419bf6010604585b2803f016c00fc3af0081006600c801f8002007e522801f803e011e44784ec803f006400fca45003f28fc00fc01f008f2904023c001008f28f4023c3bd008f1d0c023c9f7008f014c023c2c1008f0144023c7d5008f28fc023c3cf008f1d0c023c04700e30064038c07100fb243403ec90f00fb152c14640519462014625f805185de01460c2805189720146028807d849a01f629d807d8a7a01f62f5807d87f601f61fc807d869a01f62ac807d81ea01f620f807d8102)))) (q (q (ReplayFast.packedGroup 6 0xd14015ca35005709c4015ca33005737cc015c10900570014015c157005712ac015c1ff00570314015c09b00570504015c0990057038c015c02b011713cc045cdfb002316cc008c31700230be4008c00f0023046c008406d8a12122a021c0e30131004604080118b660046078857e801300242f8400b8132002e071800b8226002e065849a801328cc004c00900170004005ca370017054451f4009828a00265198009825200264ee8009945a00262ea8009948a002651c8009898200265f3800980ba002665e8009817200266f98009800e00260278009931a00260c080098012002e0a88a3e801328dc004ccff0013031c004c009001728fc005c09300171f5c005c74300170c4c005c09f0017036c005c5c500173874005cbff00170ad4005c3d70017225c005c895001715ac005c37f001703e4005c45d0017050c005c5090017067c005c3b9001728d4005ccd50017048c005c0b1001708ac005c90f001703cc005c69d00173774005c38300170c54005c15500170044005ce5d0017002c021c3770087155c021c06d00870f6c021c1110087062c021c0df00870b1c021c3930087010c045c2f3011702d4045c3b101170bc4045c0eb01170204045c30d011711e4045c28301170abc045406583fe0196032809882a329142a24145948a05165198145945e051651f8145945a05162a280c7946e031e3a18300800732f4001c003146501962c080e2802f0ec400bc0c7002d000e279800380ca000a094ca450395032e0658e5c808f011c0b44121824205a2057c37109b1002e057800b80161c52091cbe70247013c091ccd5024728d4091ca2d02470d14091c569024706f4091c57b024709f416b40b59b3e02d605a81239b1612aa028cc8500a32f9c028c32d00a3013c028c17300a31244028cc8500a32f9c028c32d00a3013c028ccd500a328b4028c00500a305cc028c0510251033e05d80cf81a2033e1be80cf9c0e033e70480cf894a033e13681728153048c1984091812202a624a80a8800737cc001c4f3000709dc001ce0700073824001c38d00070f9c001c8e50007000c06740819b3e020206bc0d7028b05ac1994007800e0516522829e827b005409ec00f098904ae1388090801328cc004c7430011011e02e8047808e013a090c0450243058411941139d12145a071ce870a2d037e6ca82da81373a3c04d40c99d1e05c2054c31b015102ee13780a8816b0c6c2144091863610aa025c04b04a901f62db825480e7037c51c40718d9a054200fc07d003f007c15240558b8a015606d805480a7116c15d4051802609f2005c0b50175001e5198007947e001e5228007945a001e005800780a2001e0a28007947a001e44780078be2001e268800793ba001e00380538506014e46281c6800f0514003c545000f002c003c5f1000f28f4003c0d5000f001c029c05100a728c4029c29500a70554029c88f00a70eac029ca2d00a716c4029c53100a71d0c029c30100a728bc029ca3900a70ad4029c53b00a714f4029c13d00a72904029c4b700a7290c029c3e500a728d4029c4d100a72774029c5d500a71f5c029c12100a711c4029c46d00a711bc029c3d700a70274029c8c500a7137c029c3db00a70ecc029c0eb00a70b7c029c09100e5001e0058007828a001e51e80078be2001e0288007945a001e2a280079d1e001e3a180078602001e5ff800799fe001e51c8007827a001e52080079c3a001e521800784a6001e72e800781aa001e66a8007946a001e19a80079bba001e737800797ce001e02e80078746001e6428007809e001e05e800787be001e2e28007800e014e6cf805380aa014e13780539b16014e2b8805381c6014e0058053828a014e2f8805380a2014e51e805389a2014e4478053945a014e4ee805380a601c61418071918a071a029c5f100a71514029ccff00a72f9c029ca4300a7002c029c14500a728f4029c88f00a70144029c3ab00a728b4029c13d00a72904029c3a300a7013c029c0d500a73214029c0bd00a71714029c00700a7367c029cd8b00a715c4029cddd00a70174029c3df00a70154029c26f00a728ec029ce8f00a716c4029c74300a70c04029cbff00a728bc029ca3900a70ad4029c4b700a73874029c25300a73974029c3e500a73354029c5d500a70cd4029c7d700a739bc029c12b00a70abc029c1fb00a70324029c10900a7014c038cde700e332f403840e398e6038e19680e38226038e08480e399ba038e02980e3800a038e6f380e381c6056665e8010800f002c003c145000f28f4003c5f1000f0144003ca2d000f04f4003ca41000f0354003c007146904f651e813d911e04f62f8813d875604f63a1813d921204f6522813d827a28fa0a2ca3f028b29140a2c5f1028b28b40a2c051028b1d0c0a2ca39028b15140a2c2b5028b0c040a2c5b1028b28bc0a2c531091504ae520812b982a04ae092812b8256051630d813281af367c06bc1b301af08d406740d593ba035639d80b2819b087413940c9948203265f380c9945a03263f280c9869e032609080c982e6032623780c880a3014451f40c9899a07ea028ca3702b1002e0058a44803f007c027400b9be6002e737800b9486002e51c800b97ce002e02e800b945a002e0b6800b9bba002e0bb800b946e002e67f800b8be2002e0bd800b9482002e72e800b9466) (ReplayFast.packedGroup 6 0xae518802b98e600ae2e2802b865a00ae148802b819e00ae186802b8a7600ae29e802a804f17c4013ca3f004f28f4013c0270107020c5224095947202561e48095811e025622c809582960256518809587e628ba041ca3901070a04041c3c90107023c041ca3701070ad4041c1b7010728c4041c6bf01070fcc041c14b145d009e51e802784e2009e72d80279482009e0478027946e009e3a180279cde009e52180279476009e51c80278792009e52280278566009e15a80278a7e009e29d80278a7a009e70e8027831e009e5178027818e009e2cf80278ff6009e14a80279462009e01e8027836e009e23e80278982009e2818027806e009e3678027812e009e28480278742009e1df8027889a009e27b802780c6009e013808381d6020e1118083812a020e04180a5826a0de204bcd9f012f362c04bc08f012f33fc04bca37012f006404bcc85012f2ff404bc121012f011404bca2f012f031c04bcbe9012f1fec04bc295012f31cc04bc32d012f004c04bc5c5012f15c404bca39012f040404bc291012f28c404bca3b012f167c04bca45012f276c04bc743012f28f404bc3c9012f377c04bc263012f32f404bc0b1012f37cc04bc0d1012f0c3404bc0b5012f025c052c0a5014f003c053c11f014f022c053c02b014f12ac053c33f014f029c05cc125003d02d604780b599fe02d651b80b5803202d664280b5824202d602280b5865a02d600980b58b8a02d62b880b59bbe02d651e80b5827602d62cb80b581da02d600f80b584be02d60ab80b5895602d603680b583fe02d6038800a81630b0c058c90706c100de5188037807a00de0478037946e00de3fd8037879200de1128037872200de11b8037841600de0178037806e02c622d827a815f14e422340ab8552054a051ca39014706dc051c03d04f500e6447803993ba00e62e98039814600e60668039850600e601c80ab948202ae09c80ab8ba604ca054ca43015311c41cf408f947e023e5228544808300bc289403f8faa00fe345803f8b1e00fe48c803e801b0104006c08f001900260048a44810323146f9405d921208a2001ccbd000737cc001cddd000728f4001c16700070204001cdfb000702ac001c00300b901be03780e8814f029c2b4405f99aa017e51a805f990a017e518805f98e2017e02f80a98bae042a053c0af014f02a403b400d9be600366ee800d947a003623c800d814e0036006834680833774020c37d008312ac020cddd008328f4020c4790083029c020c041058d028664280a18142049a009c07d0027012c009c013016312442d540a983ce106a050cc850143175c050c2d70143079c08140218042028624885ac80e7290c039c4d302dd01c66f9807184e216ba036c5b300db04f4054405f808a017e642805f9462017e638805f869e017e2eb85ac80bb07fc005405b88ce016e0fc80aa80a308b4522402197fa008602d8021834628ba00aca45002b151451f4011884600461488011802a0046007801185ba04ba000c00100230044010c06d1465004652280d880130ab4004c4d302c90006004800180ba00060008a32801328f4004c01100130084004c051001304a4004ca3900132914004c00900bf28ec02fc2ad00bf28b402fca3f00bf17c402fc10f00bf01c45194051946e014652280518a8a28fa010c051004328f4010ca450043008402fc05f00e728cc039c89500e728b4039c00700e708ac039c39b0be1017e519805f948a017e02e805f947a017e00384ec80bb28fc02eca4500bb28dc2a240519466014600480519b42014651c8051947601461a0805197ce0146027805180ba0146062805199fe01461ef8051884601466428051808e01462c380518b8a014651b805198e6014651880518172014651a8051813a01465228051802201466ee8051947a01461f08051825201466f98051800e0146516805193ba01463a18051947e014670e80518be2014605880518bde01461898051818e014605a80518ada014672e805181fe01465ff8051921e0146284805187ea014673680518a76014629e805183220146028805f8142017e1da805f80be01ce1d8807386b201ce07a8073835601ce05d8073861a01ce21e8073813601ce0a08073813201ce07180738b0201ce0ff8073997a01ca062c0211489004600880c59482031651e80c58252031651980c5816217c2045c271011737cc045c3250117055c045c1ff0117070c045c5b3011502e62f880b9945a02e651780b9947e02e651980b9948a02e60638544816b277405aca37016b1d0c05ac007016b28b405ac5ef016b22540a1406b809a01aa058ca370163001c058ca2d016303cc04fca37013f1d0c0984011948a004651f8544801328cc004c011001301b4004c009013f004404fca31013f28cc04fca37013f28b404fc129013f001c04fc743013f28f404f406d8be201b204fc5f1013f07140a4408b9bf6022e279808b8be2002a008ca45002328fc2a24005997a001666a8005868a00166cf8005946a00165198005800a00462558010801716fc005c4410017026c005c00b02810026522800994660026004808b947a022e2f8808b80da022e2a28a3e80db2914036ca3900db28b4036ca3700db031c036c7d700db28fc036ca2f00db15ac036c2b500d9005e2e280168057367c015c571005732f4015ccd50057)) (q (ReplayFast.packedGroup 6 0xce1be8033947a00ce06a8033813600ce006803380ca007a015c07f1471009e51c802780fe28ba012ca45004b28e4012c027004b0094015c02b0067023c019ca37006700cc021c74300870104021ca2f008717c4021c41d008708441ae4041811e010651b8066806728fc29f402b947e00ae1e0802b811e00ae51b802b803200ae284802b8be200ae29f802b812600ae056802b912e00ae44a802b815e00ae517802b8a9600ae22e802b844e28ea014c063008100965218025947e009651c8025856a00961e08025804e00960478025946e00960158025804a00a62c28029945e00a63fd8029810600a65188029807a00a6260802985b200a60148033947e00ce1e08033856a00ce0478033946e00ce2c28033945e00ce3fd8033810600ce5188033948600ce2698033878a00ce3a180338a1200ce30580338c2a00ce30b80338af200ce05780338be200ce29d803385ca00ce22b8033890a00ce1cb803385ce00ce5208033825a172a014c0490be100960478025946e00963a180259486009651f8025947200961e08025806600960c780258a52009651780258ff6009604180258052009651f80259472009615a8025878200960158025811e009651b8025831e009651780258ff600960418025946200962608025878600961418025807a009616c802588fa009651d80258b3e009652180258a5200963a18025804e0096284802587ea009630a80258c2e009613180258be20096012804387de010e021804b846e012e365804b85ce012e22e804b85f6012e0ba804b81ba0302012c5f1004b023c012ca37004b185c012c615004b1424012ca31004b1304012c03d004b1fec012c9dd004b1d0c012ca41004b0134012c411004b152c012c45d004b081c012c683004b172c012c237004b058c012c3cb004b0094025c02f00971204025c0eb0097018c025c49f0a1500a62f88029947200a65188029898200a601e8029856a00a61e08029811e00a651b80298ada00a61af802988be00a6226802989ee00a603180298a2600a60208029874200a2024ca3700931fec024c7430093147c024c21100931074024c45f0093053c024c2fb00930a8452040439486010e1f780439472010e51880438982010e03a80438046010e24e80a8806717c4019c033008700ac021c0270087223c021ca3b00872774021c08f008728dc021c7430087290c021ca3f008728e4021c2b5008715b4021c35f0087272c021c0b300870b0c021c457008713f4021c2f7008728c4021c47d0087010c024ca3100931304024c03d009308fc024ca3f00930f04024c08f009328dc024c0b70093123c024c57900930b8c024c49d0093041c024c1050093018408c4043945e010e28f80438422010e2cf8043883a010e173804382ea030a019ca39006728fc019c3c100670ad4019ca3b00670b4c019c02b0067009c019c88f00672774019c08f006728dc019c743006739bc019ca4300673874019c509006715e4019c5f10067272c019c45700670bdc019c18f00670fd4019c36d00672344019ca2f00672ff4019cbe900670ffc019c2eb00671fec019c47b0067102c019ca4100673974019ca31006731cc019c4590067094c019c115006711f4019c137006500ee21e803b83fe00ee04d803b8b0200ee021801e806732f400b40059b1600160478005946e0016080800599fe001600c8005990a00165ff8005808a001605e80058b8a0016148800588b200166ee800581a200166cf80058ae2001673780059c3a00165f48005827e0016084800588f200160ff800583860016005800589e600160028dfa805728fc29f401f8be2050200bc08f002f28dc00bc019002f013c00bcc85002f011c00bc04b002f33fc00bc055002f367c00bcd8b002f171400bc571002f377400bca39002f01dc00bc017003f0cb400fc01f005712ac015c09100570c34015c43d0057026c015c14100570264015c0e300571604015c1ff00570034015c335005702cc015ccd500550036255800d9be60032015c08f005733fc015ca3700570064015cc850057011c015c04f00570604015c5c500570ec4015cd8b0057367c015c4ab005728ec015ca3900570b5c015c0a1005701b4015c467005707fc015c5810057038c015c0c900570504015c20300573a0c015c49b005713cc015c0d707f9009e5228027811e009e51b8027804e00ae51e802b842e00ae517802b8ff600ae51f802b805600ce51c8033855a00ce1e480338e8600ce0418033946200ce16a8033807a00ce01d80338a0200ce520803383c600ce13a803381e600ce47f80338be200ce14f803380660126063804983de012601b804988a6012617b80498d9e01261938049809202560a680a28107023c041c2950be100ae013802b947a00ae51c802b948600ae134802b89a600ae51f802b809200ae153802b81a6057a013c5f1004f2914013c08f004f28dc013ca39004f28f4013ca3f004f0ad4013c02700571164015ca3100571afc04a4027947a009e25e80279472009e51f80279c3a009e0478027946e009e3a18027804e00ae1e4802b9bbe00ae080802b9b1600ae00c802b990a00ae67f802b948200ae72d802b859200ae47f802b93b600ae1ce802b858600ae6f9802b831e00ae517802b97fa00ae063802b8ff600ae022802b97d200ae14a802b817a) (q (ReplayFast.packedGroup 6 0x7e0aa801f946a007e077801f8b4a007e1ed8056803b31cc00ec087003b03b400ec035003b0c3400ec01d003f39fc00fce81003f039c00fc915003f09e407e401d802e003a008c2e1002300bc044400f887a003e51a800f867e003e2b48032801b00ac006c00b001b006c006c539001b023c006ca37001b1d0c006ca45001b28e4006c101001b362c006c019001b3214006ccff001b28c4006cc71001b0d3c006c6bf001b1f54006c069001b05a4006ca3f001b3874006c2b5001b2b1c006c323001b3774006c011001b28bc006cbff001b02dc006c5d7001b17c4006c4ed001b14f4006c53b001b01f4006c527001b0eac006c295001b01e4006ca43001b39bc006c5c5001b0f94006c155001b28d4006c05f001b0a44006c117001b0074006c09d001b064c006c37d001b1394006c0e7001b0bdc006ce7f001b01cc006ca3b001b367c006c00f001b12ac006c4b7001b0084006c091001b003400fca39003f291400fc02b003f006c00fc00b003f14e400fc08f003f28dc00fca31003f1afc00fc7d5003f004400fca2f003f13b400fce6f003f17c400fc3ab003f0f9400fc527003f0bdc00fca43003f28fc00fc53d003f14ec00fc295003f055400fcac7003f01e400fca35003f027400fc4e5003f039c00fc073003f367c00fc00f003f12dc00fc4fd003f0ad400fc3c1003f277400fc743003f1a2c00fc05d003f0fb400fc03f003f246400fc2e9003f08e400fc119003f00c4055400d9cba0036186800d887a003604d800d803e003604c800d81c600362c0800d83fe003623c800d80b600360068025810200962d98025807211fa008c08f002328dc008c743002308942f8400f9cb6003e520800f8016003e51f800f8646003e6ee800f958e003e70e800f811e003e51b800f8032003e642800f8036003e518800f869e003e638800f80d2003e0b4800f8d7e003e015800f8a72003e080800f9b16003e67f800f945e003e5ff800f817e003e05b800f8bae003e2f8800f80fa003e14a800f80f2003e012800f8b8a003e0aa800f946a003e66a800f80be003e008800f97d2003e2b8800f822e003e00e800f8956003e1be800f8366003e2e1800f8662003e048800f80b6003a015c00b005728f4015c323147d009e30f8196804b28dc012c743004b0174035401b8016006e19c8a3e802731cc009c08f002728dc009c01900273214009c32d0027011c009c04f002728c4009ccff0027004c00dc01b01d9008670380218b4600861ad8114801728e4005ca3f00170f04005c00b00430aac010c575004328bc010c08f004328dc010c025004328d4010c73700432914010c02700430084015ca3900572914015c00b0057023c015ca3700570094015ca3500571fdc015c0270057020c015ca31005700ac01bca45006f002c01bc4d3006f28e401bca3f006f0f0401bc2ab006f023c01bca37006f009401bca35006f1fdc01bc083006f28c401bc03d006f130401bc2d9006f06dc01bc575006f28bc01bc737006f09a401bc5f1006f0c0401bc0370077111c01dc0d3034900ae51e802b898200ae51f802b878200ae155802b8aea00ae517802b811e00ae51b802b888e00ae2f8802b8a120122010ca4300430914010c5f100430084015c1ef00570c1c0154027948a009e51f853e8017023c005ca3700170064005ca3b0017002c013c98d004f0094013ca35004f28e4013ca45004f009c01dc02b007700ec020c9dd00830104021c22f008728bc021c5e300871454021c1470087087c0bf403b948a00ee51f853e805728e4015ca3f00570ad4015ca410057023c015ca3700570094015ca3500571fdc015ca3d00571164015c0831461009e5228027811e009e51b80278016009e0128027946a009e51f80218be2008629f839c8017002c010ca3900432914010c2b5147d003e186803a801739bc005ca430017367c005c027001700ac005c0430017367c005c027001717c4005cd8b0017023c005ccff00170094005ca3700170064005cc8500172914005c02b00172ff4005c12100170474005c5c5001715c4005c045001728fc005ce1d001728d4005c7f700171cdc005c33f0017334c005c301001701e4005c1ef00172fa4005cc7300170cb4005c021001715a4005c4ab0017002c007c00f00972914025c73700971b2c025c53f00970134025c4e70729003e0e0800f8c2a003e29f800f809a003e18880e8801728e4005ca350017023c005ca3700170064005c079001728c4005c03d00170f04005ca45001711f4005cc7300171cdc005c30100172fa4005c1ef0017362c005c101001733fc005cc8500170484005c11d00171714005c291001739bc005ccd3001728f4005cddf00171124005c37d0017396c005c12b00170c34005c53f00170ea4005c08b0017055c005c00f001707fc005c13b0017165c005c00b00970c74025c06d00e1010e52080439cba010e12980438be2010e6c58043811e010e67f8043804a010e51b80438032010e642804397fa010e0908043823a010e2e280438ae2010e08080438522010e02280439c3a010e51f8043948a010e51a80438e6e010e19f804399a6010e180804380f2010e5f480439462010e6398043865a010e010804388b2010e2b48043947a010e6ee80438956010e1be80438122010e1868043887a010e29f80339bba) (ReplayFast.packedGroup 6 0xa330003000c000c005000328f4000ca3f00030004003ca45000f001c004c5f100131514004c53f001328dc004c9f709a100165168005800a002651c80098012002e522800b947e002e15a800b8a62122a004ca2d00130014004ca45001328fc004ca2f0013182c004ca370a8900160028009802a28da002ca2d000b1f5c002ca3f000b2914002c5f1000b15142b540038016000e51c8003811e000e51b8003948a000e29c80038056000e0068003947e000e15a80038686000e0018005800a0026086800989da290a002ca39000b002c002c539000b00ac002c00d000b28fc002c33b000b2914002c343000b000c002c00500132914004c08f001328dc004c02d001313b4004c0091485001651780059482001600785f08007002c001ca3f00070c8c001cddd00072914001ca3900070ad4001c00d000700f4001c4c100070f04001c2d900070d0c001c47d00073874001c01b000700ac001c9dd000714e4001c08f000728dc001c7430007362c001c01900073214001ccff000728ec001cd9f00070014001c7fb0007167c001c011000717c4001c4ed000714f4001c53b00070e94001c3ab000707bc001c0c700070a54001c00f0007290c001ce6f0007008c001cbe9000731cc001c07b00073974001c25300070144001c23b000708dc001c44d0007011c001ccbd000705d4001c4cb00070e2c001c6cb00070604001c0550007030c001c54b000737cc001c0dd00070384001c0d100070854001c46100070c34001c881000718ec001c597000704ec001cbfd000706a4001c0130007005c0014011800a00465208011801e17c2001ccd30005003e047800f946e003e3fd800f948a003e005800f801a003e51f800f8686003e51c800f856a003e1e0800f8982003e01e800f8036003e015800f93ba003e29c800f8e86003e0f7800f818e003e14a800f80ba003e1f6800f839a003e2a5800f874a003e2e6800f889a003e014848c800b2914002c00b000b0034002ca3f000b0d0c002c47d000b28e4002c3c1000b1304002c03d000b00ac002c08f000b28dc002ca2f000b02dc002c011000b003c002c01d000b006c002c02b000b023c002ca37000b002c002c539000b28e4002ca45000b28bc002c5f1000b149c002ca3f000b02dc002c9dd000b0034002c1b7000b0a0c002c03d000b0c8c002c00f000b03dc002c081000b0044002c3ab000b0f94002c2f7000b14ec002c53d000b13b4002c2b5000b0a54002c4fd000b01e4002c155000b009c002ca35000b001400fc3db00410076011801d8aa21412007ca45001f00ac007c01b001f002c007c539001f023c007ca37001f28e4007ca2f001f13b4007ca43001f0044007c253001f28fc007c337001f0ad4007c00d001f0cec007c5f1001f0eac007c3e5001f014c007c4cb001f39bc007c53b001f14f4007c019001f3214007cbff001f0484007c045001f02fc007cd9f001f28ec007c323001f3774007c1b7001f3874007c9dd001f1d0c007cd8b001f33fc007c23f001f08ec007c56b001f32f4007c38b001f009c007c181001f0154007cbe9001f1714007c571001f003c00ec00b003b006c00ec539003b28fc00ec323003b00ac00ec9dd003b291400ec00d003b06dc00eca39003b28bc00ec5f1003b023c00eca37003b08fc00ec56b003b009c00ec53d003b14ec00ec4ed003b290c00ec337003b0ad400ec33b003b0eac00ec3e5003b014c00ec4cb003b08ec00ec38b003b004400ec527003b0bdc00ec0b7003b2b1c00ec47d003b0a5400ec079003b055400eca35003b001400ec117003b0f6c00ecdf3003b03ac00ec3650229003e639800f810e003e076800f806a003e007801d8016007600d801d8a72007651f801d86460076015801d93ba0076522801d801a00760db801d947200762f8801d811e007651b801d847e00762b5801d804e007619b801d856a007619d801d875600761f2801d80a600760ba801d8a4e007617b801d89da0076521801d8a76007605b801d87820076260801d8e86007648d801d83b20076181801d86d60076077801d8d9a00762ce801d810a00760c4801d86de007607d801d82ba00760aa801d8fee0076072801d85960076249801d86c60aa2007ce5d001f005c007c30d001d004600d80118056004604780118016004629c8011947200465228011945e00462f88011947e004605b8011801a00460db8011867600461918011866e004623e80118782004601e8011948200460d0801180ba00461458011813e004604680118022007600d801d94720076522801d945e00762f8801d94820076047801d946e007600c801d80560076005801d8a72007602e801d813e00765f4801d801a007651f801d836e007623e801d8646007619b801d83420076144801d80b200763a1801d87da007672d801d89da0076521801d856a007619d801d875600761f2801d80a60076265801d9cde007629d801d8a7a0076642801d97fe0076090801d808a007605b801d817e00766cf801d9bba0076563801d8782007670e801d807a00764ee801d9b16007667f801d847e007611d801d997a00761c5801d8302007602a801d8b8a00762b8801d803a007e517801f816e007e047801f946e007e00c801f852a007e03c801f80de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040004001000000080000000000008000000008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040004001000000080000000000008000000008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040004001000000080000000000008000000008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 123, 175, 204, 218, 234, 243] 0x8040004001000000080000000000008000000008000000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
