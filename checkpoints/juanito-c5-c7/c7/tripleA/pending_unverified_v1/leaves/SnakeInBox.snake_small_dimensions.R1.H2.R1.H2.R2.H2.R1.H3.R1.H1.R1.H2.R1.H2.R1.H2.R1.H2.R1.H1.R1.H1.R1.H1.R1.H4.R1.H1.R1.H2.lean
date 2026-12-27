import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10a60d264)) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x1fa2043e875) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x1408d0)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15a2a4528a3) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x121e3c272)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2644b887) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1706d929e)) (leaf 0x7f07e)) (.fork (leaf 0x1762cc51893) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x114e2226a)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x15069928c)) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1762b45582b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x12d653278)) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1ba2744681d) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0xf21d432835) (leaf 0x63e)) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1fe3045f8af) (leaf 0xffdf825e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 25 6 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 62 (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 35 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 50, 26] (by decide)),(finish h)⟩,(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 95 [96, 87, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x10e615428)) (leaf 0x1f23846c899)) (.fork (leaf 0x3105209411021441004) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x145683286)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15229c51887) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x128649490)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x1c22043085d) (leaf 0x1857032aa)) (leaf 0x12223c0880f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0xf95eb3d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11c63126e)) (leaf 0x1c234450861)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xae14c23817) (leaf 0x14a8e4)) (leaf 0x4c018)) (.fork (leaf 0x1e22c4578ad) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x13e8cc)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1822844e821) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x1622b4548a5)) (.fork (leaf 0x19a32462885) (leaf 0x105e04406))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 11 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 98 [100, 102, 66] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10c611420)) (leaf 0x1ea35469895)) (.fork (leaf 0x1021f430841) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x13f6774ec)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2b452885) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x124e42482)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1422644b889) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x153876)) (leaf 0x9211404805)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0xf75e73cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x118e2a26c)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1a625c4a893) (leaf 0xbe57523a))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1546a1540)) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12fe584ae)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1d638c35863)) (.fork (leaf 0x118a2f) (leaf 0x1035ff260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 26 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 36 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(conC h 11 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x13583a)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15226444885) (leaf 0xb9d6c2d6))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x14585a)) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x15229c44829) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12a64d498)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1422744d895) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x18ff182b0)) (leaf 0x10218420821)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x11ee36270)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x16a2644a885) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x14d86a)) (leaf 0xc3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x134e624c2)) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1c62cc528a3) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x2023e4788e9)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x1328b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x133836)) (leaf 0x1b634c49853)) (.fork (leaf 0x1021fc3e861) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x13be70280)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x16a29451885) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13a844)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1ae2644b817) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x1776e72a2)) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2944a835) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x116e2626c)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2344280d) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0xc214424811) (leaf 0x15369f28e)) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1622b45588d) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13d84a)) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1021f43085d)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1015fb260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 56 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x110619268)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x12e23c44887) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xd216424845) (leaf 0x1448d8)) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x16e29c51827) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x12964b494)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xd219c24829) (leaf 0x15787e)) (leaf 0x1a624c29813)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0xfadee3da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x11de34270)) (leaf 0x1d638c51863)) (.fork (leaf 0x13a2644a885) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x1626bd296)) (leaf 0x5b036)) (.fork (leaf 0x1822c456831) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x133e604be)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x340380600a113c27048020) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x3883906a0cc19031461044) (leaf 0x106e0640a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 52] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 37 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(low h 98 [97, 100, 102, 106, 114, 34] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x10d613424)) (leaf 0x1ee35c69897)) (.fork (leaf 0x14622c42883) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x14267d284)) (leaf 0x110a1f)) (.fork (leaf 0x15a29442825) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x126e46274)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22844c889) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1548f8)) (leaf 0x11e21c07807)) (.fork (leaf 0x1ee2fc5b897) (leaf 0xf85e93d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1a625c49883) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0xb215c29817) (leaf 0x157ea8290)) (leaf 0x2023e478881)) (.fork (leaf 0x17e2bc5588f) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x130e5a4b2)) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1422744c891) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x15a29446885)) (.fork (leaf 0x400608be1702c050040) (leaf 0x104e02262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 41 6 (by decide))⟩,(conC h 7 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 36 6 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 96 [95, 92, 88, 80, 128, 32] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x11361f43c)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x15626c4788b) (leaf 0xbad6e238))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14d69328a)) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1762b4558a3) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12c651278)) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x2b9)) (leaf 0xa213424845)) (.fork (leaf 0x1fe3045f8bb) (leaf 0xfddf425e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x11fe3846e)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13225c49887) (leaf 0xc6d8630a))) (.fork (.fork (.fork (leaf 0xc21742d81d) (leaf 0x14e8ec)) (leaf 0x73)) (.fork (leaf 0x1762d459833) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x13766727e)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1c629c51883) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1de37c6788f) (leaf 0x10960b264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 35 4 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 63, 119] (by decide)),(start h 4 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 56 0 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 103 [111, 119, 71] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x10ae0e264)) (leaf 0x1ae35469853)) (.fork (leaf 0x1fe2043f87b) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x13ae6e280)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x15a29451885) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x122e3e272)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc958b240))) (.fork (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x173ee02a0)) (leaf 0x670ae13c24045086)) (.fork (leaf 0x10d1b3) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13683c)) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a27446885) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0x14785e)) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d62b45582b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12de54278)) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1b634c2d853)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x130830))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 55 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 35 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x10f617268)) (leaf 0x1b23244c859)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x146685286)) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16e2a453827) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x128e4a492)) (leaf 0x1e23b45686d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xd0599244))) (.fork (.fork (.fork (leaf 0x1c220430851) (leaf 0x1568fc)) (leaf 0x15e23c1780f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0xfa5ed25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1388c0)) (leaf 0x1ca38c51863)) (.fork (leaf 0x13225449885) (leaf 0xc257d23c))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x14b866)) (leaf 0x5602c)) (.fork (leaf 0x1e22c4568a9) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x13365f4bc)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c230450899) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x19231442845) (leaf 0x106605408))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨⟨(up h 48 [40, 64, 112] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [100, 66, 34] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x10ce12422)) (leaf 0x1b235c69897)) (.fork (leaf 0x20220430841) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x1428d4)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16a2b452825) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x125e44274)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1b22844c895) (leaf 0xccd92242))) (.fork (.fork (.fork (leaf 0xfe1842f857) (leaf 0x17e6f52a6)) (leaf 0x3a05406805)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0xf7de83ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1378be)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1a62cc4a893) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1576a7290)) (leaf 0x2023f4788c1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1306594b0)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1822fc50841) (leaf 0x131832))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 36 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 96 [95, 80, 32] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x112e1e26a)) (leaf 0x1f636c698cb)) (.fork (leaf 0x13222442809) (leaf 0x11c808))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14c69128a)) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13c8c8)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13a26c4a88d) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x2b5)) (leaf 0x15229c14827)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x11f63746c)) (leaf 0x1d239c718c7)) (.fork (leaf 0x13225442815) (leaf 0xc5d84306))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1696cb29a)) (leaf 0x6604c)) (.fork (leaf 0x16e2d459833) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x13f8ce)) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1c62ac538a3) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1be3446788f) (leaf 0x108e0a264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 28 2 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 62, 38] (by decide)),(start h 2 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 31 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 103 [104, 111, 71] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x10be10266)) (leaf 0x1b235469895)) (.fork (leaf 0x1021fc30841) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x13e6754e8)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x124641274)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13225c4a889) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1528f4)) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ea2d44a835) (leaf 0xf6de625a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x117e2826c)) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x15a2744680d) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x153ea053e)) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12f65727a)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1be2844f88f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1ca38c32863)) (.fork (leaf 0x37c3f85f8ba16c2b84f03e) (leaf 0x1025fd260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 26 2 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 29 5 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 36 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 95 [93, 91, 87, 79, 127, 31] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x11161b268)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x13222443885) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x14968b288)) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1ce2dc53887) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x129e4c496)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x17626c4981b) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x1d21e434829) (leaf 0x18c7112ae)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x11e635270)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2744c895) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x14c8e8)) (leaf 0x60040)) (.fork (leaf 0x1e22c456831) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1346614c0)) (leaf 0x1101f7)) (.fork (leaf 0x1c629c528a3) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1ba344668cb) (leaf 0x10760740c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 31 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 37 6 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 102 [101, 104, 110] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10de14426)) (leaf 0x1f23646b899)) (.fork (leaf 0x3105209411822042804) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x143856)) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1ca2d452885) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x13b8c6)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x15587a)) (leaf 0x11e22c0780b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0xf8dea3d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11b62f26e)) (leaf 0x1c237c6e861)) (.fork (leaf 0x1a62cc4d893) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x15b6af55c)) (leaf 0x2023c4708c1)) (.fork (leaf 0x1de2fc5788f) (leaf 0xefdd8256)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13165b4b4)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1c22844e899) (leaf 0x12581a))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x1b23244c889)) (.fork (leaf 0x400608be1782e058040) (leaf 0x105603404))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 128, 32] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x113e2043e)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744688b) (leaf 0xbb56f2dc))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1468dc)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15a2ac5182b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x12ce52278)) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1ba2844e81d) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x2bd)) (leaf 0xc216428849)) (.fork (leaf 0x1fe3045f8b7) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x120e3a272)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13225c49817) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0xfa1842e855) (leaf 0x14f86e)) (leaf 0x7c078)) (.fork (leaf 0x1762dc59833) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13866927e)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c62ac51883) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x119882)) (.fork (leaf 0x1e2344668c9) (leaf 0x109e0c264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 35 5 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 62, 26] (by decide)),(start h 6 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 32 2 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 59 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 38 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 104 [102, 100, 120] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x10a60d418)) (leaf 0x1101d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x13a66d280)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x16a2b4528a3) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x12263d272)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1ae2644b887) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xc21742681d) (leaf 0x150870)) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0xf55e33c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x11562326a)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a27446885) (leaf 0xbc571238))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1d62b45588b) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12d6534a4)) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1ae34c2b853)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1005f925e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 39 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 35 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x134838)) (leaf 0x1f236464899)) (.fork (leaf 0x3105208c11021441004) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x145e84286)) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x128e4a276)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3605009912c25044018) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0x1021842c821) (leaf 0x15687c)) (leaf 0x13e23c0f80f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x138840)) (leaf 0x1d639471863)) (.fork (leaf 0x13a2644a893) (leaf 0xc1d7c23c))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x15eeb6294)) (leaf 0x4e01c)) (.fork (leaf 0x1822c4568a9) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x13365f27c)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844c891) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1e23b4588ad)) (.fork (leaf 0x19a32462845) (leaf 0x106605262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x10ce12266)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021e430841) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x142854)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x125643274)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1b22844c897) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1538f6)) (leaf 0x11221404805)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x13783e)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1a625449883) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1488e0)) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13065927a)) (leaf 0x1f23d45a875)) (.fork (leaf 0x17e27c4b88f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1021f43c875)) (.fork (leaf 0x1822fc588a1) (leaf 0x103e00260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 36 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 96 [95, 88, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1358ba)) (leaf 0x1be36c6989b)) (.fork (leaf 0x19226444885) (leaf 0xba56d2d8))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1458da)) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1d22a444829) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13c848)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1422744d88d) (leaf 0xd2d9e244))) (.fork (.fork (.fork (leaf 0xd618c2582b) (leaf 0x2b3)) (leaf 0x1c628c31823)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x11f637270)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2644a885) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0xf617c2d853) (leaf 0x14d8ea)) (leaf 0x64048)) (.fork (leaf 0x16e2d459893) (leaf 0xf35df258)))) (.fork (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x13f84e)) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1c629451883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x2023fc788ef)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x108609264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 53 [49, 37, 21] (by decide)),(start h 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 35 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1338b6)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021fc3c861) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x13be704de)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16a2b4548a5) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x13a8c4)) (leaf 0x1f23c474869)) (.fork (leaf 0x1422644b895) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x152874)) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ea2d452835) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x11762726c)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x1a218428849) (leaf 0x153ea028e)) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a2ac5288d) (leaf 0xec5d1254)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13d8ca)) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x17e2844f88f) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x1021fc3085f)) (.fork (leaf 0x1fe2fc5b83f) (leaf 0x101dfc260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 95 [91, 127, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x110e1a268)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14e23c44887) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x148e8a288)) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ce2dc578a7) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x129e4c276)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1762744d81b) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0xd219424829) (leaf 0x1578fe)) (leaf 0x13a2540e815)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x11de34466)) (leaf 0x1d2394718c5)) (.fork (leaf 0x16a2744c895) (leaf 0xc3d8023c))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x14c868)) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13466127c)) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1101a1) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1a2334648c5)) (.fork (leaf 0x10e1c5) (leaf 0x107607262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 31 3 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 37 6 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(bitC h 33 1 0 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x14621441803) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x142e7e284)) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ca2b452825) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x13b846)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x181efc2a8)) (leaf 0xd212414809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1a62cc4b893) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x157ea854e)) (leaf 0x2023e460881)) (.fork (leaf 0x1de2bc5588f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13165b27a)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1822844e899) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x19a31446885)) (.fork (leaf 0x400608be1782e050040) (leaf 0x105603262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 47 7 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 96 [95, 94, 92, 80, 128, 32] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x113e2026a)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a23445885) (leaf 0xbb56f238))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14685c)) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15a2ac5188b) (leaf 0xe8dca252)))) (.fork (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12c6514a0)) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1422744681d) (leaf 0xd3da0246))) (.fork (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x2bb)) (leaf 0x19231c24847)) (.fork (leaf 0x1822fc5d83f) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x139842)) (leaf 0x1de39c718a7)) (.fork (leaf 0x16e2644b893) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x16ced229c)) (leaf 0xf3)) (.fork (leaf 0x1762dc59893) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x137e6827e)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c62cc558a3) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x119802)) (.fork (leaf 0x1e2344678c9) (leaf 0x10960b414))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 35 4 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨⟨(up h 55 [51, 63, 119] (by decide)),(start h 5 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 56 1 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 38 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 104 [103, 100, 120] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x10ae0e41a)) (leaf 0x1b635c69853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x13b66f280)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x15a29451825) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x12363f272)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x16e2644b817) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x151872)) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ea2d452895) (leaf 0xf5de43c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x11662526c)) (leaf 0x1fa3746685d)) (.fork (leaf 0x19a2b446885) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1478de)) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1622b4558a5) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x12de544a6)) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1021e430859)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0x1308b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 29 2 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 35 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x10fe18268)) (leaf 0x1f23644c859)) (.fork (leaf 0x11e22443883) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xb212423845) (leaf 0x144858)) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x12964b276)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d893) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x188f0a2ac)) (leaf 0x19e23c2780f)) (.fork (leaf 0x17e2ec598ab) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11d633270)) (leaf 0x1ce38c51863)) (.fork (leaf 0x16a2644a893) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x14b8e6)) (leaf 0x5a034)) (.fork (leaf 0x1e2304588ad) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x133e6027c)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1822844c821) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x19a31442845) (leaf 0x106e06262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 44] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 31 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 98 [102, 66, 34] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x10d613266)) (leaf 0x1be35c69897)) (.fork (leaf 0x14621c42883) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x141e7c284)) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2b452885) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x126645274)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22644a889) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x1be1842f857) (leaf 0x154878)) (leaf 0x6a0940a805)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x119e2c26e)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a626c4b893) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1576a754c)) (leaf 0x2023e4788c1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x130e5a27a)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f899) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x19231444885)) (.fork (leaf 0x400608bc1702c050040) (leaf 0x1318b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 41 5 (by decide))⟩,(conC h 6 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 30 2 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 36 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 96 [94, 92, 88, 80, 128, 32] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x11361f26a)) (leaf 0x1f636c6989b)) (.fork (leaf 0x19226444809) (leaf 0x11c888))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x14ce9228a)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc568ab) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12be50278)) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ba2744d88d) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x2b7)) (leaf 0x1021fc2083f)) (.fork (leaf 0x1822fc5d8af) (leaf 0x12f8ae))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11fe38270)) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0xc6585308))) (.fork (.fork (.fork (leaf 0xf616c2981b) (leaf 0x14e86c)) (leaf 0x78070)) (.fork (leaf 0x1762d4598a3) (leaf 0xf3de03be)))) (.fork (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x136e6627e)) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1c62cc538a3) (leaf 0x12681c))) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1de3446788f) (leaf 0x108e0a412))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 35 3 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 54 [50, 62, 38] (by decide)),(start h 3 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 55 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 38 4 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 103 [104, 119, 71] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x10c611266)) (leaf 0x1ba35469895)) (.fork (leaf 0x1021f43c861) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13ee764ea)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15a2a452825) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x124e42274)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b22644b895) (leaf 0xcbd90240))) (.fork (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x17aeee2a4)) (leaf 0x10a20c02803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11862926c)) (leaf 0x10f1dd)) (.fork (leaf 0x1a22444788d) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1546a128e)) (leaf 0x2023fc788c1)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12fe5827a)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x17e27c4d88f) (leaf 0x124818))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1ce38c33863)) (.fork (leaf 0x1171bf) (leaf 0x102dfe260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 29 6 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 36 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(bitC h 30 1 5 (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x111e1c268)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x13224444885) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x149e8c288)) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ce2dc53827) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12a64d276)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xd259d244))) (.fork (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x158900)) (leaf 0x1422741081d)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0xfc5f125c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x11e635468)) (leaf 0x1ea394718a5)) (.fork (leaf 0x13a2644a815) (leaf 0xc458123c))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x165ec4298)) (leaf 0x43)) (.fork (leaf 0x1e2304588a9) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x134e6227c)) (leaf 0x1181f7)) (.fork (leaf 0x1c62ac528a3) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1ba3446688d) (leaf 0x132834))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 31 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 37 7 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 102 [104, 110, 70] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x10e615266)) (leaf 0x1f23646a899)) (.fork (leaf 0x3105209411821441004) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x1438d6)) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x128649276)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x1021842e859) (leaf 0x1558fa)) (leaf 0xba1340e80d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11be3026e)) (leaf 0x1c237450861)) (.fork (leaf 0x1a62cc49883) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x14a864)) (leaf 0x42004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13e84c)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1422744c821) (leaf 0x12589a))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1422744c895)) (.fork (leaf 0x400608be1782e0580a0) (leaf 0x105e04262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x11462126a)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x15a24446885) (leaf 0xbbd70238))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x14fe9828c)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x12ce524a2)) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1ba2744a81d) (leaf 0xd45a1340))) (.fork (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x2bf)) (leaf 0x19a32c2684b)) (.fork (leaf 0x1822fc5b83f) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x12163b272)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x16e27c4c897) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14f8ee)) (leaf 0x7e07c)) (.fork (leaf 0x16e2cc51893) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x140850)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c62cc51883) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0xb0559232)) (.fork (leaf 0x1e234466851) (leaf 0x109e0c416))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 35 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 62, 122] (by decide)),(start h 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 61 (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 104 [102, 120, 40] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2c265488718960f2a4438b4b0595221c52562cac50e152c0e562870895832b043764b0195821baa55ecabd0d852bfe55e86c0959b2b343534afd959a1a924e3c9c70d2d2bee4e38694951f2a3c3434af9951e1a1255ccab90ced2b0e561866495ef2b0c3314a8d951a194a57aca8d0ca12a2e545862695e72a2c3124ab5956a1852578cab50c252bbe4d985fe95db15ec2754aeb8ae20fa2574c57b07052b9e068856695cb0b9c2b04ae387ba15b2570c0dd0ad12b7e07880dc95bb15f4266850095b72b2c01a829b15b308cc2af4ad78afa137c27d4ad58ae604540a1812a95a715fc21f851e95a3133426780cc959f14242914ac98942159254ac8f3152a23d24e1c7b515261eda562cac10de22b144e14ac1957a2b045644ac595822b143644abd959a2af43544ac1957a2b043564acd8d421a8c565cacb0ac609bc2b04acb8072157c13a856095931b1436786d6957b2af44e38698957b2af45478688957b2ae455e867895732b0c55c86669587197c3308abb9576158c1268564957700a42af82490ac92b1e4fb8ac70e8927de39b8a990e712b1e5638ac515821ccc39186cf13ee1b6436386c90d721aac351828b0ac127de5488ac715722af45478ac1138e1ccc36787350e3a2afc38486ef13ee199c33c8abb0d121a643564abf8e461c8437b85af0df12aee55c8abd151e271c39187210dde1bc436e86df0dae1b144fb86670cf21a2434c86a90d421a8c02a82b10ac527de36f86dd0e461c8432f866100ae0acc2b14ac795222b1c38f4a918e222a443894ac7958e2b04562870d0e1e1bdc37c89f70d561b244e186ef156f1b742d686de93871b3c36c49f78df21bdc35085ab0d452b165608ac50d612b0656089c70d352b065608a8f0d152b0655e8ac10cf52b1e55c8ac6957b2ae455e866895732ae4546865495732ae45458ab50c7e190431a86370c4e184c30685930c1d2b1e5638abd15822b144e38a8f0dea1b3c36c86f30dbe1b74334867b0d161a6c35886c90d561ab435086a30d321a2433c86670cbe198402c82b50ac52b1656289c70d392b165628a8f0d192b165608ac50cf92b0655e8ac10cd92af655e8a8d0cad2af655c8abd0c892ae65458ab90c512a2e3108a8b0c452b1e56386cf0db52b1e5638ac1158a271c5478a8d15721b2c36686b70d7227dc32b866d0cfa1a3434e86af0d621a8c34d868b0cf619a432a89c30c5218fc31b828d0ac1270e31089c30c4527de55e8ab90c86191431b862913ee188a563cac7138e2a3c5628ac1151a2af455c8ab50d661ad4350869d0d1a19f4335866d0cbe195c32186450c6a18ac006860d0c252b065468ac10cb12a363268a8d0c9d2b1e4e38ac70d3d271e3488a970d252b1e5478ac70d1d2a3e3408a8f0d052b1e5628ac70cfd2b165628ac10cde19c432f86590c9a271c3274ac7958e2b143394ac7958e2adc32e4ac7958e2aec3254ac7958e2afc3194ac7958e2b0c30f4ac7937e26f43054ac5956e2b0432d4ab795762adc3244abb957e2aec3184abf95862afc30e4ac3937a26ec3044ac1956e2af43234ab795762adc3174abb957e2aec30d4abf937626e43034abd956e2ae43164ab795762adc30c4abb937226dc3024ab9956e2ad430b4ab7936e26d43014ab5936a26cc3004ab3931215e44c34aa7954e221a558caa711092abe5538882955b2a9c4404aab954e21fa554c87d154f15bc43d4aa5801217440054aa38012173c0054aa1801217340054a9f800a17140034a9d800a170c0034a9b800a17040034a99801216cc0054a97800a16a40034a958002169c0014a93800216940014a918002168c0014a8f800216840014a8d800216740014a8b800216640014a898af615c42c64a878af215bc2c54a858ae215ec2c44a838ade15e42c34a818926002a53fc491001529f6247800a94f712340054a7988fa002a53bc47b001529d623c800a94e711dc0054a7188ea002a537c473001529b6238800a94d711bc0054a6988da002a533c46b0015299600584690011298e00584670011298600584650011297e00584630011297621b800694b710d40034a598866001a52bc431000d2956217800694a710b40034a518856001a527c429000d293620c80069497105c0034a49882a001a523c413000d291620880069487103c0034a41881a001a51fc40b000d28f60038409000928ee0038407000928e60038405000928de1fc8002946b0fdc0014a3387ea000a518c35d000528be1ad8002945b0d640014a2b85fe002a514c2fd0015289e17d800a944b0be40054a2385ee002a510c2f50015287e179800a943b0bc40054a1b85de002a50cc2ed0015285e1698002942b0b440014a13859e000a508c2cd0005283e1658002941b097c0034a0b84ba001a504c25b000d281e12c8006940b095c0034a0384aa001a500c253000d27fe128800693fb093c00149fb8472000a4fcc22b000527de114800293eb089c00149f3836600224f8c1b1001127be0d7800893db05dc00249eb82ea00124f4c1730009279e0b1800493cb058400249e382be00124f0c15d0009277e0ad800493bb056400249db82aa00124ecc00502a6001a4ebc00502a2001a4eac005029e001a4e9c005029a001a4e8c13d0001273e0338000939b00bc00249cb805a00124e4c02b0009271e0108000938b007c00049c38026) (q (ReplayFast.packedGroup 6 0x214a64bc85517fe214a64ac91315362452649cc930ac624f40c3893a992724f45bf893a9923257c5508960991f25b42bb8c4512d532364b88aa512e531ee63d856b191a15fc4cf8b41133932364ce899f18f62d86289856a98f7267c5f2899c98df262c637857d18f615fc5b0898c98df262c4c68c7b099e15fa63ec991132631f45eccbd90b0131f663e8c6f0af9322e05580cc991306140c38c2293a7099454249d791120f8c44549d993b2275c4e98c36990f15a44f189e101ad32161cf856899072a7c5424c8186ea02e42b44c6f932207344c94c7f872a159a63bc9ab135929ee53f8a7b0aee2f446128c770ac631fc637856498ff01bc170856c98fb26445a6899298f7262c593898c98f30b6c2b04c7794fe29ec2bb8bd1184a01b4637856498eb03b42b54c73853e1582638c5690ace2b2c14580cb073e0df405b856a98df29fc540833f06da0d9c2b5856d18da15f4627810e98db084c2b64c6b810602345434bd1828e2f42634ca330b09319e2bb848918813196109820d0afa3136626858098c71adc14386b898c3084c2be4c5f8eb20c943ad4c5d8aee31146204c5b8b2a017a62cc57507e617ac1f84c5782f205fc5414c55843a157a629c5631856067c0304c51959600d42b0855f050208b414f4c4f81e603c407a85810ad2313626f8c3e989716045ec8c3e989314a42bf4c47825a16445944c45891606b42be4c43951a2b0a620c4c50aed30fe29f8580987b22241f3888a97d32fa42bb4c3b832e05940d34c378ac6303c61b4c398ac605ac6158c37950600cc03049c98ac615ac607806101d203bc0f789c9150530ce6198c24982b00cc01d8c14986b158c5e0805f0076303a619c14b0aee2fa42b94c3184f60a145424c2f89be150a616c027006a2f02615c16502d6303a614c5410b01309e2c0853b0bce1502612c4c30aed308e291857e984314ec2c04c1f9782307601a855e97fb0a742b04c05980a2ff260dc2db0ac53066292857e982f0ee41de856b015615a260ac191032a2a0a609c3a10ad13046067856695cb2b940c28060981f01140258a82981b15f42108b4d09fd302e0448081150d302605580b90729301e2b380ab019d301607e83bb0ad5300e14d8b37046e15ca600c2db030a2f025ffc0fb01fe15b45fec3bf0ad12fee2bf85090a8a2d1a5fcc5550942147a5bdc05116f62a0a5fbc085010e160a5fac3b907b52fce2af82250bae087a5eccbd909d215a25f8c4c70bc613025f7c577176a1304261847f17db125c5444beb826a15d25f4c4c50bda130a5f3c2c90ac52f965f281f50b012f9628585150afe07c42b54be197c215fa5f1c57f0a0a2f8624a852697bf15f42448b4d0a012f7609b857497b714042be4bd9969a07442be4bd780ca158a5eac2a50ac12f4e27c857c97a30ffc2ba4bcf81b615a25e6c0eb0ad52f2e1b3856497932aec0138ba50ae92f1e1b383de964f06fc593857c978b15d40a1811502692f0e2be848709f12f0602e8562977f0c241bb8396977b03dc07880f90b0215ac284853e9777160428483b90a9214fa5dcc12b0ae52ede2b28563175e161416289fb069d2ed625684ab15112ece0de81bf071d2ec606c856896ab0c7c5aa4baf847a09042c24bad8aca092c5d5c4a906992ea62b6855d174f0d9c1eb4ba58aca128c5d1c36706992e862b2849b067e0d3a5cfc57d0a962b5a5cccb9912412e765cc892297372e644924b97972e25a25ccc91d153a247a5cbc9651546259a5acc33f16b12d8e5b18934972b2d8c49b4b9396c624e25c8c9450336251a5c7c17d02ad2e3626684cf171703242b34b898ada08242bb858106de0ef41ec4b8787720f725c2c2090b012e0e1d7856a9703037c2b44b7f889611242bf818d0ae92df62b2834d06aa29ec5ac4b7b8556014c2b54b798ada0b6c1eb4b7789f213ec2648a7515112dd61da83dc96e71224245809e96e32cac27c8a6f09062a225b7c56d0a9a2db61de83dc96d713342698b69840615fa5b3c3510ac92d962b380ab15cd2d8e4988a9f12652d860e28b5f89b2159a5aec4ff0af928de254851e945f160429f853d145e28dc2c24b5b8a7a16025acc33915112d5e27e85f709f1295e2c0853914ae14fa5a9c0f301e203d45a94a49898215da523c06b05be158a525ca4b15092d4e2c08545099a15a426f8b53042613fc28082110aee11fc52385070a0a2a241b8839f1492158420f827b1509291e2c085690a7a14fc52384b7095614a45448a3f149e0dc4542839f04f615825aac32315112d4e2b485810a8a133426f82130a02120c2bb4b5181e203f45714b4f86760d0c5444b4d89ce13842b481d70b012d2e0c281810ac6092c2ba4b4986260c0c5444b478afe13342934b458a4e15fa5a1c30d06022a225a0c1eb0a2a160259fcaa3150d2cf60b6816715052cee2bb84ad08fe131259cc0cd0acd2cde2b08017003a157c138829a966b12942b24b3384e20e3a598c56d15ca0f5a597c06900da2cb61eb856c965715f427f85f109f92ca60978572964f134c0e58566964b26c44e04a95952a23f2591ca9511f52c8654a88f8963f2a5447b49c393861f0a58ec9c30f812c6e4e187be9633270c3de4b1793861eea58ac9c30f712b1e563875693ef27dc3a14b1393ee1d02588c9f70e7d2c3e4fb873c961b27dc39d4a9195221c72585ca910e35) (ReplayFast.packedGroup 6 0x23ac5914b2191d22c8266bc8e716412c7e4728b1e99f3238c58f4c97992e228257ccaf91121325e57c888c954f21e45534cf790ee2a9a558c8751561338e4398ab0955f21c45574aad90de2ab2555c86d155933866708aaa955321a45554af995f22aa2670caf910d533964218ce499cf21046734ce9907e33a267dc83d19f533f641d8cfa99ab335467e4cf5906e33f257ccaf919e9335657c883899d720846754b99903e33aa676c81d19d92e7640d8cec99df20646774b9b902e33ba680c8151a01340e4098d0096c72d8c6814cff901e340a57ccaf919fd2d8e4088af995f21fca5cac7f715f32be43ec4b9395f21f724e1c7b313852c763d88b1c962f1ebc58e4b1b8f5a2c6a58cc7ab1631324e6498b1699331e9c58b4af995f23262649c7a915f32be43c64cdb8f222be657c877299b31ddc57ccaf90eb932463b08af995f21d2a587caf90e9d2c4e3968b1296231cac5884b97972e2c3a586c727161d2be657c8b0c972f2be43944b0b8e0e2c2a647c70516152c263818b08960f1c045844c6f98de2c1a582c6fd160d2be657c8b0498df1bfc57ccaf90dc12a4657c86e4957b2af45484aff95fe2a4257cc6d115f21aea621caf90d7d2a2e5458c429a1334246214b25935e2c92579c5fb15e52ace2fe8af298fb31f45598c6e991b32346478b9712ba324266eccdd19b1337e66f8cda992b32546494cdd99ba2e4a66fccdf1729325664a8b6299bb33744974cdf99be24b264acc951255337666e8b9a99bf337c5ce4c95992a2e6266ec91119b9337e4878cde992b243464a4aa990ce2aa2672cce519a9339e6738ce099d333a46714cfb99f633da67eccfd192d33d667a883519f133fe4068cfe9387270c66b4b1d963a33c258dcb1b19e52c6658c8d04962f2c5c6834c9999321e9458a4b0d8e4a2c32582c6fb16092ae655c8acc95f32be457e4ab99572271a57ccaf915f52ae655c8a8e95f32be433a8af70c722bd2579caf315de18425b0cbe516c132f60b88cbd0ae535ee2678d79964e15fa61cc16518712dde5bb857c995f32bc2bf4c0185ce3002572cae50ac5314e0d18c529807300c2b04b8984222e225b8cb710af9307e1258c1e9917322c2b34cab81e632aa55acab50ac9319610a8c6497eb2fd42b64b7596ea15b25c7ca9b171d35de567857e9aeb03342b34bf197e215da6b9c0ef0ad535c6074856a9adf035c2b44d6d87b615b2549ca9306bd35ae1a985649ad30d3c2b24d6786a215926b2c4c70aed358e1ec856c9ac30eac2b54d5f875a15aa6aec12d0ae5356e29c85809ab314dc2c04d57858e158a6aac39b0ad1354e27d857c9aa30ec42b54d4f874615a26a6c3a10ad1352e1ce85689a930e4c2b34d478722159a6a2c51f0afd350e54b82609a832a7420d4d3f81ce15aa69ec2070b0134ee10f855e9a7314842bf4aed969a2bb269bc10f0ad934d60f1857c96af2d5c2be4d3386aa1592698c2c30ac534be112855e9a5b088c2af4d2b80be158a694c29b0ac1349e15185609a4b0e3c2b34d2380c2158a690c0630ac5347e09c85749a3b2a6c0ab4d1b827615d268cc2a10ac1345e008855e994f29fc6534d1581620df42b44d138ad6288451183b09a2308d42b04d0f8afa1344686c48317b52d065f28b410ad5342e07880f70ad614242c04caf81e203dc2b58acf0b012f6625884b30b09329e53b8ca6969b2d345ec4a3f85862f9c51f8a55195d2a2e545863c9a132a2c31d4c9999321f22683cc990f95341664c87cc9a07208c4134d01904620a267fc823104933f6422884899f721144254cf9908a211a64bcc9710b133de64b885a99eb325c42b4c95992a245a649cc93127d33ce64c87ce99e332643e84cef904620aa676c823105933ae411882e99d321144264ce7908a213a672c84510a1338e64b885c99c3325c42f4cdf992a246266ecc951235336e649894099b3324c4a14c919922258a647cc8f12dd3236646897499af32643e94cd5992e218263dcc7b134127de4fb875498df31bc4c74c7d98fa2652563cac70edd334e2bb855718cd33461a2833d1511333e61f819b0a8533360388077150d2d360e68b4d0af9332e0dc81bb150d2e8e55d8b3517461592664c219042e1612663cc0f01d5331659381bd09f1330e2bb84a106ce12fa660c56700762ce265fc31d06122a22622cc450aed32f621285609977137c5ed4cb9897e15da65bc5670726280c1c74ca58aca2afc1a88a1b1949307e2b18abb048e307a65acbb518cd32ce21e8c30996329dc5444adf95be15a2657ca0b150932b64ef8a82995703c407a85810ad232a626f853c994f28845444ca594fe2a22651c58103d215aa650cabb157d327e08a8574993b0a9c1548a84993708842af4b0381f20f2c2b44ac586da15da578c3950acd2ad611d8351157e0c5c5a74abf869a1592546c56506720d4a561c04f15052a4636786d4958f2b1c4fbc9f715222af456689c7151e2ae45618a8d151618ec31b8abf0abe006431a4abf95222af456689c7151e2ae45618a8d151618ec31b8561046a18d2548ca9115821b3c36a4a9195221cc4585872f157e1c12545ca8b156a2bbc2fe85fb15e218342c7860e95232a445628b010dbe1b7458186f70b5a1be264cc5770aca1f1c1b687c4992f325c2b58c990ada215407a8852992f325c2c08855078e214a64cc855180a))) (q (q (ReplayFast.packedGroup 6 0x15dc2ab8d9d0ace0b6c2b1818505ce08241088ae50b022b8c5b78d890ad6305c2b481ef16a22774603803b00ee333461b8c0b03b22b826d4cc1f174936465e881431972121c2b94a69890e2e7a5a0ca231aa9326e2af8c9b0bb634ba656c1a71aba27a465649ed89be32126cdc3e11b35277669180e51ae935be60f8abe990f2f4c6a984cb09ca2a125f8c481090a2a224e6c5670ac600cc69189cd1ae9366e565803518a9274e13989d29b3b07e41078d9c95f725146cf89469757091c5d54afd97a629bc5ae4d9d9b3a15ac2be8ae50aee0d9c2b24ca395122ed46514b0f8afa108c5e14c5b959600d46924ca389b630fa6cec1e90b020b9416d8563030a15f42ad81ef03da367417382110aee15941b38b6f15c615a407e8ca30abe316c5e480e518022b2c01a8b0f1a4a31fc2688afd0ac607bc58780e517920d9c0f6818515f6366c2518a271ad52bf62b98423090e2bf46a984a3169a14d42ba8bf117a22fac08f8c0b190e35bc4ee81a695fb15f42118afc99470b94108857d0aee15941b381e90b022dbc2b482db0ac606142ad8ae301fa328c4f681f703da36741738b4104e2302457a857514d22aec013802500462afc699849d1b2235cc02c8da90ae62fcc5148bec9b5315dc24b849d0b0215f40c28c2b028636a45f78bb5151212f426d8d5318520a6461d8c55181e045c5c74da9953228a45cb8da9022e34ea6c8c5770b0215f40538cd1014a0cf4551847f09b612b45f78bed150e354c6148bd10ae606ac0898cbd177236440d34a698afa0b942bb821106ce2dbc2b482db0ac606142ad8ae301fa0b8c17382d7180234ac57d8573084608cc2438afd1786354c534853517da2fc45e883fb17d6332400783e519352bd61238ba49b3f116c6cf4afb985615a42ba8143034e2fac4ed8113181e302c6434ce193ce2e025cbc1ab03522a1a545c97f096a25f2648cc9115162c1c5888751172e2c343bc8ce116322bec58987530ece1dfc4fb8b0b0eda1e04647879b162e2bd45c9879716361fa43f28c9310021ff43fc8ceb19da33bc6808cf719ce33a467e8aef19c62abc5558897112a224c45588a71146230445e88b919e6236446a8d8e9527289410c8a29042e33245ec8a929b532fcc6978d111771369e2f78a489b3b083c2be85770aae367455082db0ac608242c0856506220c0c1b38bef0abe2b945f68bd118b615ac2b98c2b002e06ac6d2c11b1771368e20f8a8495cb082410889ed0b012fb62be842317d9316e16d8563030a0b9c62d8ae493db0ee44f64d9d841e3672629c54f176a30926c4c1e51b1216042a78ae293db15345714d9d9b3a27b26d0c33f151127b62bb89ed06ce15924f6c2e5041216042bb854f042215f416d8563030a0b9c69189ed17822b8c5b78d89077215a4605856b01fa03940228da1004e15942ba830306262fbc2518bb517a20ff462e857318a6005c0d38bb9190e04645414da18abe0c442b24d9f88b22a126cec5651b3a0d9c2bb4d9d841e0b6c2b185650622157c172818505ce165469589ed161e0c4c181857d1b3615cc21185770aae2fb62be84871aa608242c08afd09b62fb26cdc563030a005c0b285770aae17542c08bb517de2f440d381f913be2f1425183fd18ba357257ec57d04222bf45714d9993d22a0a6cbc2791509364600a8199033a160a6bfc8ad115235fc6c84d9588fe136c5ed4d9388fe136c2814d91918222f446b88d31b1f33c46c6ccd7120e24146c08acd12aa341a6c5c57708fe310453a8d529b1307940f68ab98b020ee42b54afd8aee121c5f485351aa5328e1e083b71945344600c8d110abd2c3e01880371505336645b88d099b722dc4664cff911e227a556c88f114933d667a8aac955333d45544d018fea34025cacb9519fd2d8e3fa8cfe993332643ed4c9399261f8266ac7750f1d33863ba879495f31d343af4b0d8e9a1d92637cc6f16192c165828b0c992f325c57c8ce119aa2d8c5cacb9517272e4c649cc9319b63364648cc91161e2e5e6378b9695cb0b6c5724c6f952231ba5fccbf90afd2a2e5458afc9a13342455c4aff9a122bfa55ecd091579361e6848afc992f342464b4af99a122be2670cd0919c133566848cd496c734245b14b959a122e525c9cd091725324e6848c9299b7342466d4cd99a123362648cd0919212c3e6848b0e972f34245cb4c6f9a1231ba621cd0918852a466848a909b0b0f442774d838a32113a560c51707092af655e8ac095fb2af43734aff95fe2bf2621cc430dc52ae655c86e295fb2ae43744a9195722a4263dcc7b134d31f64c08c7c991b32344bd4d079a0e25ea66eccdd15f9360666e894e9a0b34144a74a9591ba2a52679c8dd19e535fe46d8cf29afb22c44624aef915e2312672c8b1118d2a9e553889899ef33dc44c4ceb99d633925cccb9919c92bd63f6880495ef1fac4024a8f8fd6201a4e1c79f1385323e3d089c2958f2b1c3c34b0b958e1e12580cb0116152b065608c8e95f72c046474c4398861b4a55ccab90da5271e4d489ac95e718345794ab38c1a2aca58ac60f1565337e66f8b1495fb337c4a84acd99be252a64acc9512912c5664a894c95732ae435e4abd95722af2621cab9188531ee4cd8c7a98fb261463e4c8d92b63232683c959191933764858cdc9a0b242466e4a9591e22a52679c8ef15292c8e4768b2299e3) (ReplayFast.packedGroup 6 0x2d8463a8cd11ad527a62b18ae316de2adc1dc8c1713d215aa72ac57f0aa6158c0c18be10aed2dee2b18183004e00d45e04e478abe01d47234e4d85ce0b6c2b182e50ae6060c0a181a70b9616042bf85531c9a159c5bd8e55060e0c142af8e47804e391a5bdc317094e2dec18d855f1c8f005c08a80351a2d39562bf855305ca0b9c16d85630ae6060c0a181a70b9616047268e51188a39541ea8e4715aa157a72ac5670afe154c5718b6f156e0ee460b85670ac615ac5808ae7007627a66e98c37181e27a45e64dd393c6374a729c57f1bb22a242828b449ca315fc2a98df29c9f2c046034e4d86220c4c181855f15aa31146f94e4b8afe133457e8b5d1bb214bc5a34e498aee121c6f94e478afe15dc2508b3b062e0c146c48a891be614145a28ccf89e2333a5f0c57f0942158c5e08abb16f6359c55f8a1b00f22a245c68a8117c12e9e2ab8ba69c8b305c1de83b90ad215ac6058c8301fa2e0256acad50ae5272e4e58a829c871dec6648af8994716042a58ca29ba337442a585809a0f15246f14b7b9576009c55f83170abd34ee69d8bce9c1b1b7c36e8e0d16f615aa718cdad1c722cfa588cb111c612b363c583410f1133764838cdd159a341a720c26d150938fe2508576996f2d2465b4aeb8ae615d408b8aea9b83159c03a8d1e9c1f383c6e0855e9a0f25546834e3d8eb637343ac4e3b9596351a6a4c5671a922a225c9c7d50fae2e4c1bc856a9c731e2c3c48341015215aa6a4cb4906ee35226a7c5691a9e179c6a54e378ac22ff42ef8c729c6b15442bb4e019c022a125ebc27d19052c4e5898bd69c67060c5e04b1382fe303a4e1c507186137ee5658dfb07122e2a641c289190634ea648cbd10aed3826704855e99272b2c6fd838915cd337e62281df17a538862508551176a13246f14e239c46388466f4d8d9c42388c6c64d7f9c42388c6bf4d819c42388c6c04a019402388c6498e211921325e5008c93192d2c2e58589c2991f2c2c6474d099926342257fcc9315fd310e6498c429523324c5484b0d94022c32637cc9318dd2af655e8b129b0f324c6c34cdd9c46337257cca0115f1341e7108d069a0b388c6824acd9c462b325caca0119262e52718ca010ea138be500875293ef27dc3b64d1f9a3e159a716c187030a3512715ca55150938a668a80ab182e15a426f8c311909389e6bd81c50af938965a681dd1aa52c0618c807b0abd2ade5ff8581077a0ee42b48b510ad537ce2bb84a11be5336e2b28ac51ad52cae2be841d09ca2caa70acabb048e38545e04d5b8b02137c6ad4b1f8ad6357c2f28d6099f333e458f8e0b19b52b1e21e85111845345605b8d150ad52c2e4fb8b0b0ee22b1c3ac85b50eb52af66498abd0df21bdc55b8b009c17237c70588e09c47249c65e89289c4325e459a897693ef27dc500ca010abe1d2403d8746940315943a483190e8d2b1e3b58ac69603361c5804e078eb60ca43ac4dc19b82381c2b94c95860e0c0c5734df9957637e2646c0a10b36028a66fccdf191a25544ab89531bc2325268dc889023a222a663ccc70ad52df62b28b7d1a3634ca4e2cbc1138a348a68fc03517152f765ee85b91a3d34b66968a0118a9386e2bb8e1b042215fa651cca30b01282e6af8a0b1aa1387e618837f1a95387670c856a9c3712842b24e1996b2354259acb350aed385e0ed80bd15c138560c5857496072ffc5814e1397be2b82708c89d0b76226a707c8890242222a706c6df05561b72705c8cb0b7e2322704c56700ea2e2a703c88907ca222a53acc2114ea2d6a702c89d0246226a701ccb1181e34aa700ca9d181d37fe55d8ded1bf137f61c58d44959f2b3c2bf4d1d83863472579cab304362bca6facc0f1be937ee18785649bf30b045e04df781522cfc6684df597ae167c6914df3976a3102658c17b03122a0a6e3c50f0a0a371a689cd13196137c64658133119137be25085769bdb2dfc2238563030615d26c6caad117e23646788cff117623546c64deb94562a226f4ca9d1509379e5518ccc9bb701e403a8ddb157d359623f8d649bcb11fc2718bda9bc715fc2848b449bc3251422a89469a3733442b580ab18e927be4f78d1a9bbf2aec55f4ddd8afe342c5a24ddb8486157a6ecc499094e2a226ebc4dd09b632745ac8d5e96072c0c2c04dcd865e37326eac8cb026223226e9c9e1179d37462c08b831abe289c6514a4b8a0a2a2252cca591495373e4a289470326065c5414dcd86522a226e5c0b1015635826e4c97f199625f26e3c58101e615aa6e2c5b71a6d370e63e8c7a9b0315d44708d811b83222408b888a940b15a452e8505150a2d545028d4a9b7f15dc10685810a0a12ac63249ff940627fc6424d81912633c44548907117a36044698d0719ae25544828acc9b7b0da42b24dbb8ac6303c6914db98ad230c4542837b1a9d36de1dc8c170ad603f45704d1d82223472623cc470ae536d62b182431b6709a46984db18ae6090c125855f0aea2b5600b8ad49b5f2ffc2c04dad8f1633443c44dab9a2208c404e4d8f82122cb2649c6351a2218da5c9c7d519021f5a664c75b01161d6269dc041007a2a0a6d0cd6b151a36825c7c6df009a1b725f6c89d024a226a6cec20f1b39277650e8a1b1aa136261828317176932d618683011969353650e8a191a99369e6d38c40949728145254d9d8afa15940fb857706ce)) (q (ReplayFast.packedGroup 6 0x2b8c4c18d8b0ad20ee463b8c1118f602bc54180ad1a2a33245ac8b0110622b3439086f90ac61e8c6b385d90abe391c01a801711be348468b804f0252047408d81270dbe35844458dc91136143c63e8a891686287c3b8809f162a280406a86b69a930b6c1738e4d084e15cc0b7816502d6392c2b1857f0aa635145a28afd16ba2f4c6838b610a1e2d346a48d7116b22a2454c857706ce30cc10685cb15c62adc69e8da116020c142af8e47006a005c2ba8d171ace0fbc08d8ccb184930ce55d8d669ae3120c2bb4d4997a62bf46a484830aed30565918cdd120a297e66b8b211c16233a725c5630afe154c2b58c571c96298452f84c916e215da62bce2d18ae35ec266856700663052725c5630ad6303c2bf85531c9613342b389d9186a2a0c55d820d03e615dc1b38ae31b162adc6b88cd11acd392e2b1856b181e15cc2bf8553168a2bf45e98c451c9630cc5808ac10ace2ccc5a4855f1502005c6958abb1ace36f404d4ac18ad6158c61a8d23157600d42bb855f06ce0c145448a811acd30ce2b58c33186a2aec2bb8367157d30ce2b58d25159636ea725c4890aed39367268576995301d403c8bab0abd39362bf82db0ac60b94726857509520b9c2b98ca91c9630cc71384cd1582157c01a807517152b06560857f05b60b9417385731c9a15d46548c331caa15d41238367099212a417282db0ac60b9c2a98d67194e29ec544847f1b4d39567268575048e2b041b3857f05b60b941738573195230cc26484a90ac6154c72a8319199e2a2453d8d66982b02d46ba4ccf8afe0b6c17282e71c96154c23f8ccf0afe154c16d856305ca0b9c6cf8c8916c211fc1b384c9171a3054019805b18ae08341058e5115c6310455b84af1a7a07542b48a2116ea34545e64e5586ce2afa667c14b198529ee5408a7b1912367a510c56909c611fc6a582931aa52b061b3857f1c9a15d4560855f060a2eaa50cca19144235aa560c2db05ca0b9c2b9857f1c9a15d42548ca91c9630cc71384cd05b637042b14ae985160a446974c338afe12a472585630aa638b46cf814b198615dc1b3848308fe30cc60f8ca495d7307c6b34e4b8ac615fc2a98567166613345a3855f1c5a367c0a58cc30aee0d9c23f8c3314fa2d2462d8bc9178135262878d489b3f172c0d34ca98afe39342ba8553095232a42b384cd1a8a16045a3850505b62ccc2af82e70aa613346cf83670aed367e2b18e2d1b3e37e455f8b3b1691367e2b18c5b16762d225d2c9df188d32a62c0857f1c9a15d4254857305b6158c17385531952052c2bb8cc306ce120c23f8c33174a157c01a8075171a38b460f8ca4974b091c6c48ba4995332a42bf85530b0239342ba84a905ce0b9416d8563034e37b46448e2d159e141c265856b1c52367c2af824718420d9c2bb4d9f85b6158c01a8ad0995339342ba82db05ce32a46cf83670aed347626e841d16b9367e2bf85530952158c71685811a0e15ac60f8b451a8a294c2208e290a0a367c01a855f0aa62afc182831716762a226cfc57f0aa62d142828d9f157e154c59d8b489b3f2b9c03c8abe995316042bf84a905b6158c17385531c4e13346548d9f156e0f541de83b9182e15a42b58e4f1a3a322460f8abe9a3b0b6c1738b61179a154c2b184cd1c4e2b44660805b13d1367e2bf85630b02132c2548d9f0a0e14242b58e2915a2308401a82470abd2a6e6188d54984313347138ad1182200d42af8319157d367e2bf85530ac6160426684c90996389c2548c891846307c21d8d9f184229d46524d9f8ac6367c505803b1a4635d468a8e2917060ab42b54ca986ce15da715c3471602304468a80ab1aa1393672683670aed282e0cb8a0a93db27b42b44a0b8326367c54b8a829abf357c5058e2a9aa315ac2848d5094c7141c5424b338ace13341888b329c9b0b9c16d8563030615fc7268a630ace13346928acb04e2157c0138bc0985b30b42b14a638afe154c16d856305ce0b942b981830286069c7268e4714c609c426683971a2a32a45df8371144e15ac2b48b511ba630d455d8d329953298c726857f099a0b6c2b185731c8e09c41cb8d1505ce0b940c18143034e172c2c0855319522adc1ea83bd077227a46e9856b153600ec68e8c351c962aec0138299157e34bc62a8bab094e28345758ae915820faa531c2db0ac615cc2bf82e705ca060c0a181a70b9616042a98e4d14c632a455b83bd0772305c2b58dd3186a2aec55f84a10aed32a62e585810afe2b8c1098e1b0aee2cec6548483176a2a247298505199d32a62bf8df3188213245a28b7b8a562f6a531c2db0ac615cc723857f05ce0b940c18143034e172c2c08e4d05ae0b8c2a98a6316f632a472a8e57159600ec11889e907aa386c2bb8cd3091212c419a8a93064234bc11d8bd89953298c16d85630ae615fc17382e50306050c0d385cb0b02154c7268ca907aa27a401d8be10aed32a6531857f0b9616042a985630286060c57181051c3615dc5468abf1ad62f842b58abb067a02ec61a8c751876374c5b08ca89caf298c530857f05ce0b6c2b182e50ae6060c0a181a70b9616042a98e55007627a408583d5191a395c68a80bf14ca301c2b585091c3129965328a610ad2137c6e68c129caf0b9417382db0ac615cc2bf85530306050c0d385cb0b02298c72a803b13d2386c0828a611c9a30447138d07168a) (ReplayFast.packedGroup 6 0x15d42bb84a1168a132451885630306154c2bb8487198632446cf84a11b4207846c54a5b960228ec2bf85530ac6294c2888a5b1abe35146bd84cd146231646e0855e98af154c2bb848707fa330a518c5630b022ffc2118553030630b4105855f046629545e0857717d2121c5188c571aa60f341e78d851b162bb252acabb157d357e25085769603158c2bf85530ace13345808a531a8a12a42ba81831abd2c062bf8567099a154c5748c190aea37b46af4c2f9c9616042bf8c2f1601357e2b38b33099a357c2af4c2f86ce15da62cc575048e3162580c553041a2b8a724ce4b1c9216042bf855316020d9c2bb4b01841a2b8a724ce4b0b0239342bf8e49099a0c0c5808a5317f215da580c57f099a108c2a98b451bb2082c57e4e499c9215fc2a98b0114a62fe42bb4b018afe2d1425085769c930f4c2bf85531c9616047268d7b099239242b583b51602082c2b485670afe14442118c2f184629546e58d8b16b130be250857696032c046084e4985ce0b6c2b3857f1c96154c72684231c9214345748575185a157c1198319185e121c2bb4c2f9af6301c2b48581171a315e5658c730732082c6a94e498ace158c2bf8d7b0aa6108c72480ab0ad2315c2af807f1a3d31c64828cdc98af132418283191512138c62b8b8c95d32ba42bf4c2d8ac6060c6164c578b0200d42af830517e2082c6a94e4996023042725ce4d05b60b9c2bf8e4b0ad639246bd84cb0992133462b8c71185e141c6a683bd172135362b384230aa62c04603856909be35345f88a8915ae304468a8c1314ee082c6264c2f8ac615fc26685671af6154c24c85051912308c21d8a4f0aea30b42af8319180e15a41de8c2f1b1215da638c2db0ac6159c2118e291c9e15a45808d75077a137c6188c71006a2b646394c579c9615ac16d85630afe39242668567099635ec726842305ce0b5c171855318ae2a9424c8505184628f47148d75159600ec01a855f0466366c6398575186215a46838c0717e601dc6668d69140e39146058a7f19062ec40e98c4a947b154c16d85630a0a12646448aa5099a132c6bd8a3d09322afc1b38576947b0b6c17385670ac610ec2ba8c2d0abe08cc51e842305ae0b8c55d823b1bfe30d4565803b18e631442b480ab180e320c03b8ccd181607645d84c578afe154c62b8507184215d4574c4a90876308a610c57f18ae3934725856b05b6392417282e705ae0b8c610857f0aa6158c21184c9099a141c0c18567185a157c11d8abb17822ba4565823318e600ec4ec84cb147a31442b48c83153e2d345e78b5106ce15da54fc57f0ac613342b3818315762f0454f803b0aa635246a98cc3167a15dc64881a706ce084c4f44c518aa631444e64ae98ace305c68a80ab0ad2137c6288c1315d22a24193858508ae150c5ec857695d30cac53b858508ae30ba610c4cd0ace0b6c1738563030630b426484230aa6308460b8d15015627b42b48ae909be304c5128bf115122b5c53b820b14ad308616d8563184215da62bce4d1c9615ac16d85630afe39242668567099635ec17382d705c638a46ba80350abe08cc6cd85751a0e15dc610c4cd0ace0d9c2508c209a0f15fc26685670ac635ec2658e291aea00d42af8acb084608cc63980330076154c55d823b1c062a745428279139b15dc1b384a117b22fa26cdc0350abe091c6cd4d49890e15da724ce4906ce15da5a0c56909be2d044f64e499c9239342bf8553168a108c6a485030a562fa26a4c4870aed39262bf84a10aed357e2b18c5b004e2f02725c57f0aa614247258b45094215da725ce4d05b6392c1b3857694eb29d45ad8b5909ba357a725c57f0772154c5718e1b0afe154c2b184cd099235ec6e0855f1c960c147244e4b899235ac59d8b589c9b15fc16d82e71c9a109c2b9816f02ca05ac72585811a9227342ba8d07099a159c2648d7b18ae15ac1dc8a6d16b2354468a8ca906ce15da536c5810aa6136c6a98a6d1775315e2c085751af613342b384cb05ce0b6c2a9856318ae30dc54f8e291c7632a62b38ca9182138ee1b385769a0f158c2bf85531c5a35145a28afd16ba2f4c6838d1d1c7610ec2208b610a0a137c2b58dbd150a15a46078cb7186a02ac55d8d3f1b7616542af8dab062e0c147294dab8abe31146b48cd101522a845338c0b1b5634b265bccb70acd27366a48e4b0b0215cc726816b02ca05bc21382db0ac60b9c0c189cd1c760d9c2bb49cd85b6352472585731c9a05ac0b2816f084e0b9c2bf89cd06ce15da561c047158527362b184cd0ace391c26484cb1af6060c2c08553139a2a0c6508ae3144629cc0558d150ad635446c58b5894e7159c2b1818318220c6455f8abb186a15ac6c58da09943159c1dc83bd0ad615a461a8e4f1941288e54f85810ad22b5c26f8c3113da35545118a731b7e2a2271dc57f0aa62d145ae8d0716c2137c2b485630ad6303c5a88bcd1b7602e40558e3a9723393c2b44d498afe12842bb4e4b8afe392c25085769c9739340cf82db05ce3934213857302de05940b58e4b0afe154c6a48b9115762dd42648d671b162d625bac3670aed2e4616d82e505ce3934213857302de05940b58e4b1a9222d45c883670aed2e462bf84c902de154c5c88d8b1b412e460b2857f099a159c61a87f1099235ec5c886cf0b7a23fc0b7899702d6254c2a98b2513462c04106886316ea)))) (q (q (q (ReplayFast.packedGroup 6 0x6144e28d2313d6273c0d3814102922fdc5708c8d13ce2b146dd8ae50ad529262be8561084232f41b7848917b629242b18185042208246918ae30b0227ac29a8bd1034d29261b7856104222de25e8cbd114912d462bb8d6d16a215a25c0c5771ada15a45c08b5196a215ac1dd856506ce08445714b5196a20d9c2b24b81837a15f42bb8b27161e15cc6b6856903ee030c06281c717022f3c5a68bdf17b6343c622847f18162a945448d330136337c00b855f04e232fc5df839718ea28ac6978c9b0aca2aec5a589f09a6735b42b481c718162a940de857d0aee11fc0fb80c3018e2b146c781ff04222b945bc856b18ea2f04054856515762d246994d6d8aee35b42b981bd164e2c3c2b04d6d837a03140e38b271ada15dc4e58561165615f45fa8daf14fa08242c04daf8906107c14984f5042208242c083bd16de2b1425d8c8d14ae3834542837307492fd62be8bdb09be08242c049cb8aee15f42448bdb09be08242c04d6d842235b41de82090b012cde6bd8b3693d727ac4f189ca9b1f291c5628d8e9b1b36345fa8dae966f2cdc04d4a7d8afa137c2a68b5c97ff03f45ff85690796160251bcb7f030606142ba8a370afd300e2b0842318052fd60818a470a9a2fd46c6856b079603f42b44b4b96fe06145a58a7d0ac138367068c6a956f04045628ab715c5363652381031ad9375610585809b33373404f4cdf846a08dc2af80170ae52f766e981a693e7092c6984dc385b60f7a545c57f09422d124e3c581138e2a2c6e149f18aea27c44f98bdc9ab316045ad85f31ab12ece6928bb316be15fa5bfcb7f19be158a4f0c9e11b312e562b08c311a3138365528dcc95230d9c2bb4c2d97ae2f3a4fdc9fb17cd389e7138c2d05b61582585ce0f16162af457f8b0716221da44fb879b162e1f9c5478b9919ee1df43cb8b1b0fc6200c5ce8ce719c6225c3b187790f262c643ef87ff173633a45578895115a33945488b0515f2335464c87fb1a0633f455588931152230c6798e0d15062e546ea8aa91afe3634708c8b51c2222ca616cc2d0afa084c2b64ba3839e05a469a4e278aee30b42be8e271746084c2b64ba386ce1592713c5771c4e0e2c6168ba31bea15d42b18a55148e2eb40c18bc0975b15d42b181830ac203042ba8a550afa083c2bf8bad042615b26b7c57f0872141c6114bad8aee291c2be855505ca084c10585c715c6160455b83b9077a15ac2b48cb1039e374c69a81a7188a2f4465c4df5985a15f4107857f09421592658c563186a32c40c480331be92e8e616838b1c4e2e8c26a8bac9bdb15ac0bf8c89181e2d845e64bad948e15f41078213041616042bb8565093e15b42aa836715c62adc1dc8c17175a37b45b08bcd157e092c60f805b0ac537b66118ded183e2afa5d6cbad175635bc6b585630abe37dc5b08c889bef15ac0698c7500fa01cc6fb4ba3985a15f4107857e948f291c2b04a598b0215a44f684df14b22d6a55cc1e703de2ae2616c577185a15b45d183670ac92e8e616856d174634ec01a8c790ac534ee69d85730ac22e8c266857f149a30b42b68ae50ad62e145718ab716ee160460b85770b920e2c5238d9d05b62f342b18c2b007627a40d381431b5215d269dc55f174613342bf8c2d0ada2b942b58b8515c62adc5bb8581182e2dbc2b48577071a121c2b08d9d05b6108c1198bcd0ac63894639804b007634ea5d1c4cd0afe30b42b685770b920e2c2b084cd0afe291c6ce82db16d62e8c5e04a4d985a15b4172856096ef1334104857e970b15345c24ac5958a159270ac2431c29362e25d8a569adf35bc2b24c2d899a08442bf4ca58ac210741428d1894eb29d42b549f793ee1e0a717c9f70f012af655e8e2e98b70c642af807f062a159a66fcded031e15fa523c2e7148e15b26d4cda90ac9380e7018562996b178465a4e219c4215fa70ace150ac536de1de8db69b4336842b24c5398a615da51fca3f0ac529f653e85629a3b34742be4ba7974e15b2563cac70afd364e2a58d9295eb2bd42b24bab975615926bdcd7b19bd377e5628dde95e72bcc2af4c81990231d262bc49f1a8933fe45c88bb19fe22d24ebce0f13ae15d253ec2db04d634c2617cb5f03fa2d845a24b5f9c4e2d7a599c56d05ca2cb2725c7d51a2a1f5a6facdf50ac539362bf855305b6158c72684231c9616047248567166613342af8c2f168e29f462b8c5b1692082c57e4c5785b60b9c2a98567099a158c599855f185e38b45e0802718ae15d253ecc2f14fa32941b38576994b154c5f44c2f894215da724c57f1c9212842bb4e499c9616047248c2f06ce15da617c57f0aa608345714cff9166384467f4e499c92392c72682e505b60b9c16b83d3185d2fc62b48c311a9530be2bf8c2f17e2132426585810846158c2a9857718ae2fa42438575030632946168acb006a157c1058233060a354c6c58b7718e629f46188a4d18462bb42268d8309d932962a98abb194a082c6c54c2d8ac615fc62b857503062f025f8c57f0aa62d142a985631c5a2fc4616855f0bb2359a616cc2d15d615d25f8c5530b02108c50d8a8117e2082c5e94c2f8ac615fc617856b18ae15d40c18a55186a2a745184c2f8afe154c61784c9168a0ea46b54c2f8b0215fc10584230aa6362c6d04e499c961604726842305b60b9c16b82e50afe154c51d8e49185e0f4c5808a5b15d2) (ReplayFast.packedGroup 6 0x2c3c45a81c91596291c14a82e51b76331457e89531c0a120c6d68c5e94fb16042be8d1d0ad229f426f83bd052a29045ed89ff1b16358a543cc05020a358a5f6cbed150d37565888560953b15642be8a9d0afe151c6ea4a9d8ab2083c2be4b11962209c42af8a9d0aea009c1358acb1c652c46565826b153a15d4138855f004e2c4455b857d0aee2e9c2b24bc5961e15cc2ba802703062f12640cc810ad52c465238b109c6701a47194b1183062f025e4cbc90ad934e669c856c9833141c60c4ab784262ada6f4cde90ad92f2e5e58576956f083c55b4de985ca2ea2597c56d0a9e2cbc5e04bd78d6e2f5c35c4b878ada15245c34ab78ada15fc138855f153a15d4013826b1596060c5e085650aee15545974a9d953a15da4ebcaad117e275c46c8a9518292b0e36e8ac3156e37a2574c57f0a0e2ba269cc3631afd2b0e36f8ac30db935fe2b6857f0aa639345964d018ee21e4c58c8b210ff233bc6808ce919fa2abc5558cf9162635fa716c57f16fe38b42fc8d3899ff1adc14486b896ab2d5419a4d8b9b162a124ebc9d719fd2c265848b1097d72fac5848b93161533765f58cdc9b032fac6c04c9797262c244eb8c9698df2c246374b0596122c12553c9d7154d2ab64eb8aac9a0b2fac6824cf793ae33da64ccb931931323e6478b9315ed2a3e5c98c8f151d2c865c987de9627275c4494d4197d6240a4fbc9f70f352af655e876894df27dc3ce4a8197261f8a5b3cb930fcd33e64eb88949adb275c44b4c4997d624125b9cbeb120d369655e87669797260c4e34b2f80d215b41b38b2e956f1b7c5c78ab6979339345d34a63841e15fa54eca9d04222a745318bc9041216042a78bcb165d2f2610485810a9e083c2be818504e2157c1358acb1782348c55d8bc90aca316c1898303070e128c1b38c531c5e2c3c5728b6f1676324462285730ad615a400b8c2b1b4a2dca54eca6304ee099c2bf8555153a3124109820d087615f46b68580953b298c2bf849f0aaa09c42af826b04ee099c5658a9d16fe10ec5428cf9148e0a541458df917822f242b2831306060e1c1b38e4d15162b8c5b3857d1502082c5a485811be629c453785331a8133e62aa8b2d06ce159254ec57f0aaa09ac138855f04ee099c5658c231a8a0e1c2668bc90afa082c2c085070a122a142b58a9d19f2291c5898bc099f315545e58b2c94c709dc133856d14c60844109820d0afe15f42c08e35087635b62668d1d1509298e2b6827704ce31261088213041a15fc2be8581093e38d42668c491a3a298a6bfc8ad19ca35fa708c317060a2a226bfcbeb115a22a446188d719e22a5466e8d7f120a38446b64ae1981633825f6c573116a2fb462f4ce199c22b8260acbeb1829336666c8cf8982b235460a4bcd8ad601145e64cb19576091c658857498bf2af464789f71726275c5f5879b162e1f9c4008a8f19d633dc3b887690efa1e5c58d87e30ffa33b46738ce3112e35f458687790f262c643ef87f919de33a45578895115a23046808cfd1556224c45488bd11b22a5462f88a31c1622e45904d01972634026bdcd7b0ac9317e55e89f7191e2fac4eb8b9315ee1e6c58b87e7100233ac67b8aef0ee21da43be879716361f8c3fe8ced19ce338c44b88ab118233cc58687790f262c643ef87f919de33a45578895114e22f446c8cf119ba241466b88d51172228c4498aab19fa34066818d01101232646648af919a938be6208a1b1769323e4fb87a3191d27de55e89f70ece38bc66485689c5f2af44fb87671c5e317c3b84b939726392c2b349d793ae15cc7078c3d0ae9346e18984d11a4934362be85510992343255ecabd16131c8c523872095ff2bfc5838b090dee2e3c6844c3d987a346c2af4ab7855e15aa638c7a3163528e65658a389643234c4678b23164231c250fcc451be527ce2b1844513e528a65148a1f1ad5286e55f8a1b1acd2fae4808c9111fd2a6e0548c74967f33440538b3e947309ac5c54a3b8ad2139451d8a39153536466c8857693df27bc5f54d7b94d617646d04a6b9ace2afc5358b5898b7316c2b24d6d9146335c45f88d29af30ee45e34b5f96be35e2569c57f1c7e2b4a593cb27042215b25b9c4870ae62d241888aa50abe302c00b8b72970303c469b4cbb8a9632ea593c1bd0afa2e140de857d164e2e045e98d6d091215da6b6cb27037a15f45c08bd31ada15cc24385769adb35b42b481c701862c9c0de8b8116ba2d346bd8ab715c2302c5528097158a363457e81f7018a031c6c78a61166e15945a48b7d15763854125855f193e345a59bcb27037a031c5c08d7b018635b45ae8b4d156e2b842b481c718162a946c78a61158a2bf40fb8b3715762df464a8564966f363406381ff1781363e5b885769af706f42be8b2717022bf46bd8bd31ada15a406280c7038e026c0508c0b154a363c2b98b37002e15842af8cdf04e20b6c65f83970ac6300455d8c551a5e299c6f54d8f837a15f45c08b2717a6121c2bb4d8d964e06f42be8b8116ba2d346bd8d6d0ad2030c06281c9148e36346c78bcf16a22cdc04d85730ac2300c66f827717ae2ff25a8cb27037a15f45c08bd3091215da5c0c5771ada06f406180c50392031c593856117022d445248a47138a043459649c586ce1592524c57d0ac210845878573197a29244e289eb06ce15924f5c2db04222cb24e2c5690ac6)) (q (ReplayFast.packedGroup 6 0x2d840248043181e31d44ed80a517722ca400a801b13a2160a6cecc91184630a41f78a33149e10042268d8308052dbe1078d7f96da15f2534c57d084629a25b6cb870ada15845b68af10aca2b8c5968d7f16622dbc60283b9182e36742b58c7516762ae462d8b2715ce00d42af8af5062e3342593cc5b164e0c4460e80d2957306142b485651ad62afc66880a915722a845704b6d8ada15845788b870aca37542b38b6d165a2b8c5998d7f16622de468d8569180a0ee42b581850aee2cec6ce8bcd06060c445f48c53176a157c2b98c9118ba005c6008595006e34ac6078c2b174a069a600c5730ad606142b28c011a462aec6158d67034e311c5dc8cd113be04644e44bcd8ad615946048d6b166b334463a4be98aee2ed45f44af18aca2bc459a84a10aed2cd6107857e975315b41728ba895e3159457884a10aed2bc62b28b870ac22bc42b6857d0afe2cd45718b3316622cb45b78c050772305c6ce8bcd030a2da42bb8b5f0392128c5878a830aea15cc0b281431ba6069a578c57f0ada15842be8b350aca37542b38b2d030a15dc6ce84a315e22dac5e2855e96db2db42b64ab995760aec61a4a83980a2a0c55c8cc695eb15946b385d91ad5365e1418d96970f16041058b8695e315fc2b685650ace2b8c1888d1b180a34945788af516be15d40c58b69166a06dc0da8d6b074e15ac59f8c80970f15f42c08565041235fc2b04dd59baa084c5c34b578a0a12ac6134ac38ace34dc59c8b031a2a27b25c3cb87158615941b28576970f2e1c2b08ac30afa2d5c54e8565192615a426f8dfb052e15dc24484a11a1a32d463384ab16a937ee2be8b57192615a45618a9d15ae12242bb4c938aca2e1c2be8b57153a158458885671baa2b0c5658c930abe37ec20e89d30422141c2bb8a8d0ad602ac5688a8a9bf72b0c2b08dd51622159c5c3857d16ae2a745658dfb0ad602ac5738ad116ba2d3426f809515bd37ee56185611622159c5c38b57153a37ec2bb4c938ac22c442b38acb192615ac055807515cd324e2be8b57153a37545618211151937ee2b2857d091212846a98bd309b62d7c2648dfb1b412e1e6ea82110afd2d5e6ea820d0b013756561856d1baa0dbc2bb4dd59baa2a742b68b570ad20ef45714b57958615846ea8b571622159c54e8acb170e2ce42e98b5f192615dc6fcc57f0ada15942508bf916622afc5bf8df8970f02ac2b58b8714c52d5e2b08ac30afa2d5c69c856496af2d5c6ea8a9d158615842b68b11159608042bb836f19892d5e2bb85611622159c2bf857d1baa2a74561856d15960dbc2448b57150e358c5c48c1715ce15b41b78ae5012a384a5abca9d0ada0a545728b569bab16041058581158615842be82091a72159271ac5051845271e5b081fb16892a7654e8576951b15dc2b2857f09420d9465a8c67151a3882591ce1b184533c66788b231c16234a561cac30ada0844561856d0426271c2bb4d7b89922cec6bd49c7938e15f42b28561158615b42bf8e3f1c6a37542b38acb041a01a40d0858114a62d7c5688b8d0992370462d855f04d237fc6918bc10ad6038c6ef8d36938f1e8c2be85650ac22b0c2b6857f1c7e38d45928997134637542b388650fe2323c3b88acb12a608342c08983138e294c5af8a45171a13246e08c5b00e201dc2af8e3104d209944fb86f915f62c5c5b388011bfe15ac4198b8f191633ac6c38569101233dc5838c631c922e745848da50ec6339c3be877919c61e5c63887931ada2a0458c87fd16422e6c3fc8ce91a062abc67e8cf9155622b45898ce51152230c4eb8aa916c6326466a8af9160a1b3c6844dff8b0215b4034857f0a122b3c6448dff178235a46ef833f067234dc5818ca294a715b4034857f1c7e15f42b38acb168a35146f18a3714a6141452182bf0ad62f045e485691656137c4e98a85161e34345ed855f140615cc622807517e2005c6cc4bc98ada159c05580f115ce34dc62d8dde95872b0c107857f0aca2f242c08ac314fa375456582130aee0d9c2508ae3077215ac53e8567180a0ef460b856915ce35d462d80771c2e30bc6b58a9b9536302a5e4c20b158539263ad8e0d0eb129f654e857695872b2c6ea8ac30afe29f42b3857d0aa615842b28e491792160468e8b5f191615ac6bc85769a3b16042be8567159615fc2a98d1d14ae15ac0558ae700ea157c4e98507151615da52bc57f1c7e378a5e4c57d0ac22b0c2b2820d179215da6f3c0a91bcd29f62bb8a7d06ce159253ec5610afa15a4561857f0aa629f41de83df1c9a159253ec57d158615dc2b08581041a2f242b24ac3958615da662c567198a35d2572c56715962d7c6ba8cc5982e2b8a5c2c56b0a12132470e4ac38afa2b0c2b98487041216046ea8567170a2b2c2b08423198a2e7c6ba8569015615ac5728564958708242c082110afa2e146ea85670ac22b0c68a8c1714fa02ac2b5856515cb0d9c5724a7d8afa16042b48a7d13da137c522828b051e30c46a98a570976358a561c57d1baa159c2b082090b02260c1088863030a2e1459289970fe22b2c6ba8b5f0402071c0e481f7161e269445a89c714fa2b9c03a855f0aca1e8c134826504e60d9c37c8ac315f62f5c6c38b0716122b942b588330d9e34245828dbb150e358c66383bd02ca381467080910126302c71c8c5f12a606946068d5d13ca2f3a6ddc57d16be) (ReplayFast.packedGroup 6 0x15ac05580f1197232442bb85651b4238bc6ed8be5196232245ee4e318aee2a742b08e310ad22b5c616856b171e20cc5c38b351346265c5928a690ae622d46f08953041a2f2c6b78d87153a15fc2b284a10ac2132c264856909be11fc2668b5f1b82157c57a8b9918460af437c8b071612318c3678d09191d2e662838505151228645138bf0991f15fc26687f1191e20245cc87a30aca132423f8dad13ee2c5c5b38801173a339c55385611c9a21946718d6d1afa12243b88abd0efa1e5c58d8a810ffa2e6c6748aaf19f222b44608cf309422e1c5af8dc10abe2ad457a856909962a746ea851b057a1be45828b0d0ef21e4c58c8b210ff2340c67e8aab162622a445e88d918e630c413d8ae914a22bec6c04c73841a15a454e8c73045e08b461284b918ca309c50783c918d130966128bef194e289c6a74d6f8afe13345af8dc10abe11fc2b484cb170e08342bf85650942158454e8dd5156a15fc6948d19172a08bc116827f0a0e2f646118a4f184d378659a857f099a1fc46478c2d106638c44048b990f4615942648a9d0ac215a456b847f1b5a27dc58b8b6710022e746738aa7170e2d7c2448dc10ee229a445a8c630ad62e3c6c389a3132e2c946f08d6f05ca0b7443286f919c62c1c6b68b091afa2af43be879716362a043fe8b9b19d22abc67c88ad118233cc106846117962fbc5798e0718861d8c582877915f21e4c66a8b1919322c843fd8b631a0633ec5548cf5162622a455688bd1172236467888d514be2dcc6248d051c46350466c86cf192d35be7188b350afe1594250856909962a746ea8d6f172938c62bb8b350afe13345c38b5f185a15ac60385670ac215940558e4f15a2165c2af8071099201dc71884a1099633045eb86cf15fe2c2455e8b8f1a1200cc07888330fe2323c4d189970f462a745928abf17562aec121857511c21be45828b0d1c861dfc3cc8a6f163a2c6c5b38a8110021ff46758ced19ce2a9c6f38d6b17ca08144a9879300d232246e78d9116322f2c7018b210ff233bc6748ab11ada275472688651a6e02640478d0119c237c45348bec93ab30b459a857f099a15842658b870ace2d7c2b580ab1982275454e8ad1006601a40788dd51c4a34a456d8d531a2215cc6228c39195935ae5c38b350afe13342b38c2d0ad62d7c60385650942393c2648a9d1bce2f94611845f040a30b42b58be5166a15fc2b284a1153a35bc5c384cd0ace02ac5688b5f180e165c2af8e4f157e08ec11f8d6b198203c426484cb0ac237546cb8e251459379e6b5856b015603c46d08de718e928b62b58565153a37545168d59185212b45da8bd919a228a45138a171426350c7008d72945b114c2288585145a28ba712c4f11c4a3462616cb87166a15fc26684cb16be15842b28a9d0a1230b420e806909e6386c591820d0aee37042af8d7b158a0d9c69b8b0316b630fc5278e21095a2a1419c8381170a0ecc0788a58985b15dc6168b350afe14245c38acf0ad22e7c1e284bb18c92b3e2b28c2d170e2cd42bf84cd0ace2d7c6e0855f153a12845678b7f06d60d9c56285090992132c2b08dd51c1608340348d37160603c47158a75149e2a5415e8a1105d20bac6c1844d183e35a45d0833919452a560788b030aca128428484c90996365c54a8bbd09ba136c68c8a851412387254ac4ab095a374454a8a1517b1382e2b28c2d166a15fc54e84a1159e0d9c56285090992132c5c38565153a0834034845d1c15365e1168d971a4d382e69b8b0301e229d2616c577166a15fc2668b5f0aca2a742508d7b1b82157a59ac211170d310e3678c42952b2a542b24e4798b62e1c2b285d90abe391c00b8575183e041c04d4da19b4215ac07880ab0aca35ac6d08b34952b2d3c54a4e25953a2e7c7128c2d0ad12a5611d8d689b03232c6c04e0d813632340d58e0c970f159454e856d170e0d9c2bb4cf399e62a5470588d6970f15b45c38af10ac235fc5b6899916de083c2bf8ae3077215ac5c78d8716ca2de437c8b071612159457189a3164a15dc5d489530b8e082c6298bca96cb0ee42b583bd0ad2316c2b38b65180e00d42af8c0515e9314e55e85770ada0ee441983bd101615a42bf8c5b10c61e8c2b2830306160c4418987710abe314c6f98be9143e33243be8ad5192215cc45a876314de15d446f80170ef22c5c5dc809f0f322d9c08c811b0102302c58d8a8f1c622a945408b990f262d244018cf7163229c45ce8b21113a339c3ff8aef19c62e6c6b68ce911562abc4608cf919e6229c45e88d919e2282c60a8cdd117231244518cd71626234c55588cb19fa0fb46818dfd0fde1fe2505c57f128a251c2998a0b09ae2a2a602c3bd0ad2305c1dc856b180a076c0e08c2f153636da5b7c56d170e15842b28b6f0afe2b8c1dc856b18120ef42b48d7f182e2bc455f8abb180a15dc5b68de916622de42e38e2d167200d42af8bab196215d40e78ce11ba6060c5e781a71a5600fc0a2813f00922fda59ccb3916be37e2716c56d16622cb41dc856b077a15a455f8abb0aee389c6fc8b451c5a031c2988c3518ba073c69a4c098ada2e1c2b0856516de15fc57183b90ad60ef42b48af1157e2aec6028d6b0aee2db46bf8dd50ace30245d48bb3165a2cc45bc8d2518fe0b8c26b84d5144e171c1058bb518a62fa462e8c910ae634d45d18b4d1bda2cbc0d38d9d1a56))) (q (q (ReplayFast.packedGroup 6 0x159468c821116f127e64fc85849a332e1c2b14c1b8aca083460d4cb39b66147428d84cd170e158c21e8565183615842b384cb0bea32cc68c80751bb6157c6ea8269048632945ca8bd51b72368c51f8cbd09e6327459a8c8517fe379268cc561099a2e1c2b18db31966147428d843d0aca159c26484cb0bea2d7c68c8cbd0846107427985731c822a145ea8d11193a301c6088d1517e20cc47064c9d8ac615ac64e837b163e2f9c6a18b8306920d2c19b82411b6227d41e18a35175d34662b08b870ac632cc21e8c1b1a32084c6434db38aca306c2b08db3099a159c5c384c9099617d45af8db50abe01d46eb8e351a52137c6f78c07162230446ab8d31194a34540598abb15aa084c6a94ad589be15d465e842315aa15cc2cd814313de15dc0c084a1184629745028e0d17e134a660d820d0b0138d626685670aca2e1c2b08db50abe01d45af84f71c6a34a45658b8a9baf13342b38565170e15846da855f00ea306c2fa8b5f0ad2301c6f7820d0b0137be2b58509183608446f78c2296f32de42b649dd8ad615944ee8dd7187d27762b58565176a12ac19c89dd1ba20adc6b44db38ac213345c38563088a36cc2af856700ea2d7c2b28a3913e52c465888b870ac62b2c1348e089b4715846528da2983715b460d8ba70aed2de66ea8b7893df15cc2ba811515aa27bc5cb4cc984223322587c211199333244328551170e158c1068581161e16c41098bd316ba122426f856915a6254c405877117c6120c71e84dd178615cc4d1899717962dc46c98c1918ae23842ba86f70aca1e8c2508de31b5a37745a28d45106634dc2b0852d150a2b146ca8cff128e2a5c7088a2902d6059458a86cf17d533265878551170e158c106858104262f8c5b88b5d0aca12846648bf91516286c29782b9178d2b4e5698564961f084c65e8561083e36562d88551041a16046ca8be3170e158c62b85750aca12846f18b450ad62c3c2af8e11158a33245c085691a6e137c5818d0d1ca52c3e2508551161e370c5bd8ac5170215a456a8c4519752dee56a8c4516f631726e1cdd51b8614c462e8ad49c2315941218e11157d2fee10685510b022fec2b58b531656313c2d8821104262b745a38bdb0a5631045628d3695bb2cac2a88211168e084c627858115ba14ac6208cc90ac9313e23f84830aa22e1c2b185811656313c54484870ae612246928b110ac134966228d250aca2d241cb8a2719b630b42af8075002e026a692cd25143a351a627c21117c52cae250856497f716041088bfb094215925abcb570b01321e5c3856304c615f4720841d190d2c461358b110ac52e065c0856c966b15b40788de58b6234da616c565048638446b44e359a223114199809a9bb315fc6ec8e35151137561b3857699930d9c2bb4c1b8ac22e1c60d4ddd953a08442bf8def1bb9351626584431a89306621e8c18997334546084e4184c639024fdc5650ac22e1c2b182db15212ebe5d789fb0b092a461098a9d15222cb24fdc9fb06ad28d66228c5d146a32e26d9c563048a36ca71ece3d199215a2659c443196536e66dc85609b2b36542be4db99a3217745ea4b258a8e15da545c55515152f2e5e58b249acb15dc5448bb51ac92c9654e8b2494d729ac2b24c578afe111462b4a3b947636e2729c5070a0a394a5c3cb871baa084c2be4dd5970e084c2bb8dd50ad230b454e8de5166a15fc2b284a1170e15846ea8569185a2a7410680690b02378c26f856b16ba2f6c686841f16562b141b384bb1a6e313c58185071b8e394e6188b4115112cae2b28a9d185a2cd42bf84a1170e08342c08dd50ac215a426f8d0d16ba107c59585690afe15945a28e530a0e286470f8a849bab15dc5c38b35153a1594616857f1baa38fc6ee8ac506ce01a469b4dd5970e08342b28a9d185a160459a857f170e15dc2508dd51bba2cec71885650ace346c5e64e318ac215dc54e8c2d161e15cc2c08565166a15fc2508b3b1c6231142418489170e159454e857f0aee12844e38a371ca6391c6d04e318afe15dc2508c4117b614ac5a24bcd8aca2a746f1857f138e394c1818bcc99ff1adc35c8cff04fa2a12723ce47143530b65c38c2d041a1602616cb87166a15fc4d189970ac21e8c2b28a9d164a30b42b588331c622b1466084210846107403484f312a615cc45a8e1b041a2f2c2bb836506ce219469b8b0301e215a46df8a4f0d9e318a527c57f0a0e308c5278caa98c715a46318aff161213342b38b5f1b822e3c3f884c9099630c45688a85168235544f6803300762a246e68a0d1b9e2a8c53c8c8d1566333444e8c6f1c72317a660ce31158a30b42b58b87166a15fc26585610aca2a74660856915ae01a42bb8367097611fc69b8c4f1386291a568c569099630c4266856716be2b447148ac2948f132454e8dd5148e34dc5818c4f1682292a523ca471a3133062bb8b87185a15ac2b280f11c622b141b380691a6d38c66168b350afe13342648561170e2a747188421197a108c03484f709e6386c1068b3b198215dc62085651be632e42b38b5f1c5e27f457a855f00ea347a57aca190ad22bd455a8a271a9609fc1408bd8998313342b284c90ace386c59d85730ad62d7c0558c0715a2330472785970066157c5ee80ab01e232e464885770aca36847178ddb17ca32c46448c3b034e35644f189e1077a03840478d3697bb) (ReplayFast.packedGroup 4 0x27ec2be8b790aae15da5bccb790ac1389e7138a9d0aca3754596857d099a08442bf4b2d9c4e2a742b282131bab15b46ea8b2c990b2b146ea8c850bc633246e285811a6e2c0c54e8c6d042215f426484cb1b7e2cd46578d0b13b936fe64285e3199237545628c6d0afa132c26482111b8a160469b856116062a742b48dbf161e15ac2848ac71476344c6324b0f9baa2b14636857d190a178c6648d370ac215a42668567099608446e2858116062d7c54e8b0f149e157c5688c310b2e32e44f64c85842215fa587c36106d62b1454e8cc916be34dc6e28b030ac203c42c08b0f0ad231b41088dbf0afa293c26684c90996137c6188c851aaa2d0465c8ca3176a2a246b28c5b0a36356c1968a331b6628445c349dd93ba3462563cac71a3138de71b8d189bb7376c68c4b87970e2eda6abcb871aad2a4621e8d1897f70b6468c4c1b85aa346260bc2b91a312c3e1348d18994b0adc68c4cb99972159a664c2130aee33242be4b799a3215946ea8b79194a159c5878ddb1c7e08442bf4b0f9a3215945bc8b0f042215fa587cd190aca15dc4fd857d05b637541ef8ca50ace2c3c5af8c11182e306c2c04b0f9a3215945bc89fb161e15f2652c5651a320b6c652857f17f61334548857c97f73464652856516f215dc5fd82130af92fee5fd857e994b)) (q (ReplayFast.packedGroup 3 0x376c6ea8b3b197230c45f889ed14320f246ec8a89164a2fbc60b8b5709ee359c5198e37169e27e2588cdf3153a2de45af8b1115922a442b48d370b02318426f857f099633242bb8b951b4613dc6598ac518822ed41bf8a1917e132ce2b48c611be62a745bc857f09962d7c5888ac915222e5427b8cb2959315fc564857699932cb42bf8cc9165a15fc2648c60952315fc5488a5d1845321664289fa999333244fd4d37841a27ea6e2c5b113f52cb610889fa9be708444fd4c6198c227ee4fd856c9aaf355c2bf4b25964a37ca6eac57f152215142838c229aaf13345bc4a5d94ba355a5bccb79199215fa5bcc56d13f7) (ReplayFast.packedGroup 2 0x2c445968d5718c12c462b3856118c22c4469b858096232c446f98a9d16f2389c5af857f199215dc6e285651c7e32146ed8b3b182232e46038b850ad617a46bb8a6b16b232946e54b118ad22c4460d8bfb1a6e160463084df1be62a745bc857f099637147138b5f199215dc2b28e3f190a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x110000000000000200010002000000001100120001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x110000000000000200010002000000001100120001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x110000000000000200010002000000001100120001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 44, 56, 60, 97, 112, 129, 184, 188] 0x110000000000000200010002000000001100120001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
