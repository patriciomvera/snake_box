import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xced96242)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe615429843) (leaf 0x13866927e)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1318b2)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x172ede2a0)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xe9dcc252)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x150e9a28c)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11be3026e)) (leaf 0x1c234466891)) (.fork (leaf 0x14224446889) (leaf 0x1ba36c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xdcdb2362)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x143856)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x10fe18268)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x18bf102ae)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf95eb25a)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x161ebc296)) (leaf 0x1ee3cc6b877))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13c8c8)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 55 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 12 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 20 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd5da4346)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13de74282)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x10a60d418)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x17e6f52a6)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xf15db256)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x15a6ad292)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x13a844)) (leaf 0x1e635c698c3)) (.fork (leaf 0x16e2644b893) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe35bf24e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x14968b288)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x114e22442)) (leaf 0x19a32c4684d)) (.fork (leaf 0x1922a444809) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xff5f73ec)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x168eca29a)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13365f27c)) (leaf 0x1b235c6a859)) (.fork (leaf 0x15629c51883) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 25 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 43 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xd259d338)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13ae6e4da)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x132834)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1776e75cc)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xeddd4254)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1488e0)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11fe38270)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x16625c49883) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xe05b924c)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xe619431823) (leaf 0x146685286)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x111e1c436)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x2bd)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xfc5f13e0)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x164ec2582)) (leaf 0x2023f4768dd))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x12f65727a)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(start h 6 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 21 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 51 5 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 36 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xd9dac248)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14167b284)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10d613266)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1857032aa)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf55e3258)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x15e6b5568)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x13b846)) (leaf 0x1ba3646a855)) (.fork (leaf 0x13225c4a889) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xe65c5388)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14ce9228a)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x117e2826c)) (leaf 0x1ba3344684d)) (.fork (leaf 0x13e2444788b) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1025fd3f8)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x16ced229c)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x13f8ce)) (leaf 0x1be36c6589b)) (.fork (leaf 0x16a2b452825) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xd0d9a244)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xba15429845) (leaf 0x139e6c280)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x106605262)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1518f2)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x12a824)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x15369f28e)) (leaf 0x1fe3bc758af))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11de34270)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1a228448889) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xce19431823) (leaf 0x145683286)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x110e1a432)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x20220438841) (leaf 0x2b5)) (leaf 0xd219c32863)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xfb5ef25c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14c868)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12d653278)) (leaf 0x1ee3646b897)) (.fork (leaf 0x17e27c4d897) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 27 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xd7da8248)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13f677282)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1338b6)) (leaf 0x388390660c818a30842044)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x181efc2a8)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x12c8a8)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x15d6b3294)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x125643484)) (leaf 0x1e636c69893)) (.fork (leaf 0x1ae27c4b893) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x128820)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14585a)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1368bc)) (leaf 0x1ba3346288d)) (.fork (leaf 0x15a2444688b) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x130830)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14e86c)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13466127c)) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2a4528a3) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 49 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xd45a1246)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13be704de)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10960b414)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x17aeee2a4)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12b826)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x157ea8290)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x121e3c272)) (leaf 0x1b635c698c3)) (.fork (leaf 0x16a2644a893) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x12789e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x148689288)) (leaf 0x1da3ac7186b))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x113e2026a)) (leaf 0x1d63346588b)) (.fork (leaf 0x15224444809) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xfe5f525e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x165ec4586)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13165b27a)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1c22844f891) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 28 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xdbdb024a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14267d284)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x10e615266)) (leaf 0x1101c7)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x1887092ac)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf75e725a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14b8e6)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12964b276)) (leaf 0x1ea3746a855)) (.fork (leaf 0x1b627c4d88b) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe7dc838e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1468dc)) (leaf 0x1da3ac5686d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1378be)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x12223c46889) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1035ff3fc)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x16fed829e)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x13766727e)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 26 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 20 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 54 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 38 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x122814)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x140850)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x105e04262)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x173ee02a0)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xeadce252)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1478de)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x138840)) (leaf 0x1a233448851)) (.fork (leaf 0x1a224446889) (leaf 0x1ee3cc6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xdd5b3364)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x144e82286)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x110619430)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x102a03) (leaf 0x18ff1862e)) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x12e8ac)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1626bd296)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x12c651278)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x17e2844f89b) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 27 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x124818)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13e675282)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x10ae0e41a)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1548f8)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xf25dd256)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x15b6af292)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x124e42274)) (leaf 0x1e635c69853)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xe3dc037e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xd219422825) (leaf 0x149e8c288)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x115623444)) (leaf 0x1ba3446688d)) (.fork (leaf 0x13623445883) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xffdf83ee)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1696cb29a)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x133e6027c)) (leaf 0x1b235c64859)) (.fork (leaf 0x1c629c51883) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 43 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x123816)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13b66f4dc)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x108e0a264)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1528f4)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xee5d53a8)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x156ea6290)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1398c2)) (leaf 0x1b635469853)) (.fork (leaf 0x1a62cc49883) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xe0dba24c)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x144858)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1358ba)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x63e)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xfcdf23e2)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1656c3584)) (leaf 0x2023fc7b8bf))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x13065927a)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14227c4c821) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 47 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(finish h)⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 36 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12589a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x141e7c284)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10de14266)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15687c)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12d82a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x15eeb656a)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x128649276)) (leaf 0x1ea3646a855)) (.fork (leaf 0x17627c4d893) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xe75c738c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14d693524)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x118e2a26c)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x15e27c4788b) (leaf 0x1ea3cc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x102dfe3fa)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x14f8ee)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x136e6627e)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 38 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xd1d9c244)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x13a66d4d8)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x107607262)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x176ee65ca)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xecdd2254)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1546a128e)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11ee36270)) (leaf 0x1ae35469893)) (.fork (leaf 0x340580a012223846010) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xdf5b736c)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x145e84286)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11161b434)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x2b9)) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xfbdf025c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1646c1298)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13d84a)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 27 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 21 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 51 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xd8daa248)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1428d4)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10ce12266)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1558fa)) (leaf 0xf61ac1d82b)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0xf45e1258)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15deb4566)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x126645274)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xe5dc4250)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14c69128a)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11762726c)) (leaf 0x1da3746688d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1da3ac568ab)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x101dfc260)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x16bed029c)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x134e6227c)) (leaf 0x1b23544c859)) (.fork (leaf 0x16a2b4528a3) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 29 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 23 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xd55a3246)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1418d2)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x109e0c416)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1538f6)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xf05d9256)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1498e2)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x122e3e272)) (leaf 0x1b635c69893)) (.fork (leaf 0x1aa2d44c895) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xe2dbe24e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x148e8a288)) (leaf 0x1d632c5586b))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11462126a)) (leaf 0x1d636c6588b)) (.fork (leaf 0x15226444809) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xfedf63ea)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1686c929a)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13e8cc)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1822844f821) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 28 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xdc5b124a)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x142e7e284)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x134838)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x15787e)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf85e925a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1616bb296)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x12a64d276)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1298a2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14fe9828c)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11ae2e26e)) (leaf 0x1e2344668c9)) (.fork (leaf 0x16224447889) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x103e003fe)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x150870)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x137e6827e)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e2bc538a3) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 12 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 20 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 38 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xcf597242)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1386694d0)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x105603262)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1736df2a0)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xea5cd252)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14785e)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x11c63126e)) (leaf 0x1e234466891)) (.fork (leaf 0x16224446889) (leaf 0x1be36c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xdd5b324a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x144681286)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x110619268)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x18c7112ae)) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12e82c)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x161ebc576)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x12be50278)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14227c4d897) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 55 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 42 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xd65a5348)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13de744e6)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x10ae0e264)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x154878)) (leaf 0xde19c17827)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf1ddc256)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x15aeae292)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x13a8c4)) (leaf 0x1e635c69893)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xe3dc024e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x14968b514)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11562326a)) (leaf 0x1da374688cd)) (.fork (leaf 0x11e23445883) (leaf 0x1be36c4f89b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xffdf825e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x168eca592)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13365f4bc)) (leaf 0x1c23646b859)) (.fork (leaf 0x16629c51883) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 43 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13b66f280)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1328b4)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x152874)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xee5d5254)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1566a5290)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x139842)) (leaf 0x1b635469893)) (.fork (leaf 0x16626c49883) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xe05b9370)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x146685508)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x13583a)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x2bf)) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xfcdf225c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1656c3298)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12fe5827a)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 47 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(start h 7 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 21 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 51 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 36 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x12581a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x14167b4f4)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10d613424)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x185703604)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xf5de4258)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x15eeb6294)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x13b8c6)) (leaf 0x1b235462855)) (.fork (leaf 0x1b22844c889) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe6dc638a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14d69328a)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11862926c)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15e27c4888f) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x102dfe260)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x14f86e)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x13666527e)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e2a4538a3) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 41 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 19 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 29 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 38 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xd159b244)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x13a66d280)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x106e06262)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x176ee62a2)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12a8a4)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x153ea028e)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e635270)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1a22c448889) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xdf5b724c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x145683504)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11161b268)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x2b7)) (leaf 0xea1cc32863)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xfb5ef3dc)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14c8e8)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x12de54278)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 27 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 21 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 35 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xd85a9248)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x142854)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10c611266)) (leaf 0x10f1c5)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x15587a)) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xf3de0258)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x15deb4294)) (leaf 0x1ea3cc5a875))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x125e44274)) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1288a0)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14be9028a)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x116e2626c)) (leaf 0x1ba3346284d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1308b0)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x14e8ec)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1346614c0)) (leaf 0x1b235464859)) (.fork (leaf 0x16a2a4528a3) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 26 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 44 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xd4da2246)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x141852)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x109e0c264)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x153876)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x12b8a6)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x149862)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x12263d272)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1aa2d44a893) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0xe25bd24e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x148689510)) (leaf 0x1d638c6586b))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x113e2043e)) (leaf 0x1d636c658c3)) (.fork (leaf 0x19224444809) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xfedf625e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14d86a)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13e84c)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14227c48821) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 14 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 43 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 28 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xdbdb035e)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14267d4f8)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x10e615428)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x188f0a2ac)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xf7de825a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x160eba296)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x129e4c276)) (leaf 0x1ba3544a855)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x129822)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14f69728c)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11a62d26e)) (leaf 0x1c2344668c9)) (.fork (leaf 0x14224447889) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x103e00260)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1706d929e)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1376674cc)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 12 4 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 20 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 54 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 38 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x122894)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1408d0)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x105e04406)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x151872)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xeb5cf252)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x152e9e28e)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1388c0)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x16228448889) (leaf 0x1de3ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12689c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x144e82502)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x110e1a268)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2b3)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0xfadee25c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1626bd578)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x12ce52278)) (leaf 0x1b235c63897)) (.fork (leaf 0x13e26c4b88f) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 27 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 1 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x124898)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13ee76282)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x133836)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1816fb2a8)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12c828)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x14a8e4)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x125643274)) (leaf 0x1e636c698c3)) (.fork (leaf 0x16e27c4b893) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xe45c124e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xea19422825) (leaf 0x149e8c516)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x13683c)) (leaf 0x1da374668c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x17e2dc578a7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1005f93f0)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1696cb594)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xbe13c25847) (leaf 0x133e604be)) (leaf 0x1f23646b859)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 43 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x123896)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13be70280)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10960b264)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x17a6ed2a4)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xeedd63aa)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1576a7290)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12163b272)) (leaf 0x1e635469893)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x12781e)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1448d8)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x11361f26a)) (leaf 0x1b63346588b)) (.fork (leaf 0x13224444809) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x12f82e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x165ec4298)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x130e5a27a)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1822844f891) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 28 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 51 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 36 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xdb5af24a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x141e7c4f6)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x10de14426)) (leaf 0x38c398670c818e30843046)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1568fc)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12d8aa)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14b866)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x128e4a276)) (leaf 0x1b23544a855)) (.fork (leaf 0x1b627c4d893) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe7dc8250)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14685c)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13783e)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15e27c4780f) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1035ff260)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x16f6d729e)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x136e664ca)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 41 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 26 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 38 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xd1d9c336)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13ae6e280)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10760740c)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1776e72a2)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xed5d3254)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x148860)) (leaf 0x1ee3cc71873))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f637270)) (leaf 0x1b6354698c3)) (.fork (leaf 0x13625449883) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xdfdb824c)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x145e84506)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x111e1c268)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x2bb)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xfbdf03de)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x164ec2298)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13d8ca)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 27 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(start h 5 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 21 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 51 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xd95ab248)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x140e7a284)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10ce12422)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x184f022aa)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0xf4de2258)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x15e6b5294)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x126e46274)) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ae27c4b817) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xe65c5250)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14c691520)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11762744c)) (leaf 0x1da3746684d)) (.fork (leaf 0x19a2b44680d) (leaf 0x1de3ac578ab)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1025fd260)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x16c6d129c)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x134e624c2)) (leaf 0x1ba36c6589b)) (.fork (leaf 0x16a2b4548a5) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 29 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 23 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd5da4246)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13d673282)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10a60d264)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x17def42a6)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xf0dda256)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x159eac292)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x12363f272)) (leaf 0x1b635c69853)) (.fork (leaf 0x1aa2d44a815) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe2dbe37a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x148e8a512)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x114e2226a)) (leaf 0x1d636c6584b)) (.fork (leaf 0x19226444809) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xff5f725e)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1686c9590)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x132e5e27c)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1c22844f821) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 40 3 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 48 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 43 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 52 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xdc5b1360)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x142e7e4fa)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1348b8)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x1578fe)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xf8dea25a)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1616bb574)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13c848)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1b62ec4d893) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xe95cb252)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15069928c)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11b62f26e)) (leaf 0x1a233464851)) (.fork (leaf 0x1a224447889) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x131832)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1508f0)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x137e684ce)) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 50 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16846104d0d8a6a1bd25f9cbf31849342e37284430ed61102684c26f0e7e09c2683c5d30f0a1732682c16f0dd5332666486f09a0705ac3754d018a1e13ba67fc5a7184133f62aa866299f730f419a4cf982ea1baa67bc30d0ded33d60e781cb183d33ce02c839f0de133c6379826b04e62e6c1428c22998b074c6624cef8b9630242e84ced8dd21afc2634ceb985612641f683e699d3030413a4ce78dee1264672c6a70d31338e23c847f198d33861ff845499bf30ac1f6842107cd337629885ca99b705d439b816e99b3174c3bc85d099af1a9433e86d299ab13fc280870299a718a43158c2099a3183c3098702999f0cc436586e8998f176c6634ccd8c0a17fc3814ccb8dea1ad4297864f0c81332665c85c1198f177c6124cc583a2307a661c45f0ed21162660c32d065e133265fc6b10d4e0c4265ec5890b1a308265dc6e9029a1c940a44cb98de216f460785c0996f1b8411b8055010d32d6370823700b2021a659c2030402307a658c1ef03ea308a657cb4516a931a6634899e995b31a44ce4cab98d2266a654cc691331329e634899698c331844594ca598c222c2651cc61115d328663088ac993f31844554c4f989e229264ecc4f1145326e62788a09933313c44f4c97989e2272629cc53110d325662988849927314c4414c9198a62202647cc5310fd3236628882e991731444164c8998a220aa643cc511051321662e880c98af315c3fe4c8398ae1fea62ccc590fdd313662c87ec98c71f7c6318c4d0fa1320663187cc98ff1b7c29b4c7d8db614a263dc6dd018931e636c80ac98ef1b7402d4c75836e1bca639c3f908b931c623083ef089131be1eb83d90e0531b6614839b0b260e5a635c9b10a6a26ca634c993185a2652633c88907e2222a624c4d509ae136426d8c250b02160c3814c4380aa014a622c62d0c5e30825b9c6ed03b62dcc0f14c5390f630ac43e4c4f9132226c625c405080e1ba406186f4988f222438f888a98ab22d445b8c5b81ca10743724c61914e30cc4544c6598ca215c4334c6598ca3184628883118be208c62d881318ae200c62a8c471896313c6298c4518862d4c5a887929887310c3d04c45988a1eba629cc530f71313e62787c69897312c3eb4c47988e1f9a62acc550fe931866288c5f18ba315c62c8843108a20d4417881f1042205c40787fd0fde31846268c490f9e1f443e587bf17a61ef2630c7df18c21f6a632c84710a9318e63187bb184e1ef2631cc490f7d31861e386e298a32094618882698bf317462d881098bb317462f8c51189a31243f087e30fb61f3c3e887cb0f7e2f443de4c5f98b21fc262ecc570ffd316e62d8c5918aa1fca62dcc57100131663f48c2f0fd5315e3fb8c290ff131566238c510fc9311e6258c470fa9312e6278c4b0f89313e6298c4f0f6d314e6298c5516a22d3c3c84c5598861e7a629cc450f5931466238c4d0fa5311e6258c470f85312e6278c4b0f69313e6278c51169e2d343c74c5198861e72627cc450f5531366238c490f81311e6258c470f65312e6258c4d169a2d2c3c64c4d98861e6a625cc450f51312662387b11892312c5a48b470f11312e6218796989331143d24c47988e31245a58b490f1531266218798988f1e9c622c6dd0f45310e36c8794988300243aa800a987f00243a9800a987b00243a8800a987700243a7800a987300243a3800a986f002439d800a986b00143898006986700143888006986300143878006985f00143868006985b00043858002985700043848002985300043838002984f00043828002984b1b7c36d86fe98471b7436c86fc98431b6c36f86fa983f1b6436e86f8983b1b540054c1b8da2002a60cc61f0015305e2a68006982b152c0034c138a92001a608c547000d303e2a28006981b150c0034c0b8a82001a604c53f000d301e29e8006980b14ec0034c038822001a600c40f000d2ffe206800697fb102c0034bfb8812001a5fcc3e500052fde1f1800297eb0f840014bf38766001a5f8c3b1000d2fbe1ca800297db0e4c0014beb8722000a5f4c38f00052f9e1c5800697cb0e240034be3870e001a5f0c385000d2f7e1c1800697bb0e040034bdb86fe001a5ecc37d000d2f5e1bd800697ab0de40034bd386ca000a5e8c36300052f3e003836100092f36003835f00092f2e003835d00092f26003835b00092f1e003835900092f16003835700092f0e001835500012f06001835300012efe001835100012ef6001834f00012eee001834d00012ee6001834b00012ede004834900152ed6176800897670bac0044bb1839200125d7c1c700092eb60e280049757070c0024ba9834a00025d3c1a300012e960d080009747067c0004ba1833600225cfc0d300092e7606880049737033c0024b99819a00125cbc0cb00092e560648004972702840004b9180e200125c7c06f00092e360368004971701ac0024b8980d200125c3c06700092e1603280049707018c0024b8180c200125bfc05f00092df6028800096f7013c0004b79809600125bbc04900092dd6023800496e701140024b71808600125b7c02500012db60028023000d2dae0028021000d2da6002801f000d2d9e002801d000d2d96002801b000d2d8e0028019000d2d86000801700052d7e000801500052d76000801300052d6e000801100052d66000800f00052d5e000800d0005) (q (ReplayFast.packedGroup 6 0x3a2604286e09d0f023c3704e85810e1b82741c0890dc13a0604686e09cff076c3764e7d984e009a73dc1d90dd939e613986f29cef09a43794e7584da1bca739c2710de539c613b86f49cdf09fc37a4e6d84fa1bd2735c27b0de939a608286e49ccf03fc3724e65985e0132731c0fb0dc9398608086e49cbf040c3724e5d98560f9a72dc1470dd139660a486e89caf05143744e55986e0672729c14b0dd139460f186ec9c9f07843764e4d83ba1bb2725c4470dc9392622486e49c8f110c3724e458ae61bb2721cc3f0da539062bb86ec9c7f07b43774e3d8d3a1bda71dcc410dad38e634b86f69c6f13cc3754e35896a1b9a719c69f0ded38c634d86f69c5f1a6437b4e2d86161bda715c1710dd538a60b986ea99b7336c3754e27879e1b8a712cc29072d388e1e586e29c430f343714e1f89de1baa70ec4eb0dd5386e372841b0cea111a6e2c6e508ce19ec2234c57807600e4376836f0dc9324e6498c5710e6211c371885710ba212c6e28e1990660ef441a4c5790ae315a70bca551ace295a70ac0fd0dc9384e0ea81d7183d2ffe3728d9117fe120c6634e118be61dec2fc4e0f91d211a44754c7388c231ca5fdccc317f611946124b7796ee308a706c6850cce1df432f4dc19b821f7262bcc5710c1347e68f8b189c17347c58b4db59b6a20226d6cdad1031382633f86669c0f1bb401a8b7903b938162ba86ec9c071b9c26c84b89bff2bcc57a8dff05ca1bd2700c2e105aa1c026ffcaf30d0e2bd26feca0503ee281a6fdc93d09ba24fa6fcca550bc2295a6fbc6150dc52eae37681db175607726fac475024630946f9cc35184537c64bc8dcd12ed37be4a5894d127a24fc4988739125137b626386e89bd7143c2754de9877613aa6f3c4f909d93796060827c9bc71bb40f1871703bd37860da86f09bbf1ba40a58db304fa2e0c6c44ddd8d4a1a8c3814ddb8de61a9c35586f1036a09aa6eccccd0bf1375e2ee85d90e0537561cf8dd38dc2023c38b808a99db1ba41d68cec9ba30b7c06d82ac9b9f10842138c209b9b144c37581950dd214743714dcb8dd605f46a54dc9826e04d460f4dc7875a0f2a631c40308a933863428ce098a308a42f086f098bf10d421b8c2098bb1bcc12682b504d5319613c86f49917309c1b34c8d886210ac6104c538dd20fec26b84ca989f164c2c78c2098c328140ff8a06988f17dc3c085f29b87370c6238c61189e325444b8c53191a322c6328c5d18be314443b8879108e318c4198869100a01e43704c63901a2084631883510d6205c1e186e298c720bc40e882d1082214442b88629917322c41e8847109d32364238c8d10a221946328878988f31544604dc391aa234c6e188c3188e23126e1cc95112632746528c5998aa22fa64acc9518b2315c4328dc3191a214a62cc87518ae215c4304c579b86211c4274dc5991220e26e1cc89191620fa644cc891b86371462b8c591b82318a6e2cdb51015370e6d6881a9b831b8c3ed83770fb136fe4c28c37130d36f64df8c35138136ee4e6855f139d36e65428617150536663798ae91af22baa68fc6f31a3e2c546cc8b129a3f347c37b4c85966a30fc59b4db7967a310459f4c8d991621046468dad18be207a645cc8b1b6e36d46424db79b5a20726dac8050dce201c67986e098ab22d462a86eb087222da635c6ef136626c463581c10de936ce0a186e89b631bcc1218cf09b5f1ba4201850b099d36b640a8d3d102d36ae1fc845a9b5319cc3304da789761b9a6d2cac905262b2a6d1cac905162b2a6d0c4b30dcd2fee22a8bfb08b1367e49e893f09ca1b9a6cec14d0dd1366e330876f0cd1366618f86f29b2f0c3c37b4d958dee1aec31086969b271b9407182bb01fd364622286e498b7316c21286ea975f1bb40f18b730de609cc1358baf1736308a6c7c2b105721c026c6c4f909fa1b8437280370111362e01b86e49b130a141438c229b0f01cc03a8c1e9b0b15fc2c28c249b0732c40ee4d81863a093418a4d7f8cea19e437981b503b535f62f585ed184935ee3798d7b0496197a6bdc65f0c4e1bd26bcc2cb0cee1bb26bbc0a91a1131f63798287015209c265cc6ed0de232e42de8c7518f935d606c8cda9ae709fc39182789ae328ac2d88a2c9adf1204242870299ff16a467f4d6d8aa230826b5c5a70aa217d268fcb13162a347c35486f09ad311743ac845a9acf17a42f28c249acb154c31686609ac70ea46224d618c96193c3814d5f80521b826aec6250c4630826adc1eb0ddd356647789049aaf1aec2d08d558a62354e2ea875d0b9d35462e186f09a9f17543af85d29a9b14c46104d4b82da1baa6a4c3ff0c7d30ee57e8c3b15fd351e399816c9a271bac0c88d129a8b309429285c29a87185466c4d41848a1bca69fc41b0cc934f61d786e29a7728a451e4d39951e30e45484d31963e34c269bc745062134d626886e89a6709341854d1d9a3a2ca2698cd1d164d349669286f09a5f10541ff8cea9a5b191437a4d2b879e1d641e84d278dd204e469386e69a5306e43794d2789ae13425ffc6e5088a2ffc2214d198d8e3462692c2190e7e086a691c46308ce1c0a690cac905122b2a68fcb13064a2c5268ecb23187a2c9268dc4a7094a308268cc403098d343e2d18d0e9a2f1ba42cd8ced0d7e33bc2668bfd1849345625184a11841344e375812d1a05344620d866a9a1f) (ReplayFast.packedGroup 6 0xeb43638dec9ea71ac47a986f09f0f1bb415d80371cfd3e1672d87211cb13e0e27c841709e939a63728e670e3a39a27c0c09f013a1c027bfc42d085230827bec36b19153dee1248247183d3de631886f704b2189c37a4f779c9a1cf47274f7589f2108c27a4f7385e23d4c7174f71831e06643804f6f9d4613d4096850d0dd13db60998131183d3dae6e681911c393da606c80dd1c393a960be81891d493d9e0d58c1f014e09440988f6581763a527b1c25704aa307a7b0ce630e4e38527afc111022a308a7aec6ed036a3d6e1648e7e9eb309447abc31d06293d560c8817d01b205da6b9cd730de93d4e19286f29ea30ed47124f4f847a18343784f4d8aba17ca7a5cf4b0c0e08e43784f4b8c161bb266bc6070c061bb437082bb006e393263acc750a4e1bb261fc609187e140466b4e878dc23a1c38c8e829e93015c7534c81959a32027a3caa9157d3d165548aba9b6b2a7c53d8db49e8729645354f419462292a79fca31148931565058a209b7736ec4fa4ef593c227d26dec9e113f536fe6df8dbc9dfb250c4ac4ef39de624b2653c9171259328e48b8932991f323c4824c9f993e2382654c8c911c13c0664f88da9e07232446d4f059dfe3c1452d4eff9dfe3c0c5234eff9dfe3c045194eff9be23bfc5114df198d637c45064c6b9b7631ac4fb4dbb9b7632a46518ca7135136ee6dd89e299533bec6548efd12dd3bee77c8efb12b53be677b8ef912893bde7798ef7125d3bce7798ef512313bce6478ef3120d323e64b8c8f11e1325e64f8c9711b9310e6148b5d1966310a64fcc9f18aa232a6f3c0ed0dd6036c0798de70dc9347e614807300aa04ac0294df588de047c6fa4c858d9e14e26ccc2e9015d36b61a28126992b325442e8dad1b3221c264fcc95193e321442f4c3b9876347a784cf091a3d3c3661d8f0c9e7b3c247864f3b958e2b6279ccac515b13cde5638ad69e6b2b1456b4f33954a2ad2798caa515653cbe5398c4c9e5b294c5334f2b94a2299a794ca5314c93c9e5288a649e4b28a451f4f239402285a790ca0314313c7e64889ec98d3258c6344f1d92ca31a278dc93b129d3c6649c894e9e2f24ec4a84f15921a248a789c90f1249370e6e188fc9913370c47d4c95992a322441d4c95906e2132657cb2d195d324e5958cae993b2cb45984ca596562cc2788cf1111c9316678888e29b873c446e188e6994332844664f119e2231646528c9d1926325444a4f1199422342787cca1119d32be5978cae9a3b2c8468e4d1f9622347a786cb0f1a3d382e5868e0a9e172c2c7054c3b95ce30ea784cae5187537065718dc09e0f2b846e04c8195be32026dccadd190131365408c4c990729fc6414d3994fa34e46dc8a889a7334e454a4f0594863c0e5178f01943e3bfe5048df193e631ae6dd89de992326bc6484c99935a326264dc9ab193536f64d38ca29b77329c6dd8dbd134a31ac4da4dbd9b7a270a6ddcdbb13a131a64ba8c68995b25cc6564cab92e232aa6dfc96d1951329e77e8ca71b7e25ac6f8897a9b7f36fc4c44efd92ae3bee4a08ef992563bde48a8ef592063bce4768c8f91b2325e62a88c6993f21bc6d64c559b32315464f8c97111a21b46474c5598aa22e26ccc85b190b20dc4244c878f96321a6dbc7c9190d32be6578db7190a2cea6dbcdb7168532be6578d99190a2ce26cccdb7168130ee61d8afb1b322bc261dcc3b160937066e08af91b322bba6e0cc3b160532066408af71b322bb2640cc3b160131366268db91519313669c8a989907320c6dc8a8a990734e454b4db59b6a36e45434db59a722a4a648cc911b6a31ac4de4db59b7a272a648cdbb13b1326664c8c9118d626ea648cdbd139132666dd89d69937326c64c8c6b137132666de89c6993736ec4ea4ca39946326c63589b6993736f44e24ca39b76274a634cc69194637c44c14ca39b7e2642656ccad194637c44c04ca39b7e263a655ccab194637c44bf4ca39b7e2632654cca9194637c44be4ca39b7e262a650cca11946324c4488c9a9943315445e4dad9b5a328464c8c91111d36b662a88ba990f321c6d68db5190631346408dc09de3315c3704eef94f229dc7778a77047229e2777c6070de13bb630e86e29dd71bac0718dca9b5711846d54ee98dd6143c6f44de18de61aac3538de104e53b9e33382e50ddd3b966158249014e028a6bbc6f3050e35da771cc2d0356091c0d34ee19856039c05e80a29883310436b4edf8d761bd435f86c119d21ba2693c12d1a4d31c663886e49dbb11bc08f886b10d20f546fa80950dc13b6e2fa87630bf53b663758d4b0e5605c276bc6e7097a1d6c25d4ed598660a1c05b811101520352769c6f706261cdc1864d099a121bca697c62b1a5d3b4618886f69d9f0c2437b4ecd86261bda765c2750de93b2626786e89d8f132c3744ec589721b9a761c4b70dcd3b0625e86e69d7f13343744ebd89921ba275dc44b0dc93ae610a86f09d6f30b42904eb58c821bd2759c6490de93ac632186f4987b30f43664eaf986a153a756c63f0de93aae32386f49d5330fc1a34ea781161b82752c4f10dd53a8e27686ea9d4316fc3784c7b989631ea63bcd3d18ed3a7e61681a69d3b17043784e9b985e0e3274cc5790dd93a5e13586f29d2b30ac0514e9384261bc2748c2170de13a3e10e86f0987330e41204e8d9866104a745cc2900a5))) (q (ReplayFast.packedGroup 6 0x33ce67986e0a1431b9415d90a0a147125435386a0a14300dc70a509f8066360e37681cd1b0542766178c24a1371bd40598e951736319284cc6ed0de606d45d750978a623ada84ac5310a663b2a6dac2371b69346e2f98f4d1a35424e34290909a37156c68d50918aaa3442680c4171a01423e29885331cdd423667f86a0a1173d2c3018eb8a113154475b50878d761a82842c0ab0de52f861de86e29d333a645f08c1318493e4e1db8f92a1071bdc7ef859b1c61413e827812f0dd12e1e7428b871d053e461578f90a10323a4475811f0246308a6dac6ed036a0ad473f4b999c2a2e647334f2f81663a527d7cbb118453e0e2878f829a671bdc18e8d32991f07043774f0190ae3252680c3bb1a0136de7a788d70dc236dc4238f011ab240ec6474dff9bfe3eba784cdff1e113bbe7778f2e98cf319c7778db4990337fc6404db99bfe36e269cceef1a713c3e7a78f0e9b7f3f746df4c9b9fba326a64ccfdd19313c7e7ee8f1e98b33d3c62c4ca19e9e328264fcfe11e9e327a788cf4f1e2131ae7a78fdd1fc231aa6ddcfe11e9e3f746dd4ef39e9e3f847794ef79e9e3f8477b4eff9fc23f747a78efe9be33f847a78fdd1be2288283fcfe11e9e3c0277dcf4f1fc23bea77ccfe11e9e3be44ac507d9e9e3f846474c979e9e3f8464b4c959e9e3f8464a4f1599123c52789cc891e253cf66ff8f3c987737fc61d4f0d9bfe3c326e0cdff1b813c1e6ff8f069e67319c7994f3198ce3cc2641ceef190531367778a75189941ee6338aa09a53319c5514c7598ea34a43785079876e16a42f9507781ce03ac60f4deb9bd61baa83ac0c11ca541ce07a80f7183d41c66f78911123541be27184e1184941b682b8c390e0141ae287842f09e941a674087151d4d419e75087771d39419637681f50066393a773cee70cce418e34286f499e733cc37350618dd6037c6e5505f8dd603b482ec1911c51416e7f08f4f192e383c6ac50599c9a415e0f881f30e0138fe65881bb1c7d415630185f499170dc41b48c8aa0a7123424a86e9025e064467c505193e21bbc5098a151b8737f44fc89db13c941265078a111bfa276c77a504b9a3a3c2c698904a9d7b3af43b88deca09f123c3734fbf8cea3efa644cf4f1912413c46b904d2092370a827cc591b8541367fd88c298cf2a6c7bc8a9c9e9f1bcc444888b1e9e319c3734f4f81561b926ffcdff0ddd3f866db86e09fbb3f747f086f09ddf1b847778f4f0dd9412e5998caea09332847885047876e0e9c7124fb582fa3ed420d86e4a08b2e045bf8ea6a087038c820c2d9055940fe1dc83751ef940f6370807502fa00ac742503b9c1e231281ccc071826174a6afc03d1abe39f281bcc0f180a174a5f8c2e705b6198a701c6e70dd213647018bf11d7d40d6118823b0e0140ce07680ef0cc140c67a58edaa05f1af431086a0a05b3084646902b87720dd46455019a0323aaa5e9cbe917a63082814c0770be9409e1db83b918413eee372846508363eea812cc211aba100466f4f999f321ba27cec6bf0d963b32710c6f70b36408a5eccbd917c638825e8cbd317a2388a713ce2717ae388a605cc0b1f39408e37b86bf1c61344633a8d10a04335e43794e45835a407a606ce05181a3912809c6e50836404a7e5cc21191a0fcc7e5501f837a3a7a80ecbb1203708bc611501998163ab280bc1f9184540561968314a0271b9423083ef18e21d5c75d4fc38dd606447e1501188c23092807c6bf201b0eb42e5500b95a62b546908ab7157940262918eb6a00f2af45675005858a321a801c6e709b20e747614c8786463aa2762ca3514922972761c6e71d861d947624c95908e32526dbcdb718ae321a800ca0f1fff27944fc4ffd91d211f44754ffb91d204644754ff98dca308c7af80311cd13fde6638d5319b214bc1d18c249f9731147e54ff58dea31943a08e6c9fe7177c1d185d09fe32aac55e4fb99f72392a7dac18302fa3ed27f7cca519253f5663184031fa93fb6474847511d53fae489891a9afb29546be8a569fd319d43304fe7830605f4372867518e13f96094812b183d3f8e474846f11d53f864d08d2913453f7e35d83330de93d3e53b8f4f14f13f764d08c7513453eae1418faa9fb706040bd87009fb30fa472e4bfd8d7e0eb46768bfd1d7d3f5e201868518c63f565ec845c9f9313547e44fd399e63a127e8c6e7030605f46d383ef0dc93f3e4358869012a026c6114fcd9cba30827e5cc2107d639727e4c4db0e053f1e5268a6097cf2f9c5ed845e9f8b29845384fc381da340a5eac1bf1d3d2f765ee8bd51c412f7e7238bdf1c913f0633786730e053efe6e786609f7b0db433a84651f77386c7dcc7651b213ede3428c629f6b1b941b6867508ca36427d9cac115a53ec66288c229f5f3cf47838d1d1e1632946988c929f5b1a2471d4fab85021c027d4cbdb17ca38827d3c12d0dd235143af8d269f4b13646124f9b9f361bd27d1c1970e013e8633a841b0d0a198a7cfc91b12613e7660b85d297e71b8c1d685d119de2fcc7134f9b85020b5c7364f9989b20e9475f4f978dd6340c3948e2a9a8b1ba41fb84d71d912f867228be11d3133263788cc9198e0e746a24d27825a349c3744f95856e37427c9c3a91c493e4616982ac9f1f106c2198dcb0dc93e36375817b031a336a7c5c6eb02f6062c7154d2787ee349a7c4c6e90806) (q (ReplayFast.packedGroup 6 0x413c7d34f938b0e0e6c7c950a58b164292620c6891881420e1969082a07f106481f4bfd97fa1ba2722c2471c893e3e2178f8e9ea3124c1cd8f509bcb1bd41968de498872d5c621502597864092863c255218d42ee2ce8f929b472b245658da32175427614c909ca18343043755067a0ce1bc263dc48b07320e847124d4d89220fb420f8e5c9eef3ddc3764ca99e1e32a272acdcd0a1a336a7a4cf490dc1344e3798d791a252ede2aa86ed1af643f2881c48b22052ed65da86150dc53af675e86e896df15742ad8c20a00b1aec7194d7b858a0af43804ea7892a38ba65dc6bf0d7632ec37a4e478dee0d0c7164c8394e2320a673c6f70c5e339a6c0cf790c4238b2883c58d075233625dacbb50dd2441c107820d042208bc111822b17162e445c28b8f040e161c2ae855b0dc636040968e47065a32ec72d819303161b9c05f8ea71af6055c1d4839b1f26365c34885d09d4f15543768ea7067240143794e478456088c1178bb5220e15742ad85551b021ba437186ed0b0e083c10682110dea33641d48c210dce391c0c9818b1af62dbc19c8ea9059e363c8714b6f8e0243f415882c321c5391e5c28b910456088c106820f220e2ed4117855d0ab6360437486e30b0e1bd466c83a90dce04b472c832b1c8e1bd41178587171e2e145c88bb5220e157c2ae855b0dde3604374812d1cb2333c2ea8d9d1896083c3718cd907521b9c6108c2b1aba081c5b786e519be12445db817b0dc12ede3728bb71caa3534084846916d22d8c63d81251b5a031a723cd7b0aba156c61085550dda391c19c90050de5391e2aa86ed0e0243f415882c321c53a9e2aa86ed0dde157c82b8e4f0dc23a9c0398d87005a407a6bdc55d0ab630842aa86ed0dde157c6bd86e50a06373c1f68e4703021b826bdc17f1af5443e0758e7d808239f26a6ccf91c52353417b8bd496df05e472a8121022632343428d68a21b0b347544d7b8aaa1bb438082c121f9391e380905721fa393c1618e469b03161c37b8d810dee1b8c6bd849b0dcd35ee1db85871f2616ec2fc4d819842311467386e6976b08441178207176935366c386e0976b2ed41d686e2976b161c2e891050de5441e107820d042208bc111822b17162e445c28b8f040e30c4883501f9ec6407a745c6f3057e344e1408e78a2171bdc2c586a71c43123481151118b164442883c587220e388437091070b0e01dc88586e71a260cfc39b85fb1d163a9c30185b90b76055c7ed86ed005a1bcc0c190ad1769344e88580770b0e344c37385871a9a0ee43714d4d9a9a126c5f48f930dc5353635380770b0e311485286e9025a41a4372841b0de635347ab8d81048a418c6bd4d139a26161c88685d1075a1b8a689c6e90dc604b41dd83b70772365c8348ccf065a1b942ea85d10dea0f1c1e485311842373c67086f31a262dbc8874e218dee388482786e70d4e38bc5f68be91f261b8a5f6cc4507721b8a710c5871c422fb45f48f930dc5388637b8e21188a0ee43714e219c421ba437b85870dc201dc3738d1f20d23a0475386a719ce1b9462b8e331c5e3f7c2748e591aae3e1472d8dcd02ae00b462586ed1f1e180c7f386751819388637b8e21091a1b9a710c6f71c421a9c37351158d5e390a889c52f1fae3092882c6c7220a1bd2888cc4521492e4e1f98fd8976b1bb415e8e971cf242145da90db1ca236745c98cf50ddd443e7168e8b2159443636386f5220a1bca80ac12d20293536667832d0baa1a8437a84991a99429635390a4a21701dc74050a5891a4292884d0251841441e2c385f2a15b093c1288c1e9aaf1ba472d86e3205a30b46ab90ad183d3d667ab8f59049e307a86dc6e721b638d2882c6cb0d7e3b4c12286f6a2070e6c8645025977e2eec24490249c8f3bc47234f319dde3cc2633c5550dd943ce8798c670e0141f664b907d1ab23fec46b50f9a1f237e4378510194ba43fe83d8a6d1a7135be4748d6f11d53e167c286e8a023119480850fd8dda157c72890570ddd43ee24f849d184143e652a822f14ad43de5b58b691f9e1b827e2ca4d1f8a320a633ca0518ce281a87ac2371d2543ce5038a0503f61bba635c8c30dca235c7078c6a98cf07f43774f439e86319a878c59f0be543be2ad8c5e9adb155c6b650ed87820efc6ae50eb9d7e1d9c76350e99ea61b9a873c2e505b219d420d8cfca1cb1bd414380b91fe9438e21586850c4a199a870d0cb1842156c2f950df81be038460f5069a0d21b8286ec685191a197a86dc7711b4143667d58093013236225d6cbad1845435e37489271bf643564988946a1a72b4c78350d18c061bb2620c51f1881433e37384d71d85433658e8ccf1635346668c86e8a19716642ce8c20a19316741d58e24a18f0804862c1a90396407a861c02d1cfd2f9e1dd90be9bdf25346f78927126130367028c0d17ce3092860ce290e36340a85fc59b0c2a3842695cd2b0dc541562c89054a17b307c6c38e7ca1770a4438050b9927a41bc49f4d0d8dca05f47334c8f991e3432843ccd3210d42de37682b51b0542d615a86eca10b42141f886e4a13b0a2414b86f51846194c84e50b384661c02703cbab1c0e308a858ca6115a629c45608c83215f34a455750ad817e1bd2855c0bf1fe942a61e083bf1841429e37881b31d21429635f86a09d231bc474787191d213ac62868dec9d671bd475987691d61) (ReplayFast.packedGroup 6 0x43364a48911194d386628b840309a5405e81390bea13b2b245658655213931865028a0718c2405a75dcebb0eae3922842d0850dcd446e7a586031f0d3c4e231846719a1416624a8f82972f2e5c7374cd9998e326c1d28cd898bb1bcc62e82b517372e6c73c513b87fe11725d2cdab1b9a330c2328ff70dc5318e1ba8c6298cf11847254ba985fe0c1c182859f04021bc45d48c2d18ce1b8c31086bb226a1b9c65f90a50d41319e63382ff05ea0c1c182859f040228ac3788ba3174a2e9c5d48c2d0dc6321437686e3190a185437086e90dde1bd489d8f110dde37f482c8f0f1e6623fc4858f130dd244c446b88df223624244908f1b125224d48388f1d0dc61b8470c885713e228748668df9148229a487b8db7123a24c482a8f8f191a2f841d48c6d0dcd41563738911197e329c4a48961195a32647918d3b1e4e41545f083bb204e1bac4aa849912ba32ac7c289fd1426289c51c8a4d14c2320c6268f3b02aa2e345c48dd3203e05f46d383ed0dc93cee78884990c5e255437589291c3223fc87b8db7194e1bbc6fe88470dc2235c55c86f513e22874534893d1dfa36fc4f389f9141e289451a8a4914ba43fc6488ac11e763e2c0be86e51186383c66f8dbb189631547658f3f21ce3b9c7a1912f155a378c379900b22053e2e49e84990c5e1ba43708f8b0dd643dc4238ab90dea24a450e8a69208a38ac7a5823f0466064c76d8da30aaa2b4c4ee8aa718d5415637386e30c2a1b8437786e91bf229a482a85f91e2e3d347a585ff214a3ba47c98c4518421a8435986b91c9e1a8435c86b30dce1b8437186ef0dd21c6c5f48efb12aa3e0c0af86e51cb200dc5bf8cb89df73c4437486ef0d421acc35c86e10e362fa45208a1d13e237f482c8f0f1e6623fc4858f1311be446c48489211e3624a449a90711e3a25846568c991e4634ec79389dd20f627f45098a27147229345308c83189a24443718e1910ae2ae44ae8cab13ca27e45078a25146a292452e90ff19222b0479d8efa9c9f393c7a586e70dea05f40c0817b0dca337c6258c651d961bcc14182e11dce44bc87e4e4f97d2411289dd13b085e3e3c219841b0dd62f8438d90c10dca17e40c58193006e3d2c727910d1962415c05c828f18c944ee89d91350dd21bbc89e9135190a44e485286e6a2731b8489c86e718fe1bd466f8c4b18ca3b2c5cf90e71cb531fe37286f518fe02e465886f30592378a89ed13d214a1b9a89ecc850c2a1b8437a86e9227a3d2c11f82330bf22f841dd90271f161b9c70086f5225e3b9c7658c4b226538066f18cb101723194765828f1c0144f67749135190a1b8437a913d0dea1ba40f981f1196202e46328ecb1ca60a3c1708ee703163f6c82b912f1d5144f66f18e4f225e00dc77386e51d96312c89c8ceb0dcd44ee89a86150c5e1a3c3498c45204e0ea485d85f90b5e174289ccc211f261b9a89ac55d226932162aa86031db531fe37a8c651d962e7c72dcee7196244bc6f150458dc22e1c82280371cb61b946258cde99732e04744513399d644cc3794be98dce1b8437a8155171a2e2474480370dca0fb466f8da7189613fc7658fc11dcd3bee78889dd21ee1bbc6fe884715721bd44f8892911fe24f477e8dbf1dea315479f8f43155a2af456a86f3154e3bea636c49b18d93b9e16c8ee69a2b19b4340866aa2071bb455c86f50dde24a437486f3154e439477d8cb1127a055449f50a58932126c6104efb9e22348437786ed1bfa27744f88aab157a2b3c6e08c3b1a3a3fbc6988e0b1b72320456d8f45056a3d0c8218f3f0dca230c62a8e0f1dea3bec6df4c678b3e08045d28c2d18ce1b9c85291030d7e345437151039e2e1b8a635cf1112aa20cc47f8a0f144a28d45248a5d21fe2aac55e8acf1b8230ec68e8fef1a62382c6dc8c8115b63d147758f4318d6315479f4d85940a36145034e8d87de135c2308e8ca14b1afc246902f0de242942ae8555188a0eac8818be90be217bc8918cef197231fc642852a9a2b0ee41db8d15188a1a82633c2010de21a9c37350b3847e42ca82ac55520a935e66bc82c918ce198289bc48d205d44c689886f4a26b0ee478b513385921b92898c2e319d144be6bc86f29e2325a480f89669e673ccc788912d11bd3c4678888f6a25b23a4475873111ad4276564909d159544ae1ea83db184944a61d68e2699d31bd41968ce8a24f125c3735125822e044c38051238b961dfc2e6512196ba2d6437a8f63065a02fc632511f8cd21db432f511d9b9242b474a511b91e6383c7fdc8c519521b9447988f51ff6235c7814d478dd6351c68251198de2181c74e4cff97c233fc2f951179b9a064475f4c0d86ee1b8a756c6f508061a147564c9b998e309429785d498c7145c6314f178b3618542f94f1b9e363c5c49e893f126a24a439c89269a5342b418e8ed29bc3157433050598dc6215c70c8c949b1f1bb46c79058a1fb155487e4f538d4e3d4c6ed8de10de62e6c1328e93171e3eba6efcddf0de93bbe7778d28989b31346944cab9956326a62ccc5911ed3cce78888f89a5334a47994c919a522ac264ccc991fba32444f74f85993227aa83dcc9913d134e669c907a97db2fb434286f49aaf1b2c19986e897db0b94377501fa03e0624370501f8dca140c3734f6f892e108c27c8f6e96bf2d7c80f4dad977a2ee42ae90dc9a231a143108d109f4f)))) (q (q (ReplayFast.packedGroup 6 0x309437a840308ba119c2318cd91996184c6668cd10a02390a68cd02f0dd244f45f68d190a2e1b8a68cc6f5083631cc68c502fa2ba1bac71986f50dc20a9c151812d2182062c371902f0dd60a9c37082a31c6604b48608bed031645748488d390de544f620d86f50dc20a9c151904f2182373489e8fb721b61b9c2458d5d06ea1b8a86dc41b17da0a9c37082a3209e43046e686f5227a100c22e8c730dce12242458b6f0cd610f421d90db073a2e9289ec2a70dc20a8c82790c122ba1bac71986f50dd2062c371902f0dd20a9c37082a3209e4304375818b17da457471990911a721bca817c65b0c46189437990271a72180c30a85fc9a731bb4150829b054641f469c8319030208fc7544d198dd21bd468c83a5174b1bd436391131d5934466e68d110c2a31cc5d283731fed417e244848b184134e614d82a50dda34e46f14bc5978a331c1d18d4299b31b1c6398fd519b145763758e330dea457482f902f22ba1b8437282a5054e0a8c6e586e322362f8430a85f8a0bf1b8437282a5054e0a8c8278dcb0dc6446c5f086150bf145763758e330dea457437386a70dea188482f86bb0d41417e15386e1054643046e686f50c421bac71982a105360a945f6868d0d221b9c89b849b09321ba45b7905f03161b8c20d913d1db640643768de30c0e30c43798baf062e0c6469c4ea78dee1a9c7534e338dee1bd435d86210dce1a9c7194c7f927a31fc49f4cdf87fe337a8bfc5111c75344616f86eea0331bd480c8bfaa27b44f468850098a5a40228bec3fd1cb92fee6398c2506e62fea8bdc4df0e0545e635a8702a2ef1bd41fc86551a5945d628584f4a2e71bac2118ea2a2e33734860516f98562dba8b6c6531d5d45a646b9168a00327c437786ed13ba37f48005169a0fe45a28b5cc7f18453fbe61d8e0b1fdd45a66ac903b1d6541264f886ef13ce27e482451678c3638ea8b2c46f08ea30927efcfdf065a38ca8b1c6150bf9458649e8946a2bf30c4612515da09e40be09686e70dd21a9c8174e299c521baa8adcc2f1f4938a60bc818b1c513bfe32686510e053fbe68e8d311fdd37fe1d686c722453c2e7858d309a731bbc16e9056a0fb1bdc18b83291da1396e18b83190e013ace7598e5b20f938067008eb31cb634e26dbce5b1d6636da82dceb31cb6416a5fbcbf71bfd31567008c549e4b38047924d3b9c0234ea64fce5b193d36ee72d8eb31b753bce72d8eb31de53bde72d8eb31ded3c467008eb31cb63c4477f507f9cb641fa77cce5b1d663be264bce5b192d325672d8c949ab33acc6ac4f159d663c52644ceb3191224344924d1d97ee3472698cbf71a6145667008a24a2af3acc48551559d6624228a9ce01144d3b3637b8ecd0e6a38b27d2c4d71f4937c67598e011cb627c46f8504b97ee3c3482551518c4238328a7c6e5006e1b940538e15859238528a6cbb1173e308a8a5c50d090e3dd28a4c36d18492fbe37682c91cf52fde5fb86f516361b2458e4bf79636355c58e4e019436167c50e4def926e37ba8a2cf7f0a1e13d263fc4dd02aa1ba27b2c0a71ec93ace47f904f120141c63748929126a41c2632c6f718ca3b3a87ecb751845450e8578ac0a0331bd480c8c1122861bdc87e86f3056a0934759858718fe1b8a759c6f10a5e3acc32991409de33bc473f50198dea302480c91451c01430e11b90c2a0331bd4342865f0dea3044604868520322fdc218852f17de449a69fc6751a7d451e2178e0ca26708dc89951458a5e2fba77ecefd1b7d42de3768c23006642da700ce010de9450637981b52281450e2cd8c7f0dc5450618e8e78a27f06d4728513380660792700c68516de2fdc80c4c15980e30547594c17927a054449f50d582aa244449f891b21a930266048c171d6531fe37a852f1d66305c6a950a990d621a41ef83dd0e053eb630c8fac9df7173c3c185cca24f30848658eb69e033c0472dc83317c220d25f5c91d12624332608cc0518223aca87ec6f521fa2fac7598c170dda396c706504fa09e449c3754e5b97de42246464c4f989e3b6a5bfd07b13f92fae37690fd1d66305c3738beb0de2161c5bf4beb9d66305c5f786f50de60c74126864b0c9e1bb48448beb1776155c72d86950b3e1e0c77d86eb0ee610b485485f71c3e1804304850518fd396e7598c171aa61b8a63fc5110e0544e618e824d1a661cd476650898b3242225f5c6f518422fdc342901897df2fbc5f585cea27b154c2ac8c20a1fb14bc37a4c658e96365a65cc491092630825bfc6f10c06354277dd04f1c8d40fe2ab903e97d3331c2e285c91c4d393e7b18ee09d5710d472e4d2d9a5a1de47554ce18dc60dcc6708cc318420ea45ec4f898dd2145c7c44cf18de6308c0d98cf09e0b421486d4fe19956251c4ae5045a08a38e27eec0a71d2d2e2e75c8b8b1d1d3d3e05f8ee49a733c4469c8f4f1fba3f847828a6e99573c446554dbf9e2236fa656cf1119593c767888f1c98d33c446344dbb9e2236ea6f8cf111be131ae379831d048a39e26d1c6bf091a38e2822c7751c6534263798c1f014e1bcc7bd8d891a11440e217850f08b1340e37581911a053b9e18d8ea8a1cf1bac1a1905e9f171b840188e869b4f355c2cd86a0971327fc8284ce58dee16446724f3b8dee3e3e2cd8e389fd7252c6f78dfb1fd53f0e83786e6a0bf1bac82f871b1f854156474848311d5) (q (ReplayFast.packedGroup 6 0x124c85a8343084637c262dc6e301da379c62d86e7092613e46f851638b0e458a6f3cde70dc52e6e5cd8e969bcf0eec6f383430dce13e48b94de787761bcc12682df0dce379c85a520799de3e9285ac587055a344485a51bb8a1a46ea902c3bb2295480e2d58d06a40306f476f51ff9a763c9a5f9c2b103e6378a713ce2717e547f67af810ea3f7161c8fa4fa3831a3e8a868c55f039a43442fd51f9875a1ba27eacffd20aa326a6adc03f1ab5333687f8ccd14b92e264f28b8913fe455c7908a4d22a63cb47ea51f79b2a1bd25aec0a501622d728fac61507763842803c6f5157234848034df18c2a0eec71b8c4709222dba65eccbd1be147a607891e8a3e70eb4663852f0d8e175a725cbdd17b2392a645cc8b184147c61d485caa3df1ba419680c11b6541d6374832d20e93a8e27c8cb91d45425e6548e0f2311334e6699096a3db323c2e551eb8dea02dc1438ff49fb30fd47ec51e981d2307a8f3c49509f238da8d1c9111236468c3734e379d461d8471b51e5928e32b2758c6e90d8e3ac28e3d07b238d478e1d68ebea3c32d945b18b671ff1477e5099152a3bb3bf46fd86e6a3b70d0c2c886f6a3b331846188d84a3af246c86b51d5875a17428c8c6ef13e237f48c84caf998e11cc6eb4e3b8c261b1428c8e3a9a3b347465751d38aaa198a688c3bb1a213516374850b090e35128d7c50f235d47467c289fca34b46946c24d458dd20fdc26b8d449f9b3dfc7e64d358ebe34d28d1cca3234545865cc8c229927300c6634ca5994a324a8cbd19722c1351669a875f1a89473e86b8caaa25721ac8958868a39b11ac2368702a3971d3471651c9992a3c0a8e3c9fd238b284c8ab51c394823cfa82ec6eb01b241727c0c86b1f0221a2792c9db1e4947065278a609e4b36f48ac89f11de9433630a83bb0bf130d62ef85d2a32f24a43749197186a43328c2d18511d1326686f8cdaa23b431c65b8c1e96bb2d845ae911c9c9f04d45ae8e4e9e3b3c7464c4c6998d2326278fcf1d1e3d32766348f1e9a3b347464e4ca59a3a32928a9d1531e4946fe8a98a3aa2af454c51c4c5998b2455a799cf3322ad32b64b08caca2ab23d48aa4ecd9d9a1bda694cd290ded40b65b7902c9f9742947e54de99bd21baa6f5cdeb0dd5430e86186eca27344e437b51bd8c2a1b8a6dfc3bb20b12d7e5ad8b5e9ee73de47b951838b26460a7b2c2511ec93eb628f8fac972710545c94c79a10a31e28a6cb91229946ce8d98dbe980342b47664eb188023ac28d0c86b10d246847e74eff9dfe2b2a758c6e9075a3ac2696c6f507ea34b46008eaa9df33be46df5003a0062b227eacf3114c23f52730c6e90d8e142c73051bb890e13d25f5cdb31706394a8bfc6c322fd468e8d18beaa373290452450b1948242c28dbc6030c2a17e2766c31d19663b32688c6151a2145ee49e893f1b3e45ea6c0c6f3063a32cc6c051b5a15a3b326accd5919452f165e58bc4a367244477c51b18c0615542fd51af86ea11528d6c615204e17e27f7cf071b723fba756c6f50d8e14c43118eaca3571ba436383ad0a2e39862018ebc9cbf397c38a8e609ff73fec8aa5159942245626c6c6e1006e3634741817d1c6d3a9e37b8c451d4d46a67bc82451d4d469e372817d01be453a8bac42f22e9468e8d18946a1ab32c40f24c359ab230d486a9080974b21ac4348ba51f9d2f5e3798e790e3a39d25f1cbe317ae115a8d2cc3318c1468e6fd8928a34330d4895516b927a24fc0a8916a9ecb035c7b251979252251c86691972171467e49e893f217205540a88df2a33b24f449f815502a232c26f4c50d1bd144f6089913ca3373244560519993ba1bb437789f11bfa33628cbcfed1ab14656372817d1c29464e3758d871b9546464fc9180a31f180c2aa85f49c2b1b9401b8e14a31b025c86c518b92be32b28c4c8f322a9461e06f8f4ea30b37d447551838736411a8c0ca0f22b1406637b86a7093638ba5d2cc332255436e7818d589f6f180c76d50478916411a801d003159542c679a8a4d216134e66ac891c9c8735646534d319b72382e7058d3099a3279c4fc4ccd94922fde5079159146941268249158a2cb23a4475908118624592858d0b117ed412e8578b09209532ae4ae8caa9997356448e89309fab320c79a90af20972b045698f072095346637b90a519c9400680091589f673cd48578fb317ed400e14b8299184538ce71982d90ddd38ce71982df0ddd44f60c28e669ecb04c47b24f1387de3b5a89bc6a7226d44ee8278f750dcd38ce719842f0dea1b841528bed0dc60eec28786150bf217cc2ff8605223615742ad86e519c231cc7fb8cc70d6a1b0c8838d2322764382688c6030aaa17f262ac6af0d5a1c0a6f8cc211ea30ea47a84deb8a1e37ac3b98e1e9b7736ec6f88c55205f37f44ed515d8c421aec8514e338dea0a943708e330dca446c375817d22ba40bc8278f890dc540be15382a3205e352a8aec6eb02fa0a9c1518d47205f2f8437186150bf1336677a8c549c6738cc16f86ee9c6738cc3708cd9083640bc8ae86eb1c661bd415082a317da3734688812d0dd21b9c35786ad1e25336637582a705464304096904f0dea3e243714f13880611747898cd89a2343a47688ccf1a221b8a817d02f05be1bba817d02f0dd244f428b86e2a27b40bc374913d20061b9c68c86590dea106c5f68c731faa) (ReplayFast.packedGroup 6 0x49d493b86ed0dce1b847c1914ea4ef058c0b48e850de2416437b831d1c5a08046c386e0a4eb32e43735273a1d20c7471e505997ce4162744c6e10dda08dc7bb8cb1012a015c74450598dce1b8474286f11eba1b945f090589ebb1bb411b80371eb949c615a82df05594576378832104563a4a742ce850dc13b466ab86bf1da1337e248862519bd3a162c38e8517c21b8c30a8c470aba156c65c86e69d0b1b8c5f08e85231e1bb416486e51f061b9a937c6e90182377a742c6e302d2058c742926f22ba01d403986e31d0a2f842ca918f24e21854623855d0ab61b8c5f092730dcd4576716915d0dcd389e1fd8e26a4e732e47c152718b2a1b948d38037183e2e8c938526f8dc6059c7428be124de16548c792730dce1b8c5f08615188e15742ad8cb91f0549ce3729195006e099c938ce7f0c0e4332937c6e721d21b8c0b4816702c601d40398e8517c249bc8ae86e709f21bbc6328d570b0e18547a890cd188e15742ad8b6f197230ac1f68c1f1c6a06ac5ea85af1aa549be3729195006e099c2c391fb24da43328aec6e30dde2f8430a8f5122ba44d437a90e11dc630ac6c3526d8c0e39fa742cd110dd937d647588e9127a24fc63f84e31be934366118f5f006234326c5c6e1203e13e46c58e849ccf45c477e4f3b9e761bd2703c1cd0ddd45c663f91709a7f1b94376802f1a7e381c733526b946a46948c04d6da04e35b42fb4f8f8dee39b46ab8f8e9f171b843728b6316ce00c487e8f8aa4d31b9437682c921fa06c40f78e7a9c2b42141f68e14a4cf355c35d8c64a2e337ec85c86e9185e305c6114cc386e6119466151498dca45247dc5215a42a45c475e4f89a09e04b47c452658aaa4962931c6f71aae1b1c768812d0dd149861d285df0bad497e7998f011e1d497627c90ed22e92d6e03a802d16b5496e375842324b20eec2ad855d1d4549662118c4899bb0eb43638cdca2bf457c6e78e570aba31228afc6230ab619a272bcdcf1aba199a5c6c6f706561bdc19f812d1da12e065c08b8d1cad3ff67fe915f210134662ad855d1a31495e3309255a0f23112929c41b0d0a199a5bbcb8716ee3dda928c12d23af1b9c48891d69d5306047544fb98dca106c8088fb8a49f385c6178fb0a49b161c8d84d059b9a142c682524b87761b8a924cd570d7e34da923c6011f91491637b8dc91a65490e81e8cb2a45735dc91552418dee37248e54c5183663144749523f8dee0c741228cf6a47b3a846798e84a4771bd4196824521c938fe71f8c22a4731bac86f8dcaa46f44bc62482b50de547e63718dcd032247e471150058d7640143ba8e38a38743fc8e18a5e97a30eb45e84d9797c213a467c51cb8dee472c6cb4ec98de60914915c6f3184636249154ded989603046f64ecf80fa01fc75c4eb398b61b9272fc6e50152044472f4d958dee343c6ca51699e0245a282dd05b1d661b925aecbed05b2447a6abcd570d921bd288cd11918ea39fa69fc6e5005e2e6273ecbcd179644ac3714ef18dda07347784c5998b223a47998ca1118a230c39788eaa29714348a54f7d9ada3df27e6cbbb1f992d6e5ad8e7c99a72f046695063849a3de412290631a7d479e8f386ea97e707345f94b5996b22d728bfc68b22fd45762c5915c9a6f1bdc69b8ece9c7b1bdc71e87851c5d43ae87586e89dc7072c7714c87830e321a69ac6e91a6a3b2271bce370dd53d462c68f509c9f2d647274fb19f62295284bd0971ff538a6375812d1c51401680286f6a46b2d9c5b19080a4672db45b49080a46344bc62450db8cea106c3314f619ec21b925b9c2b516e53a8e75186eaa01b1b1c8064c339866385a8b4d16921b548be35d85d4a45b1bd473787251cd5301e86c8c0697232e445c28e56a45706cc5eb4fb194ae43e47d8522981b61b926a4cd490de9463613280a904c63a445c58faea1b343648c680911b11301e7c58f491b1130166028c071c81489e27c86e49a23161c6885221a4421bd2912c0331cf531266248662a447307c83b8041021d44fe37682b5227d3b8e0de8ee2a44306ec8984fe988463fa290fd1891c1e3fea86dc8d70dca230c70790da972f2e5c765521d94ae295427f85012435352631286851a91486e2f185e70e0542ae37a832d2155333e66786bf1d9d48663428621212142d637a90b5184532067a28c809d6f297c87f508fa11e3ada62ec6f3036a317266ec61519b93ba637383430dc61bac24a842f1dd13f767ee86f2a42f2e2c5d752158dd2143475e4fcd87fe3f3267bccf70ded321e11d8c86a42733f4624c7870cc1379e6f3857b189148463758d871f2e04dc64c4c4f96de313a6bac6eb02fa35d26a0cf79223e1a146a086f4a2fb12248be4e7da0ee39f27f5c91b20e224dc7f54c998dd605f464c4f7d9842409c7be520f836a087a89ed13d0dc93da642391b29df324a477c4eff9dfe2b2272fce5f0dc9452e243914b1ed21b928eac61523a942068408e0f0dc943f67348b9921f9483637b859b1b29482e82784951b953cee37b86bb1e7536d66da86ec990f0b1c64352098576410a8b9c6e30c2a1b8c667832d0dd20eb47134df1991e3b2a62dcc5b039a1bb4301855f0b0e3b6c3714de79f9215f462451bb877646ea67bc32d19ed316e3718c5b0dce1bdc6f384951f0542d66c481bb1cdd379e1dd86e298b71b8c62d8de70de6093416f86e709f2))) (q (ReplayFast.packedGroup 6 0x36fc3714d9f9a121bdc6cf86e9118a45cc3734d9f9a12231421188c301b21bbc7808f0f1e66322401b81910dce244427c891f1e363c7c8b98929126a252c49e893f1b3e305c63f84df0dc60eec835849109262dbc6a08eed188e17dc3788f4b171235fc37a913124422fc40608ec51ebe07a40874eed9dda18643088d5b1f8249625c4c8c5118649945c4517389f2121c8ba83bb0dc534267808f0f1e6632244aa8c9d1e36244448f4ef9924e1ba46448f191e3637ec489891e96cf2dac5b68b671aae1b1c85a51dd8dea090c5c1522998b648a271bd01f02fa38da772c0bd1dc93bde77b91dc9d773aec3725271839a47a49384eb39f2a3aca7f4c55f19ea3fa437651dda3ba3be2705c6ed036a430a845c6f1046e3ae40da86f29c1319bc7044e058dda39047028c75211532066408e0a9dc33a4c80e85d09b6f42947c951a38cb63462669d073218135562c48d549a1f2f0c6878cd2a2c31b940d782bb22c12ece1d686150b953bd61b68d90a4f749ec3745159a2b227c477a510d847e061c8864ced8dd2145c1fe8ceca1371bd40de91309b8f1b8c30a8dc6a24b089c1109124a2431bac87d8de8a1af00dc65b4f4f9fca3d3c60f4e2ba03e13e47154fc3979e3f0a817c9f10dde3c84791902f20f5478e35f91e297133d74379502b886215748154b9781c6351a92fcdc906863baa5b0c8d71c1e2e7a63ccfeb231538e66ab82fb1c71340e83b8d029d8b31fc60b8d5aa1ff43fc8008ec4a2d345a46534d998abe44bc14f8d9a98ef14c48934c3398663ec290dd21b14a92e0e37a81bb050a48b2773c17f06720b347734f219e4227c44fe4f039e023c0a8cbd19719554946375895524a232aa5cfc8df231143d62c58fde96ef2dbc6ae8e849a033404375523d8dda074c8614d518de23544303923c9d932dac5b68b670de60c747644bab9d062eac5bb505d825a4172823c13d0276043a80ac24520293a2635d858b0d413cbe0c581930e0143f67418b8721f92dce5b986ec9a571bc42c38d5097a315545b786ef0dda30ac8638c1ea4eb073493a502d977a1b8c28b902d0c2a2f4293dc517075a3af293fc935129542ae6ce85f90b3a2dba93ec6f70dd649f409a86e117c21b8c37a807300ea3d8c855927f191e1bdc37386eb24fa04d461586e117c21b8c37a807300ea3d8c38d86ef24f61d0469b8165075a18546e38d2b06ea438486585f31c22353c2af86f30dda1b8437a831d1e5e3a240da8033208e08bc85a5047a306411c3788cf321e942ae374832d1b2a02fc37790ab02ca05747298db31d2a2e7c5c18c7700ba18546cc8c790dee1bac09a8f4f0de531e663c831d1a5209842cf90f10bf238442af8f4b213149fe37386f70dd649f409a8c2b0dc22f8437a807300ea3d8c38d895524fe2d8465586ef0de62a9c93d8d3702ca0d0c7978adb0dea34843738dfb0dee497c6448911123e3c6c42b86e314d23d8c42386e115722c244aa86eb172e34a48c58a410b3e3c747c283ad0c2a17cc7088d2b0abe2dbc37689dd1d12460c0198a2d1f622e2293dc6e30a2e355c196927a972f3c047878feb1296487c49a88df172e249c91088d696c31bac93e86ef12221b9c37b813516c2211c7808f0f0dc2215c37a807300ea3d8c86b86f7026a3c0478786e110ae1bd403980751ec60cb46ca9121017e44c40b28339067e3b2c46b909b1766237c90f91a31b6e3f3c1468f80a1af435c48d8ffb212e487c46188df193e235c435886921ee3b8404d80f91a113a361fb8e8ca4ff1bdc37586e10dea01cc03a8f630dd2365493e9121026a0cb40ae80bf1ca636cc5c181651d2a2f84371861524fe0bbc2cf90f10bf238442af8f4b0de6098484c527f8dee49f437486f50dd604d491f86f2a4fb1bac37086f50dee01d4659927d0dd61b8403a8be10dc601cc1d686f50dee1b8c28b86151b8e0dd493f8d57065a45cc373527f8dee32cc3758d290de549f6374812d247e1bca5cbcf011e1e1bd446f8c9f11ae3f3c1718b96a2e73af41fb83fd22e549ee30a83ad1b8e3af41ba83f722e7432c8b94d958dee04b46ca4dc78dc6145c6e351738dc6145c8b94f8791d223ac23884770e053ff682a8ffc998b1bb40398d87198a06a47c34d1b9aae172a6dcd14f0de53cb601f8115021d401680286f6a0a327c47c289fd1e42414469d9157149a3cb47988f3514c2320c8578ac115a63c1c61d8ca51c1636e45678abd155643fc52e8d1b149149e61d6861519dd42e66128fa5074a134a6f8cdf10ba547c62ce91f09b2b1bdc1968d369c7f29541128a569ab71bbc65882e31ab638fa911cf5f244547de37789f118c23c8a68dc9e51a3536762fb87830be9459e36185150d06459a61ecc3d09ca367268dd1911469453e8a78d1b0dee093c1288d870dc1486e90d8a569a371b8c2cd914f17c2185489a8d1b23ee30ac12482511b2a1bd28fbd14f0b3647dc6c386e0a3ef093c12391f69be7305c6f990b8a29f453c3714e85885e1a1432f514fa29e3a142af8be11e2d453e5f0816302d23a142af914f0c2a43c28a7c6f71c5a0c743788615188d499633a9264a4ef43c46238d330de13a1674286e2a4eb0ad48204f2f814a3cba918c6ed036a394489f9230a0b344bc15a8666a4b3496437a4e859d0a1bc40b4816702c62f840ad90590dee0c74716859f0c2a47d42f9855b0aba) (q (ReplayFast.packedGroup 6 0x47f263dcc7b184135666ac8caaa57b456451a4c1391be304a95dc67b1b2139de1908e769eab04b46dc8f54a573125437b529192524a428f2c4e70cbd4a8e9518dfb23c945e63118cb8a54734e49514c1d983a45e25d8cbb117ad4ade8c091be9c8b075472251b58dee0c748da4b8f971e349295ad1eb216932b64888feaa54724a449892a319594a9e9538e16a56706d418e8b8aa5634354957c6f1046e015494e4dc3a3a2370a956ca55045a295a91acfe1246a32aa950c92925421ba25d6c9e51ba12dce37886ed036a3a3c89f8b7317162eb2948cd3925214aae69c8d58a55308a484052a788f6486a6e8cbf11ba14a961f78ebaa54324447cf92a0a547244472152a1995648d47f04fdd84a23f7294fc50d17d53a3e37881b5063a3a3a94ec6f1036a0c7475c529b826e04d470952998de642b473c52979e9617ea94acf7908660aac32f5293a0420adc6cd5157927e12ac3734dc3a38a370c8ab5291926232aa7ddc36d1f7533262c38cc8a51f06d40f25191a3223c928eec6f505b2477279dcf7904863cea6f5c6eb077637aa946d0f721014a2e08a803f1cc9377682a89131fd52e264f28b88986f30dc6ee528993ce36f2943cdc921814a1637a8e710e9a39aa894c6e30c2a0eec2869128a50733642f491a4a503329c72190f7230936166c286ed1bfa1bba630cc610ddd49666f991529ddb3c045b088c49b3f235c6cf4ffd9ffa390a6e8d1571be727c44fc521f87763c5a86acb5b183d3b1637681ef1d89376e77b8cd89c5f407c27c8d4a9ef703dc6af50d784662e1a6bbc343049a0ab2742c60522293d7e3038edaa4571bcc6bc922aa25b3f848004f019e0246248aa912d1e0532ae48886e71fc232ac6fd89291c8544968928f5e9ad73fcc5fd4e4186520cac82b4c13a312413464a4caf9c8641346534c35874630d28e6c5dd239a32ba8d7c42d235d303e6078c131c8140a68ed90709b1b1bdc1a18d94a4173c0c7214e739ce61cf473a4fafa2822e6c7d74f8f8dea03046f28f8e992b32548c49155225a47226cfcf1f11be45545b088c52391364e6548d391c1e231263ccf1518f1488665191db1e36415491051619946476c78d9071244149be93786f4993f3c7c64f5157942a455a8dfca15237d454e50a91529e43284c8df4f859f0a3c825f8cf8513fd41ee83d8f20971341ec4ff4cad929232b2655c9491955316662c891ea12f31644904c8998b23222799cf33123d476e799892099473ccc644505ba0b6328a653d05b194d32a682d891c9e033c046544f0f9e023c3a64acc951951343606c8d0ca4bb121c92e4d039a061baa7a7d0df1e9d314662886f09f9b2f0c7e64d79856e35e282ed05d0dd5498e35d92629b2f413c6cb4b5b839e2d6a772c0d71dc9343e5de8d0ea08b411437b4ee7846a3b9a8f8c61523e12fce5f986ec96b3039c5ac4fc3978e3f0a8ebc615219617f28f3d0cb23e93fee46f92352311356e6ad86eb1ff6105c8f386e29ff7356c4a988c519423ccc6448911123e3c6c634918b1fd63c047fd4ef98ade366a6adc857192a356c3718f0f1e663be4488891f20aa3c748c58cad12aa475c6df8ffa9ab71bbc68489dd0aaa356c42b8c951e1e3ccc37191db046e425c3728ffb006e05f45c4892117e2215c64a90970dca05f401b91db046e458437180e30576364c5cc8d9f1a1227745f090be9b3f367c905850f085e36325f8cd9b0de615bc8d38bf117c240a46c38d6b0b4a16a477190dd0de92fc62aa8bf10de606d43728d9b05a23a146bb8dbf0dc2435c3724d77970e1bd467a81e503de32c487e8d7701c23dea5f8c95518d2462c4888feaa12f458468489dd1ab6215c64a86e322e636fc6cf8be1217d476e68489dd0aaa1b8c37885910c063b6a8b0cd0913ba356c37191610b36476a8b0c5551b3615bc2cd8edaa3b734244ee86e323b62f8485f51db9a12277437191db0de208dc154829d06861cb46ad8857192a45844aa9097006e05f45c38bf11c5e376c37980a921aa1bba8edd1db190931e678d8c7897e33c3c799848d20a62fc446b8c6911be462c90f8df2a1ab0d0c67286f1046e073484b82bb006e32c40f281b50de545865f386e29b1b073437282bb1b1a2e1c5ba916121a9367e84b8b9782fa2e5a84bc9551e1e3ccc461909717122484634918b12223faa6adc62d0c5e1b8c68489dd204e42fa910d18b18d131e663c8c68a2e7106c898c6751aff15543304df3924241c278fcc951e1d34266848953193a2fc47998f011e1d34266848ca11e663224488891f1e363c7c7f58f01212d415637489271bf649fa91acc7f246a41546f94e19875a1b1c70c4ec58362378a684c6ef1a123b144628d7f118a44c437b9173118a230c9108f011e1d48865b08db90abe05f401b86e3077648847b286f2a44333d465b86f10c2a311a8b9c6e922e61b9a6bfcd7f244224845c48f1f12223faa6bfcd7f1e663c047874ec592aa32747628c891e36244448f4d09918a3c047878f33191234246ad86ef1186367c15d8dd11dda34226e8c6f70686374412686f29ab72d844908f1b1e3e41c47f58913090e231427c917507761b8a762cf331e023c3a5f8cc891e36244448f52219e663c3c64a8859240a1b9a898c6e71b7e1b8a6bfc921171241c478f4b899912248478d4eed918a1b8c6df86e69b3f1b9c6848d9f118a) (ReplayFast.packedGroup 6 0x37a432d803703e607c46e690a11c2a1ba472e913d1b1e396c1328c4b1c82054c5c88cfa9ec31bdc8d1921e9e6f412c79b8ac8a5bf2a9c96f86f2a353130c26285caa1df483437986e30776344430a8f510dda311c2ad855d16de43bc65c91a91aba3d8490686e30c2a0eec623855b0aba32e47a890ef16de46a47588f6b1aba459c2c38ea7219a18142ff92051ede3dd46a68e090a0e37646eb8c1d18aa312c6a185d51a7a18dc61e4f618dca0b2401b8e371ec242147e651a9a41a1b8c30a83bb188e156c2ae8cb90b0e3d4475390ef0abe433430386ef1a221bb437986f523520b8c8a7920d0dc618541dd8c470ab6157465c8f82a29f1b9416480371c6e39fc7b080a904ca2eac6f2914f22421ba295ccfc71e62320c79dcaa70de61bd455c8d2125d5483e18e920ea4d71bcc18e9098a41b1bcc906926b1e76093495c526ba4d648343798ea51ef21b9437886ef228e4b02906cea5241a2ec493586e50dde1bc437992c10dc6452c7aa91f50b3a16647bf8dea97631b8c30a83bb24d61b9437886f30dde4b042aa90f1176236747a58b8f229e4b2a5d8d26b0dca1bcc3788ea5241a0c7437183bb0c2a1bbc960855521e22ec48fa859d0b32317c624912f1cbe1b8c93586e501b24b2a72fce5f1a1a4b2a906c6f7092a483279bcf2b1e62292496e8c8322863ce48258b5b1596347432a8b95249e3cda8a5cea523561b8a5d8c6f10de606cc5d84ea5a4d61b9437886f30dea1b8c75282450dee1bbc5f392c09d4b49ac37286f10de61bbc96086e317ce49ac37286f10de61bbc96085550dc618541dd86f50dee0c7475286e9065a452c8788ed2a2974b2c3714ea5a4d61b9437886f50dee3b24379831d0dde4b042aa86e30c2a0eec243850d075a3a948a592d7229e43c46ce8ed31e96330426e8ed5171e3fe296bc6e30dde49ac37284870de21bcc96b92c0971f1bc402b8b8f20d14bbe80392eea4d749ac6df86e29ac71bd406086150b363e3c6b191eca5632d5c3788cb32561402e0738b570de2431c65992af20ed49ae27c86f10de61bdc18e926b049a1b8c1dd900b0dda08dc15a8c5d247a340437782df039a108c5b990990406080465991e924e23db405d8d771c3e0be494f4d01a40a1ba2805c6e324d61bdc27c900b06863402805d00b24d61b8c37986f12272167c8fa500b8dc6481437452dfa5be402c7838b9525ce3472826d04d173d434e5ca909d21a53fa65ca8d1ca4cb2e54652504b9e56292479892dd20954a763788237253949ae37986f10dee0c7421186e30776185493592650dda08dc0da8fe90b3e080c10090f10dde157c2ae855b24b6419465c8ea319662d646158b6f0752406c6a14fe98de61bc4371926b24ca1bb411b83bb08461bdc74792b3255e1bbc7f4912f189215742ad8cb91f05406e7128e9318a2406a935d2050dd21bdc1dd8f6f0c2a1bd491f90f10aba156c65c8f8296b32d6486a4fe98de61bb40da8237063a3fa47d790c3806607d473d4fe98dda06d47bc8251215a3fa48614c9f992a413464f504b9e6a320c8254f19975a279479589f91e623cd45ad8ca5172a3c1c569914319063f1c78c8a57149217a49354e6b9cd602dc853525b8dda430c5ab912f24b54bbe6e08b94a5d32aac97452ed8de2015c1178d24a14f308c11490a69f673f1c7988fb2a5d742bc82552e9954e1bcc96f900b1e0e2e5465292e798764b9679c90af25c7348455b4f37a2023c1c555900a9c032aac96f52a59e5629247988f191e6a320c79e91431a3a2b4c7838f0aa54f1b9470b92a725493c467888a5f1c01455646f91549e8b3d145684c9199223cda970cc91158542be8578f36a5bf42bc56152dd949e298a795ca4d1e553c665268a629947328c78c4c8999123c6278acf151e313c6e6448f1aa3133c5478d4f3d960e3cf2786cb071e193c2e5838f0a96b72c2479e502d96123c325cacb091e1538966798e2498ef31dc6104e738de60a1c7398b951fe947362ec91cc9fd3384c7f44d0d9a1a1b92959d2b30de14a8695086e69e77093479d4bb997722eec8165275848649d27e6cbbf1f994b3e19d92cea5974b2c3754f7b83ae3dea82dcca920b52d5e5ab8b5a9b87370c3774ca99e0232a28f6d1ed1cd94a2e01b8287050a43649454f718dea03047fa828305c63e6c0f881f51ee249ba95ac6f505c64ad25d8cbb1214d44b68968a34993f327c8c4529f9b9a4a7a916cd3b1e51426e37a825521354a3e164928ea54f385c23c92a6a3db355c8f6922c9eab0d0c7aa52d7a3ea167496b91f4a5b71bc411b81b503ca4b66658905700ae457296bc59918be37a296ac6f51ec6426c60f52d38c2a0eec7a88b6f188d4b461dd8615086a197421b90cb0be52d8e5b18cd89fbb3f743794ee5826a3b9291ec6ed036a48f2967c2b3064608ec75452cda1d23b0a5c0cb811e913ff67fe8efc9d4b121c2868ea4a59710bc6f54b658c2218042fb51bf8dca1bb41648ec51cbe00dc9458cb11ff202047bb4df39be646fa630cf0325214a2e658928b18454b164988ca9258a34e25b5cbcd16da2e927e1c93f1f8624f25b6cb6d16d631825e6cbcd179e36125b1cb6316ca31827d9cc8316123eca964d0c721a94b1e6308cd8a58b48cc8d052c3a0fe4a42960c6ed006e08dc0da8f5d0e862fba63dd0cb18f542c658490b0a57f432c93c51fd97d6))))) (q (q (q (ReplayFast.packedGroup 6 0x462c78e8aa714d23c0448d91cf2396277482886eca397161c8d851bf848a460c8df91cb22220ee42ae9162a50f3d8c37186f50dde483437592870de23d8c37186150dea483437583ad24aa080c1009077218206447ab8dcb23262f8412b91f92492113c90a4f579eae1bca943c6e90322430494386f29eaf230c4238aa70dc61bc492a859f1ec61bd4122924924f248343758203040241dc8608191075a485462586ef05c62ecc6479285050a2e940cb82811d960bfc4aa88571e3e32548ed9055231648844938dfb14d228b45208ca9239e3e1469d8f570dea348455c89550dd63f6c4888f27194e3cc477e8f3513ce37448588fc715b6320c93a8f249eaf49f46a552558de648343758f6324aa43040c6819703221b8c1d686f10c2a1bbc37a82e3048a0c747ab92491c5a0c9c90a859b091a403c6259207191e30bc9428f9d050240d292ac6e31ec61bd4377920d0de64a1e37580d90dca03b4075872b01ce03bc3788615250e472c37691350aaa19d492a8d7e9ec73d8c95f86e30dda18549264f25a2863c9488d52bfa41a1bac09a86f50de21bcc122831d257e05f46439265040232cc6c392110056065c74390d917ae0824105903ca4cb483437886f3063a1bac371812d0dd244149328bb91f314996932920d0dd64afc0be86f323c21bcc90686eb025a1ba4378831d220a3d8c37686e31f2a40fc7cc4f959ec61bb490686eb026a1bd4377813724ca1bcc12292bf1f2a2b6c42b86f11d9205f451686e3025a1ba41d689110c2a0b8c520895524f22ecc5d28c8f14d237b442392510dea1bcc6908ab9154e1ba46fd89271e2a276c64e8f1f1e6641548c5907b1a762eb47958f311e6a1bb45ad8ca5172a3c1c569914319063f1c52a90f913e23c628f0d1e1025a1ba437a86ef1ec61bb42aa86e30c2a0b8c7ce8f4b0bf53e6693d83fd2195494664f92509f2b384c7ca4deda09e1bd41808e111d962f8472a8deca57f1bd437982450de24834375812d0dd23d8c09a86ef026e1bb42aa86e3075a185417186e50cea4afc7098f990b3e0bf41008cb323d6361c7bd910f216a315c6188c0b1f713e6690686eb1ec61bb437886f3063a1b8c09686e9220a3e62605cc0b207240dc6078c051d5d4afe516920d0dd604b43748dfb1222249c78a89551ec6276c64e88c319423ccc82a918b20f634ec3798aa70dde1bb45208adb257e0c1c8a48f0124a1452653486f51a422ae45d68f2b1e623cd45ad8ca5172a3c1c569914319063f1c52a90f913e23c6295fd20d0dd604b43748f630de21bcc18e86ed0dc644147ccc6e50cea04b437483ad209e40fc28b8d2724f63e641fe92bf22914a36721928d195d39ae8138e109f3b1bc437a8245063a3e745d991d5191e4bb46c48e6a9ec7483437581350dea1bbc09b86e30c2a0b8c5ab90d519ea4b247b181bd0de2161c3798ee303560bf41798e6f05020a0c9698037059244348678fa31aea2f848db926d0bf14b4e90686eb025a244409a86f50dde04dc93292c90de21b8c86a86f31dc63c3c79990550dd237ec4938f1512aa462c78e8b5724ea2b6c6908aa71572230c78092511f0a27c496950cf83e208cc0f25265908e48343718ab90dd603bc06c80ed15b62a9c37a86f31a422904377812d0dd237ec4aa89111186328479990552316249c78a8f1d24ca1bb44ed86150aaa1b9433a8bfd01d604dc83b8f63219e161c378831d0b3e06b474889f120f628b469d8a691e0249444f28bad1e323cac94190f71dfa215c65350cf8c2a1bb42aa86e50cea2ff4375812d1222230c6508f3320aa1ba46fd89271e2a25548c58f1d13b641ec5348adb026a413c52090cf1bf2180c780925113ca2fc492c8f271e623cd45ad8ca5172a3c1c569914319063f1c5d68a2b19663fca867c6150aaa1b9433a8bfd0dd604b448888c319423ccc82a86e91bf6249c78a895523163c7483d8a6915b604d452086f1145a32cc0d6831d1a763a447ce91d513e23c0411792511e313fce18e8f9d23aa3fcc2da85b30b6e433c74c4bfda26a495a932c6f50dd604dc83b81bd01d63d8c1718ee305fa042c7654fef8dd237e45208f071fde4994803848d0d7e1a9c5fe8aab1c0636146664e1d84162f5a932d02d24c9335e5d28ca8a23728d4977cad3149240b48808ca515564bba8dfc587249216c48ea51b58dd604b40c886f121823acc0758cb3255e46d288bccf31d25481e9039116a5a344d462250ef844a43ba969cdf9148232cc5158d3b1e4e4b4a645d02719154b4e8c18df9148229a47988f351e0249446e18fc71906450c5698f07187632945ca8d11a26a4442759c6eb01ce04d486051158c0a140488a52138cea15549095229846e1bcc02a805721a333d4856926a98b71a9c31090a51d11338e3728dd709fe338c72451cb863a32cc8e54f1389ae3c4a7b0d10125d143be0da831d1ace08b461790eea5b31bc40da823725b143be6bd8fae9fb7295452b8225045a3f6a7dacfb51c2d4a0e4ed86ed1e4a28d452492dd1906313479a8b5b194a2e547838ad32336440475b8a5721f24a0c79f4f11908e3c42943c6f10dd62d5c863900b250d4ba655392e8a41b483487786e31ec21bcc877920d0dde316c37282b70dc618542c390d105be48a41dd824d1aee3acc68885f925a64b442f98337067a1bb48df86072236335c2488e1d1c6e) (q (ReplayFast.packedGroup 6 0x323c62592849d6f1bc418e86f5048a48343758f630e6e3adc5fe859b0b3e33da5fec6f5048a1bbc1718eb719d2323c9068bfd0de21b8c30a8bb3201e353c25f84c124fa1bd412286ef05c6379414180c1065a3e6c90686eb0322230c65086f1063a28b47b18a6906860ce419f8737148225547c68cf921e63eac81a8911203e3f6c1128f332312445c7278ca30dda276c64e89f11e463c0469d8feb1e4e462c372841b238e31c288bd08504ca445c76051c793e2471a75bc8c319421bc490689551d6e215c64a91db244241548c58bd10b3649f25e8d20d0dd601cc03a8be1145a1bc437183ad0dea3d8c534834315b618543778a410bf238442f989f1205e3d2c37689dd0abe156c2ae8bd116fe34ec6fe90c7036a419482f8e25238a2d647d8929d1e563f1c1828fb49d6f2ff4378831d0dea091490686eb1ec60ce419f87370dc6185437782e31f1a3adc6ab910523d6167c96c86f1063a48343758eb7220a167c37786f5048a355c8f582e316ce3f3c36286b70d7e2ff44618ca10dca28b46fd8d211ec629a41a18adb06720cfc3718615157225542aa85fb2062211c30086091e0235bc8ed922120aa462c765815710ae325c65491cf1f0a34ec74a86f10dea09141718ca3017a39b486c8e871e9200cc95a4e9593b63a5486c8f4912224ad461790489d2b04347fa4ecba41a1bac7b183430aaa1b8c30a86e50b3e17ec33a86ef0dea28b4534873719f2407c7658245194615c405e8e95210a342a765ca41241a25544618ca11e02476c82a918b2442244448d91cf1f0a34ec4ed8bad1e561b9420d8c70a5b31bb411b81b519464b6405e8e951d9639b47cd8261191e0a0c86c8fab1bc6353c0f3822520d93ed66418c4d1e7531c680f86e50cea2b6c520920d0dd631c45538fb525713ade37a920d0dd61bbc75b92ed1d6e2ff49068955118632843758f6306861b8c78091db0b3e1bd42cd8cad231648842ce86e50b32373c33a8cfd067e3e3419c82450de20c74769832721e628b46908a6915b62ae43778a411222246c8e78f851a763df465189db13ca2eb4553904b146a46044f889f8a5db1bb46518c2b1772432a651c6f1218e4ac27becc2b08a63df275bd20d17fa3e3437183ad0dea09143758f630dde0b8c8ea92791766323c75b86ed0aaa40c465182fb060a123476592ed18964ad48ad8ec69947483437586ef1ec62ff47c686e323aa2ecc6478eb70dda230c650920d1ec6244479990551bf6249c651895523163c743718bb3191e49e48ea8a2d0dea091430a86ef05c615542fd90311e02246c8e78f851a762d8c17c8ecb189649ea5b1caa7241a1bac7b1834317fa3e34378831d145a1bd4690824514d22b6c19c833f15722904769832721e62d8c37286751d1e15c42f48fb896c7276c4f28bad209628d48c089f113f13ade37886f5048a0ce419f82e3218e08dc95880bd1d964a1417c8fab044a3a3a5fec911154e28b490689551186328437a82450dd603ac37880e719660c747b187370dc618541a186e50dde402c376867501de15545fe8cf71e0248844ed91db195a462c83d8d3b1a4229a456d8ab91482246c8e789e5175a3cac8258f31146a3cec6418fc714aa295c87c85e9234a46044f889f8a09327c44938a411236473c5d68f2b1c863bf48248a3514924b746418c4d1e6a2d6c68e8b951e0e2b4c8cd91011d6e30cc5b18f3e9ec71bcc7b1920d0dd61bbc8e586e9213606447598d871db21bd48f790c120ee2df469e9075065a030494386e30c2a0b8c1228ddf18ca33a465f8c2f191e448c68386910bb6331c8378fd0a3971bcc8e592870b0e3d8c37186150dea1bbc90686eb242a372c7728be100e6361c8db85f90dda181c01b8cf503563d6a90ac6f5048a4a1c371884714d248343758f632396430442b8f1f0322249c0c681971b9a37ec2c38df90dde0b8c52089550dca230c64a91db244241548c592151aae2d9c66792491da247ac7e78a2b06320c5c76b8911195243cc65391cf1dfa3e144f38d3b1ba23c9c7e38c83189a36f47178be11b0e46dc0de8ba717461bb46b9905704be378a6deca2b14d21bd46de85870c2a46c26dec6ed13ba49d46de8adb23023fba90ad20d12aa1bac7b191cb2182064442b8f1f118632548ed90552316488437a8d21250e1b8c4238a69075a161c6fc86150dde0b8c55c8a41242a448c8ea8c4b191e4a1414282871f9e32a48e78f2117c246dc2fc86ed13ba35c493a8adb154e4142790d20d12aa1bac7b191cb2182064442b8f1f118632548ed90552316488494386e3108e1bd41d6921518961bbc17186152246323c9428287050a3f3c65491cf1f0a091476583270b0e47543728a69124e06340cb8dcd1bf637e45208ed91c5e24440c08ca721e63bf44f38bf123be3c9c79085870c2a46c2790c6ed13ba2d5c93a8dbd15b646047908fc7190631347f78a2b237e16dc2da8f051d293fbe37a8d211bf22ae45208a35149244048cd8c9115a62a9c7f74ed78dea02f474a82631fe9472e379920d0dd60364372872b01ce4a1c37191830b0e3d8c30a86ef0dea0b8c12291cb21360cb46748d87197e323c7158bb31a9e12fc2608ed71d860fb42d78b6f1db5472e94386e30c2a37ec90686eb01b2230c650892719461bd47b180e701d603b48df8a2b1a422b6c6fc8ab9148225544888f3320aa) (ReplayFast.packedGroup 6 0x64409690e71aea31245f08421242542ae30a859d1c21372637886ef241a1bac6e48191025a42ac379831d24fe1bb45ab8237036a46d481090c31b0208041018cb320ee2d648568eb301760be45f58faf19623a4c66d8e7a9b031bc437981b5046e0c7495792b31d2242b47d751b5a41a1bac6e4812d21ce1b947b191b50b3a1a148af51b5a41a1bac8da927f0dda1bbc5ab86f32156372409690e703221b9437186f11ec6360417c8201040632cc83b8b5901762fac6d98cb11a7a350c94e855f0836312294ec6f10dda08dc3758f7719b64a726c0d20d0dd646d493f86ef2156372409690e70dca1b8c7b18d8107521a148af4d818de61bac09690e70c2a350c6c086f1063a1bb40da8e91044a08b4114823725664abc19c833f025a06442af8bb720ca308c74f80b5029e323c68d8e529b03106c62450c3a1861bb266dc07d0106336a8dac6f10de649fc37681b5046e483437586ef16ae0c746e4812d21ce064437286e30c2a3d8c75990c1236a360465992b101de166c35d92af25663a4461681cb049e38243338de120663d645ea8683214a2efc195922f1fb2421c2f18c3721dd49fe90686eb1b9204b487386e51ec6155433a841b18913fee49490291ff649fa74fcb57215a1bc40da82371d1e3a7c1148c26a15748343758dc9025a439c37286e30dde18547b183ad0d8e409467490270de642ac7a592130dda2d5c90b8c290b3a122c8ea8e250be6157c94e52139c22484c21390caa53b1bb437881b520ca4a7290bc6f10dda1bcc0da831d046e2dbc6e790f118924abc74792b3204242b490b8faf0e86489294ec6f1046e0c740da929d18a23a4c100822f184f2d646114ce98b323372819c6f1036a2d5c073903319664ac42af8b6f049e33a26e4cf6323561b8a629c6f1063a19d4377920d0dd615547b186e9204a1b1c37183ad0c2a413c6298dc9184e2d5c8658cdd252e49e48ea9027221231ec87891d71c4a3094304836d1c09372609b81350de20c7433a8555204a1b1c1d690ad1b9232cc61681ad204e3a445f28dcf191631246b38e1317aa3bea5f2c6150b3a3842702c6ed075a18547028d250b062f945ed8c190bce3adc1e94de58dd20eb430a8cdd204e389a674cbd523e1389e37486c71c4e3af27b1cf630de53ade284851b0e053d361dc8f4c9ec748343758f6306720cfc39b86e30c2a1bbc37a82e3048a3adc374819101820cb45c18ce91bca47bc6ef8d3d007e3dc483a80d923f941d637286ef241a1bac75b86e903223d8c39b86f505c6091419680c11bbe00fc8f78d3d19d2323c83a83430dc6185437892d50b963e6c8058be1208e17e470885f316f22dc47a58cf69f371bc437286ef241a1bac75b86e903223d8c39b86f505c6091419680c11bbe00fc8f78d3d06720cfc6f290d9050633a46478f9b20ea0d0c37186150b96174c80590471f1a33e420d846916f22dc47d59035203e089461c81e71abe3ddc75d8e81210a01547274f71807e1bd486c8c8f0dd2161c92685d30dda17847b880331cca046c7d582331872079c7bb4cf78abe3dda96ac59b0b3e48fa727ce4f25a9402e378831d048a03bc07380eb201632cc3768cf70cea1a3c6bf4eb7a41a1bac37186150dea1bbc75b8587249a1bb46e98ee5006e0b249368d75032248343758f630dc6185475b924d0dde374c376817d01b2161c37a824506720cfc1718d751f1a39545d980372516435c7d54bb39766355c0868e6ca4db1bb45f080731b0e17e467a81ab24d9374e3718eb72306483437586150dde374c84d8d4f17c2361c8b78c469a9f3adc2c386e30c2a1bd412286ef05c6374c6748c8f1a9e17842ec85db075a448c26086c50d6e46a461a920d0dd63d8c19c833f1bca436414180c103224a14372924d0dda1cdc7c68cf91f56415c80f823318723c4c0f48c25021e3ea45ee8bd908360dcc5ff8e9b07ae3f026e9d20d0dd63d8c1a186e30c2a3adc4aa91830dde374c6ab8d110c2a49343768587075a1bd412282e32592375405e8df09a2328ac6fc8a41249a1bb44ee8d091e1e230c78091db20aa462c83d8d3b1e4e3444488891b239e3cea6e9d20d0dd63d8c1a186e30c2a3adc92689552306161c37a86ef23aa37545158df914821bb44ee8d091e1e230c78091db20aa462c83d8d3b1e4e3444488891b239e3cea6eac615249a1bb42c392c90b6230ac5b78edaa50b1b943718f63241a1bac75b91831a221bbc30a924d0dda2d5c1d686f5048a0ce419f873705c6039c0ac8165250a33a46f292d5191e43648918dd51ba612fc2608b7b259a33da942d20d0dd61b8c37786f51d6e3d8c1a18615249a1bb407392c914563c3c4618f0123b6460c68889dd1a1237e4520895520aa462c83d8d3b1e4e3cec8e7891112353cee4ee8df914d22b6c5208bad1f8e320c6268f3aa5932d5c2c3831d046e06d49648cb300aa441410f85e123a93ade37183ad0dea091490686eb1ec60d0c39b86150dde1bc418e8eb7250a16742cd85990b3e441467b927d0de24b0490686eb02fa03643718e551d7a2ff47a583fd1ad92ff637892c10aaa0c7437a824517fa409c5c78bf517f235e47df8f8b24552ff62278e22a50b483437586ef0dea3adc7b186f1258215540be80d9048a0ce419f86e30c2a0b8c708903117c235d472a8191180e2ecc6ab810d1cd92ece1d68bb31d7a))) (q (ReplayFast.packedGroup 6 0x3d346108c2b1ec644244948dcf1aba38244ee8d090dde37f44f88f231a8617842ec8c5b1e1e29a456d8b571bf229044aa88c31e0240a48c58b7f23be3c9c72b90210ce62a9c7989229145647147e38c8325be2aac8808a49146a40047d689311222246a671c5ab224d483e376803724d94bae55b8acb25d548a637986ed196608dc914920e9caf30841f68dcf1aba382472b91150d06338a759cdc9241a314c2c386e31ec61bac09681911d6643046778c2d19ba361c6818bbd1aae3af45be810b1b652ef63718dc91ec633bc3118bc1177a2f0c298855b224e35542d58c4e99df48343758c53025a06448608f6319de355c3638e271a7a042c6d94e279bca1bb44ee8d09241a25543758c53025a064486080d91186439c6e486e31e0232847b18cef0d8e40a48c5907b12521aec3618a690dca3acc2c38adb0dde2d5c6fc8a411a86176471386730cde1bcc553917b24ce32cc5158d3b1e4e3cc44888f0113ba246c4988fe1175a3f1c64192e9220229248008a349c4f37249068de50dda314c2c386e31ec6350c2ec89dd1a122554375812d0322430406c88c321ce3c046508cef0d8e40a48c5907b12521ad435d86c314d21b940778adb1bf229047138bbf1f260e6c8d686050b5a35c469d8f271222246c4988bdf09fe33542548eff0cfe24fc3338fe10c722eb45538ab71f652f7e7b186c7125248343758c53025a064486080d91186439c6e486e31e02244448d89311bf229046f286ed13ba34244aa8ca12052462c83d8d3b1e4e161c6a186bb14d203bc56d8aa71e622f7c8ab8fe1175a3f1c64190fe97bf2f7c7248c931b41389e2ec86e51c4e2eec1f68e570cfe33547428ce299df48343758c53025a064486080d91186439c6e486e3108e3c045348ca10dca3acc6f286ed0b0e3d8c5e2861515b6277468486ef1bfa2d5c6fc8a4112aa3f546778d3d07520eb4814918b20f644b45f080731b0e17e442b8cf50c0e44ac81086f3154e06ac73f807b10d2325c9488e2713ca2eec5f8925918b63c9c6008f31145647147e38c832002484a895c6e522562eec3428e56a25b379437689dd1a1248344aa86eb18a604b40c890c101b2230c8738dc90dc63c046508cef075a40a48c5907b1a7a47bc55b892907523d8c2c38bc514d23acc56d86ef1bfa2d5c6fc8a411222246c498912d0de62a9c7138bbb18b6354c2e38d489aa7354c4f8852f16fe477c7938f311f8a310c51591c51f8e320c8a192131e7240045ad8fe1194a31fc869512d8dca44ac5dd86851cad3f1637986ed1bfa33d46008a2b238a3f1489652138de64ba48808a49146a484c515512b8b0e18547a68c2099df48343758c53025a064486080d91186439c6e486e3108e3c045348ca10dca03bc7598de50dda161c30a8adb13ba34243778dfd16ae37e47b18a4112aa350c8918cef13e23c8c8958bbb177e40941f689292052462c5bf91df1e4e38ac5f080731b0e17e442b8cf50c0a35c437991c5215a06ac7e38bd519062ea46268cd71cae1a0c33f8ce29c571bcc90686eb18a604b48738f630322430406c86e52256409449488c31b921b8c7808911123624c46fc8a410dde37943768dfd13ba34242c389f11e462554650902923162dfc8ef8f270c4a2eec6a185e114d203bc7598adb16ae38ac7e18fd91fc242944f290011be63f1c6418c4d25d244045248e55146938ae90686eb18a604b48738f630322430406c86e52256409449488c31b921b8c7808911123624c47158df914821bbc6f286ed1bfa2774684858713e23c8c4aa8ca12052462c5bf91df1e4e0fb45dd8d430bc2176430a8cef14d203bc7598adb16ae3fdc5ef86730cde2a9c7988fad13ca40046f98fc71906300c2d68d710b5e28d471a8a49214a3d82601cc030abe316c8968e55945632cc600823700aa483a7d6cfe11f5a45ea601cdc90dc6161c76d512b9bca1bb44ee8d090dde37f46e4920d18a6161c7b189f11e461b8c6a186eb025a064486080d91186439c7808a69194203bc7598adb1bf229044aa91ad0b5a35c42d786f31a763c9c7138c291f26460c67a849b125240a48c58b7f238a3f1c6418c4d10ae44ac254893f1222246c4988fe1200228d4524910125d144ae5208df915b6230c53488470b0e18546778cd722561b941f78e4918063682895c8c31bf229047fb912b195224c487f912d17bd335e810912d1d8a335c498512da0424ba4762910122e244b452450ffa2ae4ba47f090fe9c4f161c30a8f4d18413af693386f298a737943768dc91ec61bbc371920d0dd61ba41d686c718a603640be80370c2a161c67491831e9a3af46108e2718563954379926d859249b2629c6e91b923d8c37186e5204a18542c38ce923063d346104de59b921b8c30a924ca42732cc68f8c009b931bcc90686eb1b9205f406c86e30dde1bc430a8f6325821554909859f21e22f846ba8dcd032237943748bc3075a1b1c75e5213a4261bbc90686eb0de237249608555063a05f406c8c53032241747b28d75067e0ce45f08d871b3a06b47a58e9117163b3c8928e6898a71b8c8d58f629d7b1ba45f090271caa100475e52138dde48343788dc925821b8c30a8f632426372437786f1258219d490686eb0aaa1b8c30a8f630dd2314c8128ce9204e49dc3748ce9204a409c8558dcea4ef31241a190bf24ed484e33a85550dd6) (q (ReplayFast.packedGroup 6 0x155490d86e2a1171bbc6fe920d0dd62d5c6e486f71ab6401437a9083018206441718d211572166c5348a412116230c65086e512aa41146ab86bf1dbe43947fa81bd1fca43045f58e531b6649bc6588d3d006600fc20d810f174244c401981cd056a0d0419d91bd1ee24b6a898cadb226227748fb82371aca36647bb51f78de228ac6fc89f123ee2a9c69d8f271e623cd479e8d1d1e163c1c569914319063f1c8e28b7f23163c048144d999b3239ea841cdc90dee166c37486bf208a18b431790831b921bdc2cd86e90d7e4114317862d24022b6c32d921b0dc548066e486e9221628b43778dfd0dee356c4f88f231a7648044ee8aa7200a1bd46908ab914d229044618ca1241a255478091db20aa462c5bf91c5254a28d480091cf1222246a841c6ed0aaa486c37152019b921bdc374859b0d7e4114317862d0aaa486c3714c6d875231b2620c6b918813ff68b88ffc99c7166c8224d65836a1bca845c6f31b92422c37b858b1aca339c3778ce30c5a48048418f4b235a1b8a841c6ed006607d47bb855f24361b8a900cdc90dee442c2c58ce30dd2401437a82e3241a1bac07586a724021cac6e490050dea0b8c37b86e924de420c24d92d10dc5338e6e4910b0dd2401437a82e3241a1bac07586f70d4e162c90080c119ce1cac68c9019208a3f7c76f8db3191e34f46fb86e30bf6341c89a8ce2a1171bcc6e4900515721bd437b859b145a1bc45208d650dda356c4ee920d0dd603b456d88c3194225543778dfd1a4229a48458aa7218a4a9c4f88f231a76389487482051c4229547938f311e6a3cf468e8f0b1e0e2b4c8a18c831f8e47145bf918b1e0240a2712cdc90dee18bc31690050dea0b8c37686f1036a166c11b920d0dd61b8c96891350c2a0edc90d8c2909360ea4712855f20ee358c7499065037a0a1c80e8edf0ba14a9e6e486f71aca40143778aa714d21bd469086ed1bfa2ae45168a411ab6277490686eb01da2b6c4618ca112aa27c47918d3b1e02476c82a918b16fe47149528a352002473c488891aa18b1bc46e486f7241a1bac862907718524b44371508b8dea0b8c37686f1036a08dc90686eb01d61cac6e486f7208a355c35f8edf0dd206f40608fe520ee3fd46d9926f00aa2df4861825f2115401637b859b0c4240126b2cdc90dee1b9433a920d0dd603bc2aa80ed226218bc6b286e32437409c78b4e219c421bda90ec6e5243a486c953847f1de935d67858d1ca4031bdc8278fe5240238c2873cbe1170d3aa618c8ea898db0edc63652618a6249828f9c6150b0e47ca629d05b1fc141368268f009bcb2b6c7834dc98dc6483437586ef1b92379462981910c2a161c87386e51aea1bcc907c6e50dda469c90750e7a41a1bac629812d21ce3d8c759855b0c461a1488f4eb39d6648343758a690dc637246f28c530b0e3d8c30a812d21ce06446fc86ef1482350c5df9107235a17643028d710de6494c6ba8f65241d494e37689dd1a1237f44f88f231a763c9c36389290d761b0c7878adb241a25544618f012052462c5bf91c51f8e320c62692530cde2a9c96f917b155644045248a3520023f8449889111235494e35d8adb154e494c31c863325d5350e7b18eb30d8e355c371920d1bca1bb462986151b92161c375812d21ce3d340c886ef1bfa2d5c5208c211856350c371920d1bca1bb462986151b92161c375812d21ce3d346108c2b1ec63acc36386bb0d8629a40c886ef16ae29044aa8dcf1aea483c3794dcf8bc2176437689dd1a1237f46ae8dcf13e23c8c6108c2b1c1224a47878adb1bf2230c72b8f01204219cc8148aa7245245ec8c58a2b16fe34ec8e28f271f8e3cc464192df155644045248a3520023f8449889111235350e6a18d3d23de36cc55b80b521c6230c6ba920f0de5438e69e86ed13ba342430a85871e9a35746e789f11e4630846158e090d8e1ad435d86c31aae211c7878a6915b625543758f012052462c5bf91df21c619cc3798aa721524a8442b8c96a5434a844f290011be6347c79b50e3a1c6308268fca35145632cc68f8d289d671b8c30a8dc90b0e3d347b18eb317862f042ad86230a6235546718c4e9d6748343758eb30dc637244238a691bca1bb462986150b0e04b48738f4d06720cfc0c886ef16ae3d8c4aa91231a7a0ea41d691ef184230ac7ea8d75241e1bca7eac3a9184230ac55b83ad1a7a316c2c38bc50c2a3f5456d86ed1bfa37e452088c319de40843798da5145632cc11b92291a3e2ed48684da58dda27746848f0f1e0240a48c5907b13e22dfc8ef8f27154e3cc437991c51f8e320c96f914315563ce48808b5b1492347451a8b9520023c1c9488ad315922b2c6d282951f02215c64b4cefa1c63082891c6e3241a37943768c530c2a37242c386eb1e9a3d8c62d86ef16ae350c89185d919de2efc61483b7230646b42f986070c0a35c42af86f324da230c06c803705923d9c73f526d9b9237e45208de50dda277468486ef1bfa27c47918d3b1e4e48343758c53025a439c7b189290dc63c3c5348adb12aa3c04814918b16fe47147e38c83189a49b43378aa725be2aac8808a49146a40047d689311222246a936cadb154e494c31d863525d533be6e4920d1bca1bb462985870dc618543758f4d03221bbc6108c2b19de00dc6ba926d0de533be371920d1bca1bb462986151b92161c375812d21ce) (ReplayFast.packedGroup 6 0x3a3614382891d1a493a7a3cf47205a34745ca92e31b813c6e8268f1a9957425c78d504da09a425a78fcf1f212d4aae9558caaa41b1a149064b819f8e46e46fc8b80a2ff184c8bf5179a2f2479295ecbf71f8e4af279ec55f246d477e8e291df1e622fdc7f491b91492427464190f91e79309646191b2a5cb3cd464192e4a2ef45dc6048c249aeb3cc46f2cc83215d4b968a18b5b1bde2e5468e4d93a56e477c7f48f31145a3cd46fc8d92a55334ec8ff8bad14aa295c87c92a925214af66418a49189a3cf68808f3d0de5406680c86f6a5134a2495e4f3d954e38027a2cc831c014b8e56792e31e8942be8a190af1e79380670092e516b6379468e4f3d9e7a37bc6ba4f758cce198c2ae8d5c98e70fac8be4de5972a37bc6f28d21156e3fc26d5cdab0eb231ca733cb6d179a399a65cc50f19723dd2609cb7f1ffe4adc8ef8c131e6228b479a8df9216d365e64191c322863fc45678d9698272fdc8a991b91825365e79c8de51b2d3fa695b8bf722a646e47f44b81945a2fda6cbcd311e123472845cbb922213e967d28c2507ee134a885cacf1b81454e520915298273cc479a8c129fd33cc46418fe8a3e746e48f94d939f8e2d6c8f9cc8323e634727f4d143215e44646f78fe8a16f3f1c609cb5b190632948f9d1431bde2e525e4cbc9179e47ca826cf0f209a3bb278fcd9f1e3e304a816cad5205930ee56a8c3a9bcb2b546f24dc195aa370288ccad3205935665698c3a9bdf2b4c6f24f2b955a2af27a3caab1e8d34c656d8d3096b72b6c5ad4f3d95b63cf2784cadb1e11477e8ef8f2aa2a7454c7954d3b9a763caa793d1df1e4d3ca68a98f28995332a46f74d399a7237ba8acd159146d46068c08a369b7736ec3774c9f993e3562691cd230dc93a762438e9ca0cf419c88c5007a00e1bca600cc010ded39ce73986f49ca3394485b516d868645b27fdcffb0dd1461e09491869883186c62051158ce6445264fcc9f1b2538ee3448e3aa2db094c60a520984a648225c9d0a517254aee83992749c631bdc353848d1c61446688c8ea0a033165c80c4c9f993e3bb260ac1cd24114bbe37a8ab91a423cd48a18a4125dd410e15b8243208530461e48bfaa103440484091c29a6b1bdc6228ede98a747145d68b6d179a45949484c55995224c2803c6f51572348479a90069baf1bc46eb8c549beb3bf46fa91b29ab335647078df5118a314a875c6e9074a13648754e9d8d8e100c28590b898ab315474e51c39e82470a8dcd1b925b9478e8f186e8a1f71ba461090fb07fa34d28eac59b0d7e4752676cced0dd142064ed86ed13e21bbc52a8a5721f208a42f49080a3e318e431d91f09ca31bb415a81cd036207bc7284ddb83ea376a604cc0918223052691cd2325761c0a60ac6f50a5e30548b64ced894233b2906cc8d18c5482e46b920a9bb700d494751d3885e19b434091d2a10342048d28ddaa4171b944618e0f2415401e3798aa71a42401a970caad25c13bb67878eec9b471bdc2cd8da29c631bdc35f8e30a0a7425c8384dc98de6372437b9053241a18b437191351b6d48366e49053241a1bac8858191211605f406c8d1919ca365c62386150dc536de6db92d0a0a71bbc8458dc90dee1bc496085550dc6414c316862f2435414e37790530dc6422c37892c10aaa4834375910b0322422c0be8dc90dee40142cd8edf19c642fc37a90311aae2f840608b80a0a71bbc84586f1258215546e486f720a618b4317921b0dc5414e377908b0de24b046e486f720a62f8485f86e2a0a71bbc845920d0dd6442c0c8817d01b2372437b90531a8e33e4094812b200a064406c86f501820b8c796859b1b1238e47c78e71048e06ec9114e318b1638c2885cdc90dd2442c6e486f71ef218bc31686ef21161bc437992c10aaa486c3714f799b923b7c374508ba1163724802508b8de637248458f791e1634646e4908b1ef23c2c37b86ef1e1a1ba42c5920d0dd6064437a80c10dc61d2417186a721ea39c46478ce7203238f48278db31a7a44d476d8df72406449a786cdc922163c2e37a908b04863de43728f0b0dde1bd4845874905c63c340608dc91ef2338c6ab8e710376323c76f89290dee166c520920d0dd606445348a2d0de20924123824315b6348455c88c3194225546ad8b5721aa359411b8fe5185201544888db30dc6215c69e8df716fa44d464a8d071a4a3ae4814891b0bca3dcc8c58931174a45c455384991fc22dbc8938f851db634ec2b5884713ba325c94689e5175a3bf48c892a49e1745cc3765191a32228d2786d08b1ef2372476f86e8a117422c379513383ea44ca803caab15a6401c7868dc11e16347276fc6f70d7e338e67186f6a117372437b908b0dda155476f862d0c5e486c3714edfa1161bb42aa86e50cea372480286f50dde0b8c37b859b208a1ae43598edf191e106c8488d1508a2113467586e324363b6c84486010ad233546c8508b9b921bdc845862d0c5e2fac56d865b24361b8a5f5d08b1b921bdc5f586e318da4b425f5cbeb13ba372437b908b154e18bc31686ef1bfa356c80286f5210603041718d211572166c5348a411186328490689550de228b411b8d650dc64b4490d8615075227c42af91ed1e4641941438f011a763ec48ed8f271e623cd479e8d1d1e163c1c569914319063f1c8e28b7f231624447f54beb9b921bdc845862f0c5a)))) (q (q (ReplayFast.packedGroup 6 0x235c83f92911e1e40a48c589f113b62dfc6298f1b193a41ec52092a9125215545348aa71e6234544628ef31222420268acaa71ffe18243008ab914d2106c68a917b122245a47338efd237229246419143200e44048e190f9258d40568758955179a276c3768dc911ae1b944618e0f19422e7c84b8cab193a1b8c7818d39231641ec80a86f50dca40fc3798243154e42fc1db8c3f1c1e2ae42cd8a690aaa106c33a8c41190a311469a8d1519c63b6c51686ef13e24a4490e8d570d6618045d690e51ffe48b466a8a411e62404c7e391d9207540565e686ed0dc642fc5f090eb0dea25541a188570de60c7480a8a411752080c8398d4712222a9c6e488d7118632843728e0f173e2f3437688471e064aac37a8d2113b632ac64e90971a72462c83d90bf076e40fc61f8ab90b3629a42aa841b0cea31046428c451a2a3f9c51686ef13e248745d68d3b24763ffc7e38f31234247645fb8c831e6a3bdc66c914323863cfc7f88f431b8142064ed89f11ffe2a9c55c8e672372292464191432102401a875c6f3179a1ba437a859b0dda43ac37190bf0c2a3d345f083b7253634d2875c6e91c761bb45e686bf0b361b9461f841b21d61b8a94dd29b0ddd2f363768bcd1b5e41548a38555085e18948768d9d189215b4371902b23cd38b637b812d1c5a167c8fa86e2a0ab1bb45e686f70686415409686f31a66167c8fa86e29b5f1bdc82a812d179a1bb437a86f325aa47d437150558dda2f3482a85550dd21b1c2438daf22fe10bc8e98dc90dd241545e68d450a1610bc7eb8e9d1cc20e9488986850dda1bcc92e85550d8e121c6d784d5080645fc925924122ea367475a84fb0c0235828e9d1d3228e31248768671248e367292ec6ed179a415437486e524ba424a82ac6f5179a1ba428584870dee1bb42aa842f1c764154379831d2482474c37191f507760eb48dd8b650b3e13ec7e491051d7d490637b831d0dda2f341a186ef2086075c0ea86e32482167c8fa50558dd22f3437292050dc52f365e690550de625544ed86ed14d2372446b855522ca1b944628e47154e1b8c42b86151b3e47249268847145a36144948fa7232e461c55b8fe91b921bb43799055179a459437289db12aa231446b88572392367c4238d8512523e9c8cb89f11ffd3fa63778dc9118a235c8e48d9f1e3e48cc8c58bad171232ac64e907b0dca454c7f48a4115922b2c32a8299249e476495e4fe991ae47246cf8f1f2466462c5c48cab193a41ec7f48b6b16d9372e37b812d1b96418494a80e11d99461e30a86e502fa155437b812d25aa48fc8c38ec920623d3470882010406361c65983b721be00ac6ae929321f936164ed89551b92235c37686f320aa2f348b286e50aaa391c42b8d9f1956327437188c5239218544238f1f2466462c83d924d145a2a9c53486c7075a2ee46c286150dee04b496a8ce9201a39ac31d842b1c19361655b8ead20be2f3c70c84d91b0a327c5c489f11ffe29048ef4c9f91ae47246cf8c9f21ee461448892aa993f235c8e48911193d391e37b812d063a0d0c1268e47172e1b8c5f0861521e145962aa86f7025a0c747d090632126391c31186250b3e39ac3714bcda0aa46ac3714b6d9712235c5d68fe922a62db45e68f3122ca3cd47798b5b1cce47ca5c6d1ab0dc5415637786ed0dea41542aa86f70de609146ca8339025a48fc1018201063a2e3496a927d1c3605f47a7802b0dc640c4743903d21b2387270dcaa70de61bdc82a923b1b9204b437a92d51b1a3bb46908ab912aa276c46b86e51186383c4f88e1b1ffe3c0c48892aa9c371bb46e486e513e2383c46189db11ae15547768cab193a425c53486e30c2a3b6c9268a2d1e0634e48c5907b16fe3fa450391d90aca0fbc2308e1a9cd7185473550558dde276c4aa8dc90dd237ec49386f30dda29a482a86e30c2a49345168eed19123f844888f9e991325546e488d70dd237ec4938c89193a41347768ddd231641ec37a8aa71482348455c8b89175a34ec7988f3516b634745ca8def2286320c7e38a5514ae43e42f491a51fd227c47ff4c559dda235c83f8c54a0ab1bcc37a86f724fa0d0c722929b154e25543748dfb1b9249f437986f71222249c46b88c319421b947078b9f1f3e3f844ed8c89193a316482a918b20f60d0c52086ed14d219d47dd841b1a0a385c3718615249a28b49058bad23fe3bf47e38f312512320c977529b8686410c94d8eea9a0b3f9c6824e7d91ae39f46fa508da14a4232919cd39195248cc7f191a09b1b1bdc1298d8c9b832b3c6e08c811876347281dcbf7190629248a19101200d315662a903b199539f646b91c922d239f49404fa7992a3f8c6654d059a0a3e9a6e3c6e90dc6371c6769026979f2f3c5e58bc70a2e3e925c9cb93184149ee37483f724f6145c1d68d27249133263018cc89b57106c3428daa99a71bdc096824d227234dc10182010282334a6a5d18318c635727a3caa71e8e1bca7ddcfbb0dc93e9e7d38d4a9f2f3e5c91c813f1885399e5fb8e672511379e18e8cb32029491637a91ab0dc5391637b80f701ea32cc7229244a1d71ba424690eb0dca145c1d6861523c649e468b84d509b6379c808837306da3a6c1ec8c6f1a461d946e252c59b3e235c37288c31c1e47246654fb78b223eda64ac857192a4b143714ffd95922b2c14b86531ff94b8e2b885610bf5) (q (ReplayFast.packedGroup 6 0x3cc47a252c592521ba446b86e511864b148e492349a7f2e1c69f4d099a1223145e686e51bf628ac3788e3312aa372446b86f3154e1b8c5ad88e911d63f8c7f68edd1afa211c377904d1e3637f45208dff0dea2ae469089f110ae32a48c58c6925ca3f84488905aa5cb29a47918dc325c92d6e68488c5194225546e488d7173e3c0c5ad891125552d6e4aa8dc911ae34244628ca1173e32ac84b8e330de23c0c69c918b18d21b8c30a8df9154e1bcc5158a691f0a29048ff8f311bfe1bd455c8d211e6a2d6c68e8b951bde450c6418fc7175a49344ee4dff8c2a161c8c185170d0a37fc6748bc5191a48346108d4b18e6444a972cd3b1f8e4b92664ccc90de134266e488571b3e1bc43718bcd0dde37f47198a2b12aa29a446b86f3154e37e430a89f11a6e34845e48ab9249a27746848f232212462c5bf91c5245a3cc479a8b5b1a3a2e546f79143190629047e351099e3e24447f54bc98c2a161c28b841b0d0a1b1c5e4910924c22fea69bc6f51d5a4422820cc69248b29a47c29244a2131a1420d918318c64422922d1ff1e623cd45ad8d1d172a37bc8a18c831f8e27c46e152e59e624b92719c6f71c6609343794e339c662f3492290410dd21bbc37981cd0dee0d0c0968d37065208dc15a81b5259e48f489f8bf31d9a07c407a8f2f218141065e68e3320821bd437786f3039a0ad4722525f856a48f47ae81d124bd410637b8e330686410466986f2a08346ac3714e338dee0d0c5e686f10b0e1bbc0e68e3320821bca719c6e50576038c1568e33182a1b940718bcd02fa4284842916d0dea3ab43718bb9230635746108c8d22f93056374812d0de61b948d381ab2325410637b9041125237247078bcd0dde37f43788df9145649144ee8d090686255453488d7148230545e692450dde41043748a410dee04b41a1907d039a0ad476289291b92383c6fe86f11bf228ac4ee8d0912aa29a446b8e29118632847818b612522332c84b907125462eb479c907b245a3f1c690832d1906313465f89f11ffe2fdc524910119224b848ce8c1718fe45c46f18e510bb631d47a58d2aa5c3372470788d70de2230c78189111c8629046fc8a2b248a25545348efd23323cfc7a192e11e8d305637a8ab9182a3484461891119423c0c62c8b612522332c7fd92a320f62eb48ff8fc71906313479a89f11ffe2fdc5249101233644646528b9522162a9c7f84f39a48a27746e48e0f208225545e686f70de21bbc374812d068641f471488c319422d8446b8f03252228ac84b90711252332c9518bad148237f46fc8d0914d22adc4f88f2323fe3ffc5fb91c11492320c626910123363ce46e488d70de23c0c6fc8a2b248a1bdc1a1895514d22a9c7a38ff11e8640b479f8ca523322e5488589111ff938a615a841b025a07342c38343006e038c7148f911aee430437182dd1b9a18545e28dab2166330c7268c9b03e2396c931520b9222482a820c6f31b922f343778e0f0dee0d0c8208dc90d0a106c3788d6b0dc5410637a8c15118632845b089110dea348455c8a69179a1bbc52086f11bf237f451589f1248a27744aa8dc911ae1bdc1a18c1511863c0c84b8d3923162dfc8e28fc71906342479191ff189a3cd49558fff17ee2924880919b223232945ca910b154e3fc26b5c6c70b0e145c30a8bc91ad549162aa924498cf1b941f78c66a48b1bdc1a18bcd248a1b9407186ef22da1bd4820825b04ba3e248c95041979a410492286ef0dca1bdc8b686f5039a1bc477380e3006e08dc1a18b8d025a38a469b8e41251e1bca7c4cf890dc5491682086f1248a1bcc6c691650de949163798bcd0dde073482086f1056a391492250418b0e180c76d86e29c8b1bdc12683431c8a41025e6c6ed179a1bc42c38c850dc52f4e5e984ff1bad2f363768bcd202a2f9c3715015a02a401480a8bcd0b361bb464e91510aaa18842158d9b0dc6405c76d85671a1d32765e686ed068632745cb86ed179a405490c86e4972f2e5c5f090bf0dc532765c6901592aa2f342cd89db0dda29a46e488d70dea2ae480a85550de62a9c7768d211956327469a8955202a43ac4ed8dc911ae1bb45e6859b0aaa3bb46558c9d212e1bd43798d21154e2ae45348ec9048a0c7437190bf190a3b6c1db8847145a4b448b98d9b252623142b18c7d1e06281c7e788572466462c83d8c55179a12343768bcd0dea40548758e3b0dc615542cd8edb217e0edc9688d9b0dde159c33686090c022f848188c410c2a3d34196812d0de609140be86bf0a2e0eb47e484d318960ff47fa9017224e30b484a8f9705c20ce46034c55925231548cb8b8913e2471446b8f03125231548cb8fff17ee454c8dc8f311b2e33644888e7c9a6b1b8c85f86151e9a31046428edb076e34d46228a2d0c021824787902922e6366c822918b118a158c359907b1e06281c7c3929117122eb46ba89f11ffd35d68a98bf71ae938ee37690150aaa2f342cd86e9091a38ec37190bf1db6145c1db86010c12478c9688fc90cda366a875c6ed179a1b948b9862d0c5e405c37150af8dea348455c8bad245a3cc48578c8314823f1a6bad1b91ae940565e686ed0dc640544aa90eb217e2f845cb86f3179a1bb42aa8fb7145a166c76d8ee9217e0edc1dc8c4125a2215c37686010c1237245e6859b208a1acc7c38d35108e3bb437791dd0dea090c6ab90e51f9e) (ReplayFast.packedGroup 6 0x1854878923f0de538b66fd86e31c0e1bdc5e68dc90dea1a1471686ef22f21b9401b817d1b7208dc37981b5063a469c960855523f6490c87e51798d0a0eec7c19179092640ac1ba910322bd38b637a8dfb0dc6381c37b83430dde46ac30a8e2d0776337c7c1849316de44e2716c6e50de61bdc1a1831d049a38b496051398de643c489c4e078de61b8c6fd8e0717760eec5e18cb9179a1bc437786f70dca00dc5df8491228a407c6dc91291a8a48ec1648c470abe15545d58f4b2199311e1dd8615188d33d667a90bc9c0f1bc46fd86e30776381c2ae855b1979381e30a8c46a19b161c8665129a25237246fd842f0de22f343428e071b72161c8bf86e3077641ac86686151ea236b427c877309ee13ec7a58c471eea2ddc6ae86e51b16157c89783ff1d5600dc6798d6909624734833517987761a147c18cb90ab645e26d6cdad0c7a46ba703d1291bf61bdc3788bcd0686161c3718e070dde41ac9049226a2532f3489486e5006e05f46e486f50d0a37ec21786f11b0636e437183bb0a1e161c83590cd0c2a3d448fa87731e96311c7a68f750abe156c5b78657225e39fc6708d2d1f9a31d466384b11aa1360e5e691290dca00dc0be8dfb0de20aec07185870dc62e641dd918f0dde36e48668f4b170e360a881c43f220544a66fd84f90de2161c371906b877641ac30a8f5109223d348704ea9847e0b1419c8ea89a8b37ec6a286e50dd248143714d459bf61bc43718db90dd2121c1dd906b23062f3401b817d0a161bcc1648d450b0e44a45dc8615219a331c8708c471e962f0c2af8fd321f612b48334dfb8dee37ec374812d12522f346848e3312aa372446b86f3154e3b9c37288c31c1e32845cf9161212e41c48c58c1f0dea2ae469092d514821b8c6c9861511ae230c65086e51c1e2e7c20d867525c646c47dd8c67145a3c0c70b8ccb246a49126c9c6ef0de637f446b8ca1173e425c838918b22c2277483d86f51a422ae45538a6913e22dfc6c98c611ffd307e5e686ef1bfa38cc6e489551bf6235c68486e91dce230c65086e51c1e2e7c84b9071231645843798aa7125229a460f89dd20f627c45bf8f3d21f243dc5208f271e62215c9628fff256e2e046418e01220229248c08f6923313cf64aa8dfb1b92235c5e68e331a121ba477388c319421b947078b9f212e41c48c58c1f13ba08dc37981b50dde1b8c4f88b7f0c2a106c3428f3d22c241ec6fe86f7063a2a9c53490031a82157c42b92c51ffe29046c98ab7048a2ebc897905923e23dd284cc6f3063a426470590ac9a831a1420d86f3063a06d488f8d41246e188c3128faf204e311c8788e8e9e7b419479e90c29dcf1bdc379831d036a04b401b8ee705923f74377927d0dee1bbc37186150d0a1bcc9608555063a06d41648fdd006e05f411b8fa1249a490c60090fd00e62f8403a816519ea43c494c91951bb6463293ec6f524fa48fc1228c6b1d16431c101828319ea32648678f2ea1fb1bcc16481b5196e33d494781ef196243f494a8b9a980330046e54dfb979a342411b86f70de61bbc6fd86e5234e05f401b8f0f218e3b246c386e50592447407090fc9e1f1b8c5e686f71a121bcc78786ef1bf618541d68a411c661b948d388c51bfa372428b8a2d063a06d4553823712aa235c37a8ab71d5a1a1420186c710ae2ee46cf8f1f2392417c6558e19179e13644f888472466327c8c58c69248642749728e1706e62f647d48bdd17c63a6a921c05724862e2a600c07300ea30026fdcbcd0dde37f46e486e30a2e3c3c5168d090dee1bcc18e81b5154e37ec719895511ae383c20d83ad0c2a29044f89063118632845b090971956330c6908245204a2ae493e8857239234e48c58c69205e365419f904114aa295c71f92ad1d1a17a42f291411cea44bc15e8d7b210a3ee47ed8e4b18ae3a1c04b8c32a08337244aa8e33118632845b08d2111ae472470790971a72462c655904112224aaa6cac41b1c1e1bdc5348d95124e49ec6658fe118264b944ee8fbd1c2d409620d85170d0a100c363902519d236aa661c41b0a2e1bd4756868508061b1c8128dab9b56330c631905f219649e485c506393e237245e68e331a121bcc7878a411c1e1bbc6fe8a2d0dee0c740da8aa712aa235c16492c110ae15548318d9f1e3e2f5c5cd891118f23fac8c58c1f0dea2ae46908ec91d1a4b947e792ab108e41fa787caa70de62f34719895514d2372446b8f0f0dca230c7078ca1173e425c6558f031a72462c63486e30c2a34dc5e48d211572290437789f1205e37f492689dd16fe364c7ff891125553c3e3798d090dc61854377924d2581307e2aa8fa09a7f235c37288c31c1e3c0c94851ad96de46b46148f4b21be34fc60f4d099a1224a44aa8dc911ae3c3c37288c519423c0c8aa919f232e24447cf519f954e29a43788df91456255478788c5194234246e488d71c663c0c8aa9161212e41c48c58f8513e2370c9168f31179a1bbc6fe86e30c2a1bcc92689dd1ffe2fdc8e08c831c0244045208a489e1f342449486e912aa372446b8e0f1e1e1b8c4238eed2522215c83f886b10d20f6c04d919f1fc224447cf4f0f94821bc46848a2b1c662f346e48df912aa29a446b86ef13e237f43718615249a3c3c776904d13ba45848388fff1e46462c5fb8dc31492440496e4cc98cea3eec66452dd94922a9c3798d3b25ba))) (q (ReplayFast.packedGroup 6 0x423a77cc6e50de23be49604e0f9b922f346fd916d0dc63be44ee89f112aa235c8998e0f10ae367c75486f5108e44248c58b7f1bf21a9c55386ef1bfa356c79191351a42091455c8a6916ba156c8528f9316de44446228b9319da24a46d390e5234241fc9488fff256e3ca47988f3522852d766e48bcd1bf645b43718ef913ba27c44aa88d72266383c42b8d9f1d521bd4423910923162dfc6fc8aa70dde37f46ad8f23226a18546908245157229a483c9111188a1ba44948b5d065a43945c18fcf20fe4a447ff92b71e523cc479a914394823f1c64191431bde3c2468e8d31159e3fc48808a4917ee4604515919925823092754caa7179a1bbc6fd841b0dc645b477c91350c2a1bd469091330de208dc0da92c11d52495c2af855b20ca34e485286e30c2a48ec3748dc719da145c1d68373204e31ec68b4d399bf61b8c5e686ef1bfa28b46e4916d1df227744f889551c1e215c6cf88d71e3e230c8e48d3923162dfc8e28d5b1e462ae45348fb1148247fc7e38f3119063cd48a18def1e1234746988acf1fe244045248bf71ffe24449554ea98de206d418e8237048a3aa48978d13218645045cd8cf105064acc02b830705fe3a4c8a6901d170a088c8ea8e591e5e1ba28b6c6f312aa37245e686f522661bbc8b686e51c1e235c4618ca1173e425c9578f031a72462c6fc83431bf607345d492bb185249d407a80f7056a34842c88dfd04a62ae46ad8a690dc6215c8458c850dd224a469f89dd1d8a211c19690e51bce3e145c48a411f9e28ac8e291ff13e246cc7e38cd92512320c7a08f3f1dde44047a18f3523363cac8858acf1ab234745538c8097532ea40d58b5ea55f2f3437a91330dde1bcc863c6f1218e0d0c95d8203255d44ce37986e322661bc46fd9135199618b46db4ccb9bf644cc5e68aa71b92332c77c89dd1ab625543788e3111ae211c7769053231641ec62091350dde37f480286f51a42166c6738df914562ae467190191a32366c3598c4f183617fc7c391a310ae235c77690532316310433791c121524b0a8d1d053231637f46fc88c51e064a448e04ccb8dde332c5e682c9006e05f46fd91330de238c4374859b19ce1a9c80291a30dc61bd412181cd0b3644d430a8c7f1f6e3d7c67f90f521ca2eaa665c6f3179a37ec6ad8dc911ae230c65086e51c1e2e7c89986f11c62414c781892919964a8c4aa92911f0a445420d859b19ce37e43538a2b200a2ae437a8a691a421bbc6fe91730dc644cc5158bcd1bf6356c6e488d7118632843728e0f173e1bc471890531e0624a466592a312aa4a447c28df9200a1bbc3748a4123fe468c8ee82b50b362ae45348fb71ebe277460b8bad1f8e320c7778aa72286401c8808a492512482c77e5173954e45cc31690af13ba1554664924d0c06463c33a90db2026319c30786130d022f4a857ca69215d45ce8b9922ca38329a477c922d93ba27c45d68fff245a2fdc79891c11bc944ce3798dfb0b3644cc374848d2046368c37186e9091a4b4428b90bb095e478a899cbcd0dde37ec89992c121ce1b8c77cc5550c2a41e42aa859b1db64b4477c50e79bf62f3411b817d006e4b0487382c9200a1bd40e692cf2086038c1a0928ea1cf1b8c87390bea267401437a8d21179a1bbc6fe8dfb12aa356c6e491330dca2a9c46b88c31942383c5cf9097200a2ae42cd8a690dc6215c8e48d39231640bc3728e0f11ae230c6508b9f212e215c8e48d3923161b8c6208615226a106c5539005157229a42468499093624a49628b6f25a23e144238da924ae45cc671866f13ba1acc4f890a916fe3ffc8d992b722a64664798915923723792817c9f1205e3b7c316862f25a239ac7c989dd145a2dfc8e28d751ffe24449554edf8dca383c46b88c319422e7c84b91c91a72462c5539005157245cc76f8ce513ba4b145168b7f1ffe370c6ba51338dde2a9c5e681cd036a0ad4899900523ba45ac52086f504864b3c6e488d7118632843728e0f173e425c6fe8237157237ec2cd89551ab629a437188570c2a472462b8d39231627c48179273179a37ec6ad89551b921b9470788d7118632845cf909710ae472469c918b0dde1b8c81789f10c2a2a9c8028a41039a06d415a91330dea090c8ee8dfd1572166c534848d09361dd449492c525a23f7c8e8884721ca3f3c7d891b31e4e334479892b71702320c8a19007220229248c08bf723324934516527398fe3b7c6718ce524e638f44948d57145a39cc6d88e971cf23f3c7d8805722ba42141408f531d2645341118b851e5e32ec7a486e51c1e230c6508b9f212e472469c918b154e2ae4534901f12224aac8e88e43238a3bf469d8fc71a1633447988c830cea2fdc8a189dd14923c448034f49a58a370c8ff8fc71e6224446419143108e3d24803909f239232845cf92ab1c863bf46688dfd200a166c67292731c7228b47398bf723863f3c6dd509f82c249d263fc62d0c5e196c90d4c17982e31fc84f916a98af315c9718db4a51f1bcc0da928f196202a4083811d173a39dc82b4e9b878a3a6a6fdc6f71bf6381c3718e2d240a1b9437792d5179a1bdc7038e2d1bf61b8c90286e502fa36e437790c70c2a00dc28783bb090e0eb465a8cb71c46432486f8c0d06ea43846158cf4a5ab1ba409686f325aa47d496052059c5a37ec371850f0776381c902913b1f061ba4248849316de) (q (ReplayFast.packedGroup 4 0x6d418e8fdd24321bbc8d5812d1dd63be437151aba3561b8a90cc6850c42486488f8237198a497a82cd16d1bf61aec2cd86ef0de61a145e686210dca106c82c8d2f243244cc6e4855f0aba156c5b78c5b211a30a437890e9046e359484c8e0b20ca2da43718057253218541d48ee09b9337ec6e4916d0dca188469790c70d4e3a2424d86e30d76166c20d86850c42185489a8f1724363b6c63b8531201216ac2eb83a31821431e89986f31bf645b431086e51b921a1488f824d179a1bbc0e686bb0836416490c86f1218e08dc6b2914124d648c47788c0918621b8c0fb901117f645dc78b87591d353bae1a18eeb0dc62f8478b516d8de61b8c377916d1bf62f347078ef9230644cc37a8245065a1bbc8728e0f0dca37ec6e48bcd22da1b8c77c8591190a4b0451589dd11ae215c46291c9059200dc0be91a71a423c7c6cf8dfd157225546ad8a690c2a44d46fc920f108e48cc8c5907b148247fc7af855f0ab62ea48d689f1177e2dfc8888fcb238a24a464a8fc7232e320c7ff8eef17ee3cd45249101233637bc7848d1d1a622b3c5538ff0a3071ba48c1908a9ebf37ec2c88c850c2a483c89a86e525821a9c5e682c9006e05f47af907917563f4c7418b8725a21d0c9348bef086631d40d8865f1d42308c5f68c2f16ea331c7318fcb04ca) (ReplayFast.packedGroup 3 0x6e70dc245b496586e2a2db1bcc8b686e31bf641642c88c850dde36e45e68dbf006e05f416492c10dc6143c1dd85910d4e43347a8921f226a3d2c968855f0ab63f2c7e990a317d2419a82cc6f30de245b43778dbf1bf64b042aa921f0dc536fe8b686e51bf636fc371516d9bf645b43799059223e157c2aa855d0ab63d7462d86f0a23f2f34379911f234e44cc6fd916d1fba164489b86e9025a1a9c82c82c9006e05f434286211d123bac24d865f21ba10cc6168b9923260bec18186e31ebe1bba88fd1331bf645b47ee8591226e1ba409690590d0a1884775911e9fbb2f346fd913322da1bcc82c86f10592))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008804000000080001000000000000000044000000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008804000000080001000000000000000044000000010000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008804000000080001000000000000000044000000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 86, 90, 156, 175, 206, 215, 219, 228, 235, 250] 0x400081008804000000080001000000000000000044000000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
