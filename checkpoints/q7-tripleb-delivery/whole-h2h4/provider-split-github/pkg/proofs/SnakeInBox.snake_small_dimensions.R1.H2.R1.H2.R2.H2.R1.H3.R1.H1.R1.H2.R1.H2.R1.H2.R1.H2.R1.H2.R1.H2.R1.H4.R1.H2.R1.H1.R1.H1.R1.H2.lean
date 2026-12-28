import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762d459833) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da3ac728e3)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0x14624c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xce595242)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xbf57723a)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x19631461883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b1360)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x87)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb6565234)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19626c45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x10e1bd) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4246)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x1722d454839) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc6d8623e)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c54869)) (.fork (leaf 0x16626c49883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3946a8c5)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0xe2dbe24e)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 14 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722d4598a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb255d2b8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1922a444809) (leaf 0x105603262))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xd1d9c336)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1322240c809)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc357f23c)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x16228448889) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ca334628c3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1da2f45682d) (leaf 0x143856))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b736c)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 9 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x6a054)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xba56d236)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844f891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xca58d240)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1de3ac678cb)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x128820)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762dc59893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63cc758e3)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x122894)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc157b2f4)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a224447889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe615429813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1a632c61883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xdd5b3364)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1d432855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5702e)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb8569236)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c718a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x141852))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x124898)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021f43d875) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2f45d83b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc8589310)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1a233c668cb)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822c456831) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xe3dc024e)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f460881)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb4561234)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623c45883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45a8ad) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x123896)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xf61cc3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd219431845) (leaf 0xc4d82302)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x12e25449883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ca334648c5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba24c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 5 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10c177) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x79072)) (.fork (leaf 0x16e29c4b837) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbd5732e4)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc4087f)) (.fork (leaf 0x2023045e8b9) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b45588b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043c841) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xda19416825)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121812)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1be36c6b8d3)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x16e2d459833) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0xe65c5388)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(prev h 15 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c6a899)) (.fork (leaf 0xe618c29833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1e62d459893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de3ac738e3)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e639c718a3)) (.fork (leaf 0x18628c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xcf597242)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e42c839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc05792f0)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14224447889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x19631c61883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1da2b4558a5) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xdcdb2362)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ea1d439865) (leaf 0x12b826))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x4f01e)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11b806)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2444688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822fc5d89f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xd65a5348)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1722d44c839) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc758730c)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de39c678c7)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622b454831) (leaf 0x146685508))) (.fork (.fork (leaf 0x10c16f) (leaf 0xe35bf24e)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 6 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 14 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a824))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2cc52895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb355f2bc)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea39462865)) (.fork (leaf 0x13623445883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xd2d9e33a)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ca354628c3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144681286))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 9 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x106a0b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x72064)) (.fork (leaf 0x17e2dc53897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xbc5712e0)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1101bf) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12581a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c48821) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcb58f240)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x111195) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1b235c6a8d3)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d459893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xe5dc4250)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 30 1 1 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb155b2b4)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a472865)) (.fork (leaf 0x15226444809) (leaf 0x131832))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd159b244)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4d897) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11e88c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224446889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1aa324628c3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e4748b9)) (.fork (leaf 0x15a2944682d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xdedb624c)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5b036)) (.fork (leaf 0x17e2e45b897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb956b236)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2b44680d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238440861)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722c454889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xd85a9248)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1c22844f899) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda19422825) (leaf 0x120890)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a25449815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1da3ac668cb)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x148689510))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xe45c124e)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21d439855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x85)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb5563234)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2d45683d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd4da2246)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45a839) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x11f88e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a473869)) (.fork (leaf 0x1a625449883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ba354668c5)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145683504))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12789e)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e43b859) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11219b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11d80a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2023045c8b1) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdbdb035e)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d639c718c3)) (.fork (leaf 0x14622c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762cc5589b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcd593242)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1f63cc6d8d3)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762d459893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xe6dc638a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec39833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc728e3)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e639c718c3)) (.fork (leaf 0x18624c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xced96242)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e434859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4d81f) (leaf 0x128649276))) (.fork (.fork (leaf 0x10c15f) (leaf 0xbfd782ee)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12223c46889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1a631461883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xdcdb224a)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 4 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4e01c)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d893) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb6d66234)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xd5da4346)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023846e8a1)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x420740c815)) (.fork (leaf 0x1f22e45a899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc758723e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a626c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x146685286))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe2dbe37a)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 6 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722644b889) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb2d5e2ba)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3b472865)) (.fork (leaf 0x11e23445883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x140850))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xd259d338)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15222414809)) (.fork (leaf 0x1822e45b899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e26c4781f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1a228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac568ab)) (.fork (leaf 0x19a31461845) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb824c)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 9 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 98 [97, 102, 34] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422843) (leaf 0x6b056)) (.fork (leaf 0x1722dc4b837) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbbd702de)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x37c3f8600bf1742d85703e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd9dac248)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3785f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f891) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xcad8e240)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63ac6d8cb)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x10d1fb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1288a0)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 95 [96, 93, 91, 87, 127, 31] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61cc29833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb0d5a2b2)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da39471865)) (.fork (leaf 0x19224444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd0d9a244)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1722dc5a899) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11e80c)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224446889) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394568a5)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2b45288d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12689c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 9 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ea1d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x5a034)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb8d6a236)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xd7da8248)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1822844f899) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x120810)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba36c668cb)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c456891) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xe3dc037e)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21d439865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1722844c889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb4d62234)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xa213c2684b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xd45a1246)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x1822e45a899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda19431845) (leaf 0x11f80e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13625449883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca354648c5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12781e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43b869) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10d19b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbdd742e6)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c638a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d)) (.fork (leaf 0x2023045e8a1) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x142854))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x12622c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x121892)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1161fb)) (.fork (leaf 0x1762d4598a3) (leaf 0x1458da))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xe6dc6250)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61cc31853) (leaf 0x129822))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762dc598a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ee3cc738e3)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13224444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x122814)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e2844f897) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc0d7a2f2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16224447889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c631c61883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x112a23)) (.fork (leaf 0x17a2b45588d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xdd5b324a)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 4 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f636c6989b)) (.fork (leaf 0xf21d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5602c)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb7d68236)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xba16c2a853)) (.fork (leaf 0x1822fc5b89f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x124818)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x202384688a1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45a839) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc7d8830e)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c6b8c7)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c456891) (leaf 0x144858))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xe35bf37c)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2e45a895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11a804)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19623445883) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xda19426845)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x123816)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f22e45b899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc4581300)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1aa334648c5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xe05b9370)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 13 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10a177) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x125643484))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xbcd722e2)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de39c718a7)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023f44087d)) (.fork (leaf 0x2023045f8a1) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12589a)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f821) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcbd9031e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e2644b893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10f1fb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xe65c5250)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e62ec59893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb1d5c2b6)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3a472865)) (.fork (leaf 0x19226444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xd1d9c244)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12222408809)) (.fork (leaf 0x1722dc5a839) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc2d7e23c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1aa334628c3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b44682d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xdf5b724c)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x6604c)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a844))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb9d6c236)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xd8daa248)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4c821) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc9d8c240)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be36c678cb)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e22c456831) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c1380)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1d439865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb5d64234)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15626c45883) (leaf 0x132834))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xda1ac2684b)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd55a3246)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x116a2b)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc658523e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c64869)) (.fork (leaf 0x13625c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da394668c5)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xe25bd24e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 1 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 10 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 6 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da394668ad)) (.fork (leaf 0x11519b) (leaf 0x13b846))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11d88a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b124a)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d639c718a3)) (.fork (leaf 0x18622c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1762cc5583b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcdd94242)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1d239c728e3)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xe75c7250)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5740eb44cd8e66253c3b644cb94660b1416087f1136628e2264c4ab0f021d62263c431138a28b225fc801097d131618e830b09870b2c166831e893f127c3ed84bf900a0d1a258c0fd01fe0d12257c9a313221052250c79f0f460c9a24fca310fae0a1c3ed42bf85860afc18f443f84c610fa159c2c9058e0c7a156c2ad05660d1224ececb1db50ff61fe8d2c89370ff4695449987fa34a224bc3fd1a4d12561fe8d2481df03bc61f449381de30f2248c0ef1875123e0778c38891b03bc61b43b5876a30c2245c3b5185d12261da8c2c890f0ed46154485876a30a21e1c3c31825120e1e18c1089030f0c607447f8786303223ec3c3181511ee1f58bb088f30fac5d7447587d62eb2239c3eb175511c61e78b8e87c70f8c5bf446f87c62df21f2c3e516e10fbe1f28b6e877b2d841f783bd16a511b61f78b4e88d3288425f4445943a12c2042ca1f0109110e51b89b308831bf445e443f86320c2a21eca350db2233c44e443b8db2233c389440b86ba13ac3d584e4880f03d451243fd9a42000469143f9982a164460b43f38c8e1924325864d068e1e643cd8a4487db05f451443e780de01a21edc88711120c9a1e8c50b14650f0e603836118110ed66128c27025b28a40968a2d0b3a28da1d5cc1514f6305a1d2cc4118860e6e0ac8a2881df30cc1b78c3481cb2f6c0728bdc8017002c5f68bdb17ba0e6c00583e907d62fb40778ba117622f0c0058bef17962f521cdcbb514e62eda077cbdd17b62e5c5348b9880170fcc07783eb17660fa45d283e7172a0f8c5c283ab074a0ed41e183d10736002c76c8ed71629002e0058b2287370e6c59843d187a22cea1e1c3c316910ed61da8b58874b0e945b443ab87b62dda077c3eb07d20f3c1f183e5178e2f245da8bb717622e845d18b9717322e445bf8b7101de0ef41d58b5116a62d345a08179167d03be5b08b5b16ba03bc1f643f397962f621f7c3ef167a0d5c59f43ef87562d021f6c54b14490fae5d3836b17510fa61e783e717250f3e1f483eb079e0ef41d58b6316ca2d745a88b53169a2d040bb8b3e87d70f945b943e987c62e021f3c3e707ca0f6c5ba43e787c62e0a1f2cb6b00062db21f1cb7906ba2dea1edc3a5079e2d9a1d2c3b5074a2d5a1dac3c3076a2d1a1e1c3d107862ce21e8c3d107b63b5c76a8b1287b7002c59043d187362cba1e7c3a5077a2d521d2c3b5074a2d121dac3c3076a2cda1e1c3c3079e3b547698b10879f002c58f43c387362cb21dec3a507562d0a1d2c3b5074a2cd21dac3b5077a3b4c7688b0e877b002c58e43b587362caa1d5c3a516660eac1da8ecf1d9a2c2a1dac00b16310eae1cd8b26874b0e941d58ed11d9e2c321d5c00b16350e96594839b943e2c92005ca1b162d00260048ab900150e560048ab700150e4e0048ab500150e460048ab300150e0e0048aad0015001e0048a93001500160028a55000d0dbe0028a53000d0dae0028a51000d000e0028a4f000d00060008a4d00050d860008a4b00050d760008a4900050d5e0008a4700050d1e5108a1d14810d1650f8a1b147d0c9e50e8a2114790c7e50d8a1f14750c0e0058a1700110bfe508800a85f7283c00542f9940e002a15eca0500150aee501800a857327fc00542b793fa002a154c9cd00150a8e4e5800a85372724005429992be002a14bc95d00150a564ac800a85272194005429190c2002a147c70f000d0a36386800685131c2c00342878e12001a142c707000d0a0e382800685031c0c003427f8e02001a13cc6c90005099e363800284c31b1400142558d86000a129c6c10005094635e800a849f1ae4005424d8b62001a125c5af000d09262d68006848316ac003423f8b52001a11bc5a7000d08ce2d280068463168c003422f8b42001a115c59f000d089e2bd8002844b147c00342238a3a001a110c51b000d087e28c8006843b145c003421b8a2a001a10bc513000d085627180028427137c001421189ba000a100c4db000507fe26a800683fb134c00341fb89a2001a0eac4cf000d074e2668006839f132c00341c98992001a0e3c4c7000d071626280068387130c00341c18942000a0dfc49f000506be24e8002835b126c00141938932000a0bdc497000505e624a800282ef124c0014173800e12440024171800e123c0024161800e1234002414d800e122c002414b800e1224002413b800e121c00241398006121400041378006120c0004135800612040004133800611fc0004131800611f4000412f800611ec000412788e2002208fc4450011046621e8008822b0fb40044113868e0022088c3450011043e12a8004821b0944002410b849e0012084c24d00090376125800481af092400240cf844e0002061c2210001025e10e8008812b04e40024093826a0012048c1330009023e0988004811b04bc002408b822a0002038c10f0001019e085800080cb025c0024063812a0012030c09300090176048800480b7023400240598116001202bc06700010156031800080a70174002403f80b2001201cc055000900ae0298004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1e2e3c58b5e88eb11d45f24425884a3a7a403c4251d391fe623a8be68ed71dac5c5417d82fa2e6a3ebca310dba210c3eb47f5945613bc3f4ca2b0c9618923efca3106461b743ef47e79cfe254474042b59b260ad46ca47e59996193c66647d5945619242c486288fa7379c4038de88fa30afc18d83108f9300141a247c79a0e081c68247c199b2336c6658ccd197e2a3c65b47af9b261e0c6ca463b8c7628b23d3c30914de0c4a25eca2301aa29ac069405180a212f45124731899e1cc41a34799817211740f14185830a28a23c8c98b130e2912276c4eb09da28c4511831b01a91e3e51a8991132a28c411e83768f1b0c3c54e83088d63200c3ff8a448a2f28b428485168a830f740a283b089471c9c2548754841b16dc2de8326840f081c1068a2d0d62289223cc1e703b111c60f381d907d706ac0d4831e866f0cd419b8a2507d314242ae43cf85e2201c51843c38b7e170419343b5946a0d241dc837687570d5c25140ef945618a4566862481cb161c31040e1945a1664324863e81831eac3d3832680170eac3c680ef076a0f8c61183c308f211c400583cf07d20fac6018bf1180a2ed45e580e1176a2fc45c380c1144503865c78ba301ca2edc5da8bf317e22e5c5cc80e10a822892072cbb1173e2ebc5e28bd501ca2fa2238c471177e2f2c5e94479979611e45ea8beb001630123c6c3a518990eae6308c5f0f1a313c1d58c508f1b0f8c60f848b0926120e1d28c4a87c7120c3c6847517d60f8c23c8bd68f1b300423a8be517b62f745ff8bf314ee2fc223ac3e317962f4a1f2c3bd17750f8e1de847117810ef623a878d0f1e0f8c1f2878b07791e3e3b58b8c8f1b05f45ce478b8f1628945ad84bd16b91e2e5ad805116b91e1e68980071a291e166a680051a9d1de66ad871d1ab916862d08a251c2e0cec70c45a19c2e168470c45579cee24d473c4425884a3a6c3638e98884b28d42ab8e9b084a3a622abc55714711dbe75d83951d7911ee76180091d8911e62388bc508f605f41f48ba088e311e43b7876b08e11dbe0be8b9e8ed72e1c5158b8900ea288a3b4ca331a7e1bfc6a047679456263c3a8c58f0c41060628f897882fb2e5c0408b98811f28a40be808f03011cee1b583448e6728e44c785f713011cc636b875c8e23210441f8a448e1f10944b184168e1b192c32484ce8e171e3c52247098eda1ddc25c86e9068e1e1c522470789d613b45118a3108460c6c11a82e08e0b0a3c1a346e98f0a1ba2381ca2b0b1e28ac4c7869d0c4d1c0648e8af1122d1bbe3138a2a8dd7163c31343859cba0e1472f46e98f160d1a373c92d123506f609680810c7206f2372c7191256246a371ca35113a2b8444f46e18cbe196c29f46638faa28c230fc61f1455197e32f8663099d1b4e51c897915ee2602212c4250d8e28d2209c41314711b3651c89b310f625e2364c87310ea0c9a2ebc5d7144d1b1e4d08a2a8d8b02e419a830c8d871bf43fd46c18e561cc419346bd813e2892028c0511451028e05180a7063d1aee1aa8353063d1ae62d08a248d6f07640f18a910d1d1ad63eb8a308d67226451a46a59cba234c72f44e994620d1c27484bf0fb91a8610485ef828213d22f5c5eb0bce29122f4c5e90bde291228fc7c10a3d1a7e38f83268aaf3a6474d8557132628c234bc813101a0d1a345ca7d0305195e32b8a448a8f253c2a3466b8a8625e2017c02f144519a63fa8a328ccf21fc43e83268cbb31f4649465989fa1902322ca3313661ee437d86338ff62b0c3fa40f981f22892318c7df1461185e3fd8ac50ff10e2e1c58a428c27230457288c48c1f289410480fa8b0b16142be43919d0e0e447444609951207622efc2030a89174672e8e5f11be23841a3457b94661bf44d9857a8b9f289410780fa8b9703ec51245c9868e1b5c3ef45b19466213c27940f5944a299c07a43d1861a2a9c184408181020f4451245af9b6e37321c1ce23070638922d2cea50b4916b6512820901e916ae55484148b53191451645a78692103a2a8c5511d5d16962a88eac8aef15dc51845a3919a232c52245a190ba28ca2cfc8c3146d1656144828f0ea5090e12185948b3b26d42cc88bc8b2b1b8451a457f944e175c11b85d48af7150c3f845798de21fe22bbc2e515320b9a2b9ca2907ba137a2b8c91b161224622abce9908563a6a2aac75515d21d4a2a9c80f1489154675483931d55151e49987190a8d1536307860d064d150e3dd85428a93276c50a454793d221ec48f4215842a0c9a221ca3710f6110a2a2c1a103ad150e3dc8326830f061c514453f8efa1dfc522453d84460d1a29dc37b15320df229cca330ff22bec3f945378ede2ba43b6449f893e28c229aca3709a2110a28fc7bf064d147638c89188a3727bc39189188a1b11742338a3910f62472040c081145a14345194085945a28cc28680848a33097412b831e89e30d1c26786f10ee901d603a84f114610a063f882810fed145e51689b70c7514561b086030b0615f2289c59b064d14462f085e7097d143e1b085830b6e15f2285ca330df61fc227ac1e1151a076a279c7f915ce1fda271c1a7145913863ea8af50fad137e0c08a2889bb00244ee8955135a285226dc659099d136634c869b1489135e3b88ae50ee913564c8899505c1134e51c898115fa25f2268c883110a0c9a267c7810ef60d1a0aec45b0352) (ReplayFast.packedGroup 6 0x370a243c48710b236c2243c4870f8e366a243c46f0f0a3612237c51908de121c24a8d368a331da46b8446f898211bc40b8cfc898312343ef8ce6891b12143c78cd2890b11f43c58cbc88fb11f43b78ca688fb0fbc3b58c94886b000437c87770e7a1b2a1f7c3e7091a31fa1f3c395090a31aa1d2c35d00260acc1f34395884a0e9462b402d801e00341ab804b0a3200b219fc6e9067d0d0634d8395108225144ce8a08843327e4260408984320222043c341010d01e621a8078877b0ef45f083ef0e162fe2212c3bd08fa155c5f1439187221092462c3911189230e46188c492ab396c73549519cb239aa4a1ce5b1cd1250672c8e68927b38e472549399c72392249bce07093524c66f28df89253378c6fc49279bca37da491cde31bed244e6db8dce920b363c6d248f99b22369247acd911b4d23ce2488d7a87fb33c41fe48ef99e60ff2475ccc919b923a66638cdc91b3332466f48d5993632c2005c00b1915234e0058c88877b234c1de8bbc91a72ee45e8447b9d6611ea249ceb108f5122e7598eb689073ac475b40a1814231ca236c0a118e1002e050800b18e90f8e2368c588143234c2418493091602841f18c2091a711b462e48c788da316a23dceb508f515467538550884b3a5c21248c59d2a1092403ce93100d0e4673a8390918739cc1c847099ce21c222d0ce6f0e11126e70a849a8933384c24c43839c220e0c2d08e1c87070e0c71448c19baa22fe6df88bd9b5a21666cb87c79b021e163b48d6c892334f4248448f9a76123a244cd3909111de669a84868ed312543bc87851a661da46a147858f0a35423bcc7791abd0ff668183fc88ff340423f447399fe11ca3c3ccfb08dd125640b84950f0e33e43e38d088f0f1e1c68b481799c61f7e667878f99721e2e651876f99221dae63d848d98ce12161d28c5288fb2fdc1f743a58e160e94246848518322fd423e43a5874a3112385cbdf0aaf2ee45e6417d969a05f224ecb4b02f911ee24e847b0ede3b0223dc47b1d91127624e85570ede3afa2abc47b1d8d0e461c88e850aae39f21c8c3911d191c263848e830aae39ea384c3911d15126e24d85a11c41126e1c18e2c893312642d08e1e89330e0c7154497892e168470d44978706389a248c491092e1da46a544978f0a3562248c7791acd123e24784910ed23522248c7851aad123e3bc8d648913122424787691a8d123e3c28d5489131de46b14487890e12243b48d4489131e146a944878ef235821fec3fd090e1f1c68844878f0e347a23fc49b08fe1f1c687447f8f0e3472239c49908e61f1c68644738f0e346a237c49708de1f1c685446f8f0e3462236c46d0922028460e848888db0e9462443ef87de123c243847f18350fbe1d28c4682fb11cc0be876b08de0fbc236878a8b27164c5154707807a288a374c85914651ae6323864b0c9a192438486f3068e12e43b886e90e1510c621886c3146d045e1b081530256045a314c0010e521be4365459586361f7a2c2c39513a228222a4c9330a390cee2a4833b0d71152640b830e8a1b0b2c383406986ba026403f806889c7263c3c7447786c2161223ac84b10b2215c35e8310801300242a4445388c21432206c9b3147227044df84e3081910ee002843a88170a2414784750b290f6629885fd081503ee1ec80090666114c23b402b944a00fc01580fa8c4f076454181dc882f28ac3148abf0c4d104651c8417151a104207ac0f501f10a061408a328a7714ec51a4415882a28e2456c40d1471229e20b8a388c87190c516463f8c7e28b2312c6251455188e3118a2a914b18a451546418c8228b231ec63d14591afe00386be8bbb177451342e185c228c2450c0010d95226e44d8a34913f22fc51b489d918e28da44cc8c1146d0e4e1c989ce8e2700143894897917a28da428c8c5146d11ae1ca846a81b30364511452186d614823eec7dd14611fce3f98a328ff71fec51947d98fb228c226ec85109b9020e0408a1f010508a600082288fb71f6c518437786ee28d2448c361022d0b7e16f8a3085c70b8c51842e585ca28c2174c2e914610b9e1738a308b670dbc2d9488b86ba01a2069c0d31445035606a8a2281b7036c511488986ae00b20c1c18314510dfe1bf8a3486eb0dd451a437b86f628d21bcc37914690df61be8a34827b0dbc09e417f82fe28a20b6c16d144d059e0b38a2680bf000c02f416382c6289a0b4c169144d05ae0b58a268afb0d842be4879913a28d2433c89f146917662ec8a268ba7174c51345db8bb6289a2eac5d5144d21964508a3490c70e5450447f78fee28ca3f8c7f1146521864be8a3890bf260451c485d80122852426c979147118863108a2a908b225c51a47f9930628e22b3c97f147115964bd8a3881e703cc51240f181e22892207c40f1471158e2b18a2489e713cc51944e586ba13922b0c567144915762ae8a248abf159451244ad8abe2892240c561144911d6575875887cb28d449f86c70d6500f601e84ad144d028624080a117f62ff45f98bf11796288c0828bdb17c22f3c1f280af976a02bc5db40a188ea2f6c3fc8a2317962f3c1f28bb501422eda139cde70d2e37a20b2c165144d09b61368273063d20e651c89b50c161b4a41bc0b701660c7a418c323106a0c32411ca2902a604ac1f6481d869a0c7a22ac00908aa11da07bc0f71449203e48e8aed1229))) (q (ReplayFast.packedGroup 6 0x234e374884b07a1002e1fc88d3169e318c5a68b4900152d3e236800a969b2bf46274aa99c5e220471843f9982a2aa460a8c17169a0fe45154b4d8246289a554ca350b26305a3f3c7e7146d05f60be8a22953f2a7c5188aa89543288c5504b4b9d7211ea5a4c3e3014127d64fa8a30968f149428184e4968b02741048aac9687016c02c80d8850b12a425182850ead0b560f5849d0c410b460558a5081ab0b5416880d49683055c0ac89168d4302743504b3f936a21ec4c24b3d97e604145f84b3b8092214c5124b3986360c5259bca250a531494294832684ff0a3413f87f28a1f0c9c333859b0a1d2ad641a8ab4966b033406282e0941328245164b3393ca21c44c24b31944e0c9c106858303a52cbe018888883f7071c0fd84ac965b160c2ea417982f205dc2ae4b2b8ac607142ae4997946a0d1c4cb86d9051e1d72594ca39136e2a52507ca2d09fa283a020c797124a1d72017c02f008222224c9ca2b0c92264a593ca2b0c9216343774585925e161211fc621047e1892592c28d04fe19a2591c10f05ee0d12590c6f9064d15b620d84188ad715b42b58a44963f079c0a781da963b12e45148209144901c61f6807112b12a4e2678a9295232a445164b1b90d62182548c9b51501296e548875c80d701ec03549af8766290a378c20314b500264d7800884371fc437887fb04360d1a58cc5090fe12c5e72b8955147e2c567338e4d1ca12c4e132825f15612c462c788a2833331dc0cc8c78961f28ac32584ef159328ac3118ac90c49196651684cf0e1a19621decbcb07792c364c78a2a94ff00f406a449d83ce29fc515417d893a00f40be4b0b899e2852584cc770bca31e2580ca2702822bda57ecc77032231e257bca27068a258401b816c95e328cc25f863309e61bd427f834695df141419346338c6628ca4ffc4ab13fe285a575ca270b1217942ed4ae9900a13fc3fb4ae58906124a570cca119512b2e10481da92a71904118863a8013254c0044ac39266245a55cca2b0b121a643774ab78d9e228255ac6df0b912ace138826b063d2ac60ce819f063d1dc63b88ae30ee52ab60f3814103b52aa669782431a61294e5298a32954f08d418f4aa19c160cac7064a9f9a5e1b7c6984a9d8ff6086c3f84a9b8dba228a54cc1e903ca290a54ac56716122182537c64714dd2a4e1a387310dae2a4655d875a951316344688844950328b432489c694ff163c51346eb83ce289c0f586eb145529f6275832694f701d406a4a7784821bba539ca25041203c2537c64d148929a66ef8df280d701ac4454a678a0e0c9a531c20914b7055c0eb4a59809a25e2123c2470451073e0e781c309592936055831d0616099412f83ea9433289c5268a188de328cc37887fb051a1dda529ca53097e1fda52ac4cf068e1bc43bb4a5394662b142808a0694a30c6c18541d38baa074c2ed4a4f841a245a526cac90bad292e72a8e6494930cd43d34a478dfa253c3bb4a41879e0d1251fc8c30b42154440384830b4a124a51ec1c903fa12b2350c1e70d4128ee3258346945f09c413583ea94430c3c550830a943f32a465f4a1d8bda174a50cc5d30bb207ac1cd84f4942f12ac4998a158eae2b743ac4a1389d61392508c21b0a0210c4516453d9466289428487f7050214f42b14a0f8c961902506c4ef0fc1282e11584169413192c2808640940f28cc25f83470de21fea502c0ab06360c3a501c6b304822192500c4ab0eae27fe0ff85d693fb289c2c484170c92092451685db0736177a4fdc92b13f31b742e4c75503aa1d7224fca31093e12fc27785c893eb12fc1a386d70fb927ce51a892b10d2273a4f4c3bb0a81277628284e487a70f4c1d849d383ca07e427a41f783ca07dc0ee49a394620d1c25f84ef0fb910ae4d1842b14610876310821d0ddd273e51a897b132d25fe4bf8a2c836b06cc0da83ec8faf28c44cf87d6939b0294054831e93971a4c4d5868e939307ec2e949c78b32190a4e2c95310b926b60d0803e9293252432ac925123d05b6513816714f205b2328c4cf0caa1942309c613146d26ae2dc85b5064d26a625483aa9103220451b49a5827e2242460ca3109d6267c4604217842e08842b144778b6a11da460ca310dba23024d0c347099e1bcc3bb4997946a219443386d90b1a0d1a144c86705121aca4cac8331076168a4c9c58d0c452626436886f064d260e36888a093031a4c2dd868e92ff13f4325897d8b522b3c320403f81561b1a01cc039007e036a4bdc8cf11a20d1a345ca290d16137a40ec5bb125a24821a5c34b103925e601880a9028622224b8c68f03421aa4516496d834e069418f496b846a08a24b2c12b1121058e0b18a7f02c925860c4818d06891c062dd89330e011b1e10181e70282078a215c6c7085628d24afca39131a21c42b2495d8066056c444495b8a461392195c32b108628c24acc27504ee0c7a4abc5f71455194629f8651099d21de43b89458dee2282460ca31106a1ad245fce3f1ca522f671f8e4e892f38cc707849690b337ac6fe48179b8237723efcdc11bad1f1e6cc8dae88df11bc6c1478f9ade360a3c3cd6f1b111de63c387788f173344672478599a233aa3b7c47d19751dae6528cba8ed3329466043ef87de324a1cac39518dd1c2e62a8c6e8d970e54634455798aa31a228cc495118237b224ac487117e3762243c487117a) (q (ReplayFast.packedGroup 6 0x1a74515452d817614b451240ad976602b40ed8209166d180630085bb0d2625c25ffc14b17fd2f3e09a8bce910f04e44438aa096cf2d9c51a45258f3a13ac2924441888228da586c42b1619257e233895e83d7079c0f5849d0bb513f627e8a2c95bb1c5456e4b7583ce07ac24e85d4949b2dd451c49ad951a29324aec45d135921de3dc887692b717f4275895a84d309a44ae43a5801a0e92287c1390a1d2fae0248bea983f1ed42924ba3871e2e8a3edc7db146105fe0bf8a2889f317d427384f909c9002642a8008943717ec2c185b50af913de2fe84f709ce256a33fc1a3073619fc0eb407780ea286c03b470b918e1c2a60ec2070d5213d260dca2500fa03da5f9c5f517e52d665ac8a2c98331cdc39a8326982f26cc3fc4c158dba24ac3aa4c138dd2215c4258a2501720c3a1e4cc0114590f161e483c51485304642b8a24981f26442b34c0d936e159a058c0b11115302e51c845b081d302635d82288c2f185c5194b1b94721e844d98b1a980f380c24c4c05910221ec2074bff97fe28d2601c04d1111300651c87a113222ca62fb8b28817f02fc18f40df8156037a06cca23015603625ffc97b0b1a226a5fec5870af92fee51b88cf0dea226254aca9514712fe61bc837f024624d42ea4bf78a1e0c9a5fac34f06a20c7a56bca2b15ae18825e8cbd114692fce2758bc097df0cd418a4a5d817a222a287c135026217cc28740b5816202d418f40f9944a03dc52e80f897db24dc49c4beb8136050c597485990b228cc3e98a3094bf289407b8a5f0b952fa6434894f10392f9e6f78be5970637fc1c14be392f628da2f4cc770bd231e20cdcc77033631e25f0ca25009e16b25efc4f3146d2a96125834690b3379c17b8de88f6f364c5528d94892f216424b47258f6e28ca34fc7250d3d2f660278a28976b28a40ab8bb497af14cc298866697ab16fc43f891497a71bf4266442b885628aa220c94f08812dde5bb8a2297a3163c49686b2979f12845094ad795ae187a5e6c10d06892f265168cb50fca32fc66a442594462f2c2124bc787b61cd44504bc5945a2cac4a9853c97871ec43da832697831ed428384e4977f28d44c78b66935f0edc4d747c199b61f0465a8cbe83bf077c53681d6977b02d444440a3863e028c444438b9cba397c1c2838a9777332c3308ccc8ecf289c0f381668b2313443b341238246164451340998132026c18f4ba3871a28dc1a288df17452ee66f98e651c06395424c8bb78dbe39125dac3dd07d924ee34a893b10c52ece2998531064d29ae518823b14c903ce0788a6b01e52ec604087f0975f20f441a82e4975b212c3f84a6594620ba453282e2961b28c45d6823d161a28d25d6ca31064a0ba231dc6a90c75011602280f480eb01d45114bab8bfe26444c24ba98c1626d44c24ba78bfe28aa5d2c9910c412e8e001834697431bec4504b9f81c20d1a5cec98f13092e6e38f8982973324cc49046c390961b0a5cbc6fb146d2e5641e883505c12e4e38f88a0842b08545154b9190d61d9e4d989848b2721ac5c842158bfe1d9a02dc40700b603c2091c1230b2628d20e0c1c104f208525c8c9b30a8626125c7cd9d0f5d277618d82c5144117e63ae85c9051a0d1a292c52513b9068e2fc81a314592c7e4da884c87a711840558b1e87670ecc1e94b8d931e135411e8a34890328942408ac10abd2e2e080810314852e260878344970f289c2c7892d0ba9169e51c84230b4d10961de8425167a2f6a58bc2bf14a12aa629385b9097626a24afc45d12bd0f9651a86d107c92a861218b5511411f9e3f38b1687c70fe46328a29144e314457e83e318da320251fc7e7147d24de5508936892f2aa4550849687072a841c148c787f2231a3bcca9f0ef1122654f8488891b0fe40be848d19d5123e54f848e91e72a7c479446d87f211b25c2c3f907c50e560be83f9072902861fc80a0890f05f454f83f9090e375a237c17d07f22a7c237476f87f205f43b7448587f205f4242449582fa2a7c1fc84948d9705f41fc86ca89830fe40be84c087df0fe40be83ee87cf0fe40be83e6884b0fe40be8424877b0fe40be83bc88fb0fe40be847d1981235600588d491871f9c46143918fce0e42462c7e711891c263f387088b431f9c2d0493d955224f249ccaa912711266550849889372a84704849a97072aa471a46df955238da121c6df048628c253ac15102aa0c7a0f0c1df14ea07825c0c5ff0bee28b41018b5d14ea077a332c7c1193e32a2330c6650cc20d1a5bfc3af1cd92df651585f10c9603ba5bdca37068e25ec379859e96f3289c0f3814f02c92dde06d8a5701b12b7637c8ab68fb71f6456e87da96eb26d458dc98d16352dce512809f01ed2a16085834482ff05fc542818680eb01d45154b7184be099418f4b6f9472182c4db884c96db14043344b6b94620c6c2bb40af815e288a5b4c461087d2d9e435897b10cd2d960ab8b638406077a5b0c205013a0772158c17d07f231941f742af855e0ac45214b5f909620ba574cae91465129625a84a507552d762fb85ff145a068c10181e0856b0ad46c38d691ae52d6e3f38e57162a255446285a11697154440385a516952d6631e8ad70c752d5e1e1891496ab1c5438d83268bf317e451544fd8c9613f431f4b538626288413589cc96a31c6448d43e187ba0f843918b4f9256247a5a4c6931455) (ReplayFast.packedGroup 6 0x2d9242ec92b0e32248242dc85b10b9342e0a681711a05293e72a8e411cca39445278b4a9a131b7435a4b67946a052c0b0858d16cd341e1418abc9a0b1b5443b4d03946e25ec44e86130de616641a34cfb937e110267cc9911455334e2fb89b51529334667d83468adb10b42b6446f88de1f1a659ca3719f20c9a58ec4cf163927d6325864913e9326e5408658957b1dcc55e877695cb2b945194c2b909630aa3c4c789068d32360fc81da95cb1bf4646480790d211022d2c709118a201c2a885a515c93236519885718eb14244df8af4988328dc7268e511881310e40385a4882b28e420d842d082905f66698c74815f334464680af02f91f9e66987e696b7334c5ad42b1991a02bc1584a3f99a628fa3e3ccd10f8d12360578c8d0919244e66889128b5f33442d74395815e0e52243ccd1015e3234621848688df02bc646846e8edf02bc646876e890b02bc6468484892b334464680af18861252365c0af0d9513060578c8d09810fbe0578c8d07dd0f9e05783e6877b02bc1de465d991a197223ecc8d015e11f246acc8d11a9002e646800b193632ca2a8ccd30aa1169666985a49a0333446d94c99991a326264bcc8d192d33fe6688db499fb0f0c4904cfb8de6268455e877299f3199c2cd889699ef215c25d876c98b703bc62d4cf5946e26fc43486e18dfa227226dc6e109b614fa545ca39114e2a2c2074a7193822bd2189c30b14e20c4a679c33501720c2251dc649147533c608e889098b7189420b842b18b500d601a80b699d7130c2074b4b99a623145a5403f956200fa673c58713f933963b587858f0a11ca0b2ca2700760592671c05107d90596513811d079a059266fc92d123933764958871122d336e35485f113011ede3db8d7e99a728cc51b8ea113823a8a668cda919a236a451987a51b55334651882c51b551f0666287c0999f28e44f3887b10bd29de1268a768c9f193c0e68a2c99931ba43bb4c8f828e28a24b2c11d12c9323664681a3191d19965168cb719861992663ca3908460b042074cc181560c741854cbd9472116416085a698ff28e463f88ac99770c7465047f988ce11743fc472f976e3952394c7290e5e0c9a1daca35047a0ed23c5c78b0ef132e651a823d08460dfa658c6f30ee5329e66581cb19992d76055814103ce2d72551c31115460c3a652c4610de1328e19a809f0619328619a809f062132760578a2517ba2cf41f34af9946619a457c87f2992b0c9c5e188a099271b043b84c91859e0c22212c0af0849317e6558cbf18bd322e24c8d8a9913108c1a485a71516229a5c9c7b11725321e18d809f061d321622c85a68d0b1a1467047278e421c9c1934c7f955e104a63ec5fb0bfa0c9a573c5090ff9247648e8af312352a7e2df857c90a3167c573885082a7054c0ad84c28fd30cb418b830c8a3311cc66a8ce887f331f4426423f8fd208fa1c1c11d06ed018e170806305d105f6621838307f22a7c0be85191c0111ce62184728ef3310c3bc447f988611fa477cc4311dd0ff662183fc88df310c2374c7d95b21fe263dc87b129e247a63ace4d146e1a7472a87e712aa390451f8e3d0d4a3992639c20303ad02de05b8049111131c620e8421185d31be210846a98d7116c3784b1d89ae2c744d04c69947226443d0886098cf28940278a7298c728e44f587b310992b8666c87c10fca2b823e7c4cf0e6212ac50a47cb843e1f3c3e585f88cc319845154a6d946626fc2838af48de32d9453686f098c331dc2f68c788f27364c3c98d9498bf335c64f876a954b074c55285da98bb28dc44b8aff113d31067308e630d4a38f445e4abb9cba397c4708c408bbb177455d85da98b70ddc091c123145531660a6817113e92ba65748a0698af28cc25f8a8f0a0213ca04ac09506fd2ea64f58ba898ab05642ef4c5380fa297a626c6030c0a0c9a599cb331469312e2cd857c989314c41e14b3f8bee2cfa623ca390f7a2132622c42b0846217a025ca25066a012c44480c9080d310e67b81f119e902860508c6518d9310672e8ba31cbd30fe4a78a36987b28ac4c786209877116461cc2c114a130de51a858f0dba30d64228aff0d6515be2b78575068d2ebe2848b2a821720d441e8baf02160b825c3ca270d262e1a619ca23064a00ec25e4adf81320e9244dca3511362b7c4334c318a46149c1934c2f831e062c5214c2d948a19344cc862495eb28cc3f88af50fe520ae415871d061530ae3748857061202e45124ad3923e2b4c48a4c2988c2055c0f14c2787d62fd44484c259b92308e7328ddf1caa37cc6038bb6984331443858a271902320c57e8c630aad2e0e05581e70c1318240ed4b61866a2acc1e849bb9376217211fc23f068d2cde10382030c81202651987b90a15154e40485528dff1bfc5194b2d8dfa28ca3dec7bd14652a3e51984bf068e1bd43fd4a4f9cc21c22475c92d149d236647588d9199633346618cb7151e32d2208cbf5084610424feca35131e1aca4b8c737122d24f60d08b6092732cbc513835711120c9c01e8b2c926f27f451546df926e1b7a24dc49b0dbd122624d893888e711cc244446d88da3212050c0a1190d1b7e36f893c8d3b1b7c7234491870637ac700448f891e2a7c2488d7c8a5f123c6bc4499891e35da1c1c383170502fe7028498817b02f405f40bb817614bc51241f18d3a07c4511469d944e)))) (q (q (ReplayFast.packedGroup 6 0x342c0f64d59979233a2290c4ef0a0214821a1cab304510cfe19f80890685355e43989448843079c0a08d6485b7108416d4d39877a155a684cd8b1a0b3684642431985820c641894b6382822d8a54fc09f153e0c2a3ccc3eb0f3133fe3958d0481cb28ac2fd80e48f0f35a43c3441d90d62ea216eca37137e1bf462e42db94460b6c16e841d17162dda677cde11be5334e3b881c3142926f64de885a8f0f1e1c3d78d56938b26f44e247dd957e1f7264cc4c30f19309e1a384bf0a41012e054827100952f1e00b8013184d2b7e009801515bd23be0998137178d160643f85fb0b01123e477848e87fb0ff424748f391de23ca2a8c3fd11e5122e2a8848a89071544241491399fe244a64bccff1b95321667f8dc888db11b464c40a18142326223fccef08fd320e6418c9697f30de45fc4c11906a1ba4421830f1446027c6084c598f420b3c6424411882228e25ffcd0914612f3e4a78d389703334c51c49458f3e251259dc17318b12aa60b08bfe954304bc5e74887826e221a4b2c13702722a82437c1a3170107ce0f881f28e371eac6ac460786a225921e5c44707950dee437837a805b026c0164027804e1ba40148b3b07a111de38d8aa880bf181c437859b08ed00de01b80ff031a010c02f4389870e0e242584da98cce35aa1bac3751469369e1608c8696bf20d45af4da58f2a29ba6cfc3c30e4e24625b9ca2517162dca022ca2501fe011246dc8db072536762cd863a9b370b0418d8a20941708c4505463b945a142431d4245848a08a26ccc771148e014437480f0806b099401a40e581ca28aa6cbca370b3633ea6cac1a5034e2dc2509c5071425214651b8851113a27040de417d9d2205f26c9c143027e0c7a65dc259063a32ec5558ca29b2311740558d6d03c500d60a180349a9f353c72e4d8f91ae397a6c4c9ed0e5a245262fc2cd18bd358e2f8868e98bf130c5fa896489f713ec5094c2599aa1e1251fcd6318bd05f66f08df3180e126c0be8be51bde37446ed46db897e25ec36d8346891b25046d08a3f19fe3092239c48d08e508160d082050f31361632d83469b0728d449586dd0d6504f66ef813c95db1d6c57687529b0328dc51689bf0b322144126863e8a2f166c28b4d7d92f622722f9ca2d0b3617cc31f4d7b9096291a67bc6fd19ed35e618d82bf144135de427899c9ae321a451a8423056630126b7c24b113d35b622e81a9145e130c3d34d6b8e4e34b41934d4b97ea2a2a32ec65d0ed1349e6ed8df31a951b1612c86c4993705846934a57947618fa389c86914691b6e37a86db0e2505a60b58a5702d10f8e1f18c969843326c55e41659842325a0a4ca2703ce05240b24d678a6230626b1cced19a929e611287e0883f2f741de4379946a0dfc53c837887970f2c20f8d629acb08240f14d63864207bc2354d6186a22fd455989789abf00ec1e6831d16e20a2a687ca35133e343a6aec667101d35564bf8a81068d30b66168a2a99db1f9465b4bfd90d2247239dce5d1cbe17441c7838d0e751bce51b86f319da22725d1ca37119e1bcc44e4965827e25925bdc20f01e12abe51c81a108ba31fa0f6c173029a05c45bd41cd871a0dfa0e5cccb199a2eec0e681cb0f91062e0c581ec8f271a7472a446980a211a21bdc5f317f90dd61bd8aaf06e91e266c98d950f261e22470c8e1174534066288a271452319457e8d54971f34045c74d5b815611e2683cd871aad33b61478d06979b33b423f405380a62f32640cc81192d35662758b469aaf3674680476780761d9a6aac5570cb9354e6e28dda968f17d45a34d5192362b5448f4d438e32350a6a7cd451cbd352e6038def1a9516ce2cc88d10b1a19242d94931926204f66f98bed180e292a08fc11f0279353632e8caa9a972f940be4d498cba1daa684c98d1a11351e4bd859e99d333a4239477990d22d3a260c4c10ef1292e4a08bb7149628fa6a2c38d071e0d12372c8690dc9350e4348d43129e2b545a74d43929e1b926a0c8810dca28d269fc4bf14aa0d1c2678ae30dae1c4a69ec9ed0a56214c4ce41ed83da059a5fec59b17f934ee2b68a9884d3012404d8268875730c419384bb075534e643d89e71a6f16ec5cc47c78dba24ac3e34a9f97d6130a4f9c9f3146916062c08597153d25960d289648cbf1624349857f0bb612a41248c7d082d136e32f84da93e7267c4f944b3843212ca69aca370b32238444f4d338b12105a59fc991167d00b6019802c933b20d4391882e933326744cc8a448f970c74495899f0fae165427587270f9534c6193895b8a0a256a697c87b13ce26cc5d54d0f9a1e28d23e3c58d11451e3e3c787c69a5b1b3c5d048638d36218a695c32709521752694c5f30bea0c9a693c13b146612fc27f85b09a4b20143ed4d238db6228a079c0f31449348625880f499ef1b0467b4c8994720b0464447519456267c3a8464f9996193c6664d1f826232ca68bca370dea345a2d2ce4d1c86310472885a49a3b28dc4da8cb29a37048c2ea4b998e322e62574ca3310ae2ba268cc08115e9169673385a49a2f237c44f4d158dba198a5b6ca33100a2db24d3c9a71489344e10381de95af28ac4cf858f15ad34464918bec9a172b3c6854237946a0d1c4bd82370dc503964cf80e499f733ec51b4d0f93f627ca274c4e9064d251636a8944949f25045db8a4e9a1b1c245a54b6583e2) (q (ReplayFast.packedGroup 6 0x282c2ed841703a608743108251068e1f147014217921e23fc38387ed0fd613fc44b889d0466085c63e84a9094a1c1450a42179bba1e9c3748217108602ac1854707946e377451582cf1b6a09bc2dd8a330f4e1ba449987071b6e131c37e8af48e0f377413787a70dd2292448788ff042e210c055830a842f27844eb8a3314561a4c10b8a370f461e7c51586930262160c2c08b310bb6105c10e862104a20d1c3e289a6842f12842548285094612942bf83470f8a2b2433d821689d3166c50d41f98d5209bc1ee8d2102ae13a40558939076626bc1f58a9903f11bb651a8a2b0b1e267c49686dd120e1aca30ecaa510cd159e51a893f186d157e51c85ff1322159a256c55f158e12b22fcca390c163032274c15708c20ec20cac19506890db65848c61151d0da651a892d10e21aca16cc7ff097e12ac56d42d3947217fc6074041808228e416985ff14550b4e1698041147228cc3d086cd146d0b4e02089e71471099e52d85c909462c94274411b823604945e3404184de28ac121804111020d2451a899f17a1010622c804081af14c45f940c3974228da020c3dd15fe010454b8157076101062dd8a3315fe010449988350f3a27a451582431aee1c8c5128ab51446030c2c487dd05a60b645f740c38f3a35dc512804f14560f7449988350d26090c06182d30fba18745758a2d02a61a2a061ca25009e20d43ce8a251456090c19a809f16721f7430e836f01ae28b2020caff07ba010454b8157076101062dd893314462bfc51980411446030c5248a25000228cc515824304ce160c69884a3108602ac51042678186000457f89e9146628ac34983dd03a617542ed84a918fa105c12484bf114e18842868267146e06847028de51a5d099e0008327145631f40618a49144a367451b404186da28945198a2b0486010409185890b06099c167895b137a28b41b4890719b6149c6d48a3684cf28ac02085830b122bfc51982430f4e1ba413387a706660cb469d4267945a1bb4703890901561e7c1338a210c2e0c8c40285f88ddb28cc1218a2d1c0e1e7c3908d2d146d0db64f48a2b0d26090c1ee8a4919460cd46d382cf02a60c8c1d8836d0dda16243ee84ab0bae07fc3a946ed82a60b3c515869303a6175438380b7098618743768a2c8fbb127c25f87dc8c3b28ac2f88d65082e05cc59d861d093d26f61678a371b520d5c26186ed834a045a1b4ca33059e256c3938a2d0a120da429384a3094a02ac41884bf0dd22f7a1b4c95b0e4e34c45cb88a080832bfc4f48a3314561a4c2ea84a900820b3c0a98e090e420da443e8a3686d334b451b404194561a4c57f89e903a628cc12187a7065a0ccc1b4890911f6241c1a086ed145617c43548d65015626f420b8a2106461d740208da48ddb34ec516436994561a4c57f89e90baa12a42ed81d314661bb41b485fb0bfa31f425087271a5a28da1b4ca2b15fe28cc3498417049202ac5158db507ba366c5108323093e1e84545836902ae0ec2376ca2b0d2627a42ea84a903a628cc1218a2d0be235943768a331b3a28da376ce0709421c843764e09859e256c69883610986273402689389a7702ac0ab820303420ecc69d8c288ddb1bb44504d31894234c2703cc310be214240558aa114420c9c19184a29c0b103c1b481570761380e47f890f13ae27844d3c6f514b601041478795134e2272453c0c30f4e1ba45248a25146628ac349842b132236d44538a2d098e359428487f30dea28da57fca35048624b4515858f133e21143598aff146d380609683ec9bff178c3584dfd969a320256dc5eb0bad18f631e863f15b628b2524c26f1491315e5198509137e1fc435489531b3a098462b4a3d839e07ec2ec4261895628f45958a1504c230c26fcc051135137ae1aa8dea9bef12941934ded8a0a1fc2690c051009e15721f4c3c10a810aae35483e8821313445d040d7944a348406b81090555314e51280fd18a5363e6c78e5c9bd727342624de58f4228ca6f1c71919fb24ac4348cfc9327327c65489931455377622f89e714712c1e4418adc8acf159c58385649837289407e8c1a9bb30c745b8847499ab335423f4dd797ea28d26aec3c31ab91c4e49a83cd0e263542567c8811229167e44e8acf0b3d367651689bf1b39342624c8d089bab0f0c1bd83269b9f28dc43481ec92fb25f45164dcd8d46190a64eca23179632724bbc97712e6203a6e5c01b0032007457b49139b42244a3b7ca2b0ede1f943c54aad81562ab23b3c767144d372636e8754883f107c2ab4dc38a0218fa3c7cd7f0f5e1e3a6e0c31d06250cbe18b832f061d350663f8d4111592f266548bc893eb27d4613448b8a121fda23dc48b08f536fe39189ed12312b8e3fb8ae30cd135de4f6852b1aed36e61f584209b5b2a446d6430784ea0c1c1f58c28827b248c09e4db7834617fc4564db58856264454541f983f230a26d9c269098936c60e1875a9b5f133c36d4ced87d6356a3c2c99f1a4911ce3c28ced08e534962778d249b5b25fc6d5c4cf134212e426b40bf9bde02fa210c09d08412fbe04f8bee98df053c5c14ac58a5e362a506cdf1017d01a60d3806883df07bc637498d900a28322d4cac50b5110764c6841c9acb17c451d841693271da451f44bd964e264c0f880750979342e36a8ba08dc317c451d862a892728dc4d986e08907120c24941ed946e) (ReplayFast.packedGroup 6 0x103a58fc80b1022291257fc6d117412bc60558d9a89a728e42fb89b509a52b865d885ca95b737c45f246c38bfe2e72049c6c314650236046809302fd142e427850a958f01d45d28a2a957f090c11a86b3127e28d255ac0510ed927f629985310a3d18a62c789fc8a3f1344193851f0c512a5e0398b76951f023c1a24a7d946a0eec1c1c383146929c60378b76947f263c3d98b9089bb1aac26e4a0b945a1aa45ac4795843a29dc1a3451b88be146c1f9cb05122d03ee07d879507e517be0f385ee93eb29d460142e3995219946628ae080b3016402e82e2937b212c39686fd0ed926be1cd8cde934f0c9c29489a893031ba4427830e82d724d4499816a88fb10944638c6d190232ac23e8a3f1455062e0c58a2692d316843f5496386362fba4abc0810fed23062c38a7c914f2d544a24485944a014410483ec88e7121423948a1944a01fc5bd416982d2289a411c23b12c11ffe5128bdd167a1b2a329c6530ca11e3e6b4878e8fd723145a58c431bba120a3d5ca310f562302191c32314451e6637c89828917336c0a08a26833328cc427848a832b31dc63c8a29033206522adc0810ab603c236bca390c162c7a367c285068d1ade51c89e50f661b322e2c719129e13ca2e1ca391366318a2b6c1a318e6255c5164567817a2ac4639455f94661bf453844f38dfa215c3b644558e3224d41dd8c7a889f258c4b48612808309bc02043b38b8a170c3aa40c3818628d207dca6f0f2e0fca04dc93f1b91010604d8a391456010451b8de50abd032e38b8b5e8137288c04d81a30ace0f740ab80cb144a013c51585f10bfe28b41078a250692116404f833507660ec420a80f5076e03ec5c543d988b22922065c0cb02ae026c0d1856706920f7422c85bb059a0b2c51989e9076224d451586930be217ec2fe8a2d146e0e1c1ab84a9063e13cc2ea40cb8196026c51585f1145a159c1a483810bfa17ec349815703460f7422c85bb146627a41d983b10f4e15b449a83b7146e0cb45218727070e149c25489a90bae01440cb868a870f12846d443818be228b4227842f1b6d026e04d8a22842f0e041c38b8a812b02541bb409b842e2894027809b0ace0d241ee84590b760cd404f89e914561a4c5f0810502ae0ec449a83b9106a1c8c500824914e602041ec8455059e0b04519849f0fba2afc36786d71272309c261861b06c234aa22ac567069211644f483dd07620ee42dd8935106a1a4c3918a01144a041404f8335167228cc41a879d08a9180657584de88ab127c3ee8db5157e1b5c4fa8a2c842f026c3f58a3281971fac519409b944611640ab809b14660f742b3834908b2055c1d885bb0082085c51b8a2b0d26336c4c08601015628b410387e90d6e079406582cf1a5e105422a89ae8197116405587e906921e9c1998d3a813728940278a4919460cd404f82cb17c2032c066809b04121e6222ac333085e115210bca330ace0f741a4845902ae0ec449a85bb0a4e148c5158693146e085c16782cb1c1204e46d44217946e116429687e90a4e28cc2b383dd0692055c1d883b9126a29243d386e9066634ec6ce84a1042d1fbe1408a3a8fdb081c70044c7898e28ca04dc09b11111fae3ce8d768f8b1aa46b147078a56336a2b3ca351456267c2b38a368b1728d449688690b1510763d4841c8e0b0c742618bee8a7b2cac29e412982520d12376c9cd06151b5627587508b1728d42c588d10dc51ac64d581d28cbf1a8c3584561841e208a274c86d1a15010602089e7147101064f6804085b3200c16c42618cbe28aa0a9cc7514650106511826104de377447f8907121e0f740a982cf11ee28cc0208a25066a013c65d809f194620c451b86fd09d228b410780f5019602dc41184c281f710bc07d44e9946e28cc4df8309112e16643e74309946626fc5b6426184de01045128ddd066a02e4184404193ce010210bcc57145901060208349146a28dc51580c3933e159a020ca2304de377402083dd01860ee40ab83b0818728ac3498041197628cc1378ddd07d216ec51a892d0b1e241c2ea8a2b146a267c37186b305121b5455284ff043a13bc337868118fa187c0bb82210ac101065118a2b0d2609bc6ee821713d228cc49980410b76243c4eb890711fe278413084e90596054c0618e0906ae12a426185d5034a13ca274cddd0082085c48789d7120e23fc4f082611516106c13787a706660cb41378157076602ac0d0820309d113ce091811681871b3c06144e99532078a124ca2b0b12176c124841684c328ac349826f146624cc2dd8a2d0d5214242f884f305820b2c0a982610dd21bb437482cb058228b42f885090d5214b4293883109d11bb6055883109d212ec4d44261945a17c451985090d5228dc130864712f913ce5158a2d0be209bc4998a490f4e1ba462b8a3689d3382436788a10b921fbc4a987dc84cf16246b24261946628b42848a371b0226fc2798af10d621e6c50b4217946a1b744998a2b133e163c48386b283f3099c519404194463774167826f1982241c6ee82cf04de1bb44f48933149228cc3cf8a2b0b76085c1378ddd12660b3c3d38333065a1ba45248a330f461e7c51586930dda16ec02086a90be2142451b89bf15ea091c37a84e91862128413081f906ae35541f5856c842f28b46da8217146e3774519879f14561a4c29686811862288450d85830646))) (q (q (ReplayFast.packedGroup 6 0x22bc41c840e8107054c37d80011446079c5168599137e116c0a7871d12b209dc0d58db903c6082c0418a3109422c1c3fe88b7100a2c72041c2cd0356288c18d83a500de28145a180d90106044c19f4153946603b429686d3145a14ac29385230d0636745118857064e1bec22d8c3902a628c20afc45b15e228c41c340ed82be288c51686890a5a1b4c22d8a25145628d41bd8c0f035606a451986fd12b22fac6dc8001129e2ecc60484c3146230ac076853714da064c193415f8da6303c0d581a912b2303c5198679145a26fc3418a2b14122a0437e894f02be1b4c1a483bb181e06ac0d48a2d146626fc34186790a5a116c5128a2b1502282437e890917ae23c443f895914462a7c5f5854118720c8c18e84c314621cc46158a6d070e12dc625415f8882227409686d30a5a1a243468719029e116c1dd8349035206ac695894f144a0824490888d099e253c37e81a9144a291c3b986e91856014402d84c307ea2ef40c388e102be0df2695c26d0a81312e3c084d6981f1b4c22d8a250842288a528c355098520e6215889a8da728e443d8a331a5620e451c86830d1a26cc3698c471462303c51148398cf214b43418a3908c234ac3468a2d0dae26d462388391a5a29445124a91945a166c625861b0c8529460768a31145a26d45118a51140a1c743748a331456282454884cf148d34b62968d2b146228e451689b508c21a0c33c8a2313ba2944502871d0dd228ac5078a91129e36aa695c6830a6228e429984d10b8628ca0b7c189024205ba1f8c42b07e2217a692c8351b910f3e11d83cf05bd2cee16084591675348651a858f125a0a220f5c92d03d52d5653a85de892728dc4a7849287d301041f48a26956f2d5455b4d0d90f6342e4a78914982f04cc0978b5790f6253c5ab4ad984660d1a314c629146921364d98c1715b221322bfc1f103ce15fa5dac12d17692326267897b0b32232267bcab10de1337e1378b2c8b7316e44d44cdb947221c43994b338856108c5994ac3944e26ac2ea43db93ce0f6c5614bc78082289a596c2c112c52a5e51184b1152e0d12013c051004e1db2543ca27024206240b449c1946e270451949f1899e135a236c46d18ee02845c28c51189e2a1c63c49c39472117c4f84433946e28b44e18432888b288c01e844485b30b6451347cb8f9628c2542ca851445011e0238a28934f1a7c4d3447388e628aa382c2590e0909861308a268fbb1f74518430784ee0c1a23ec4a11ad5038e19a86e9165a14da015c0e300550fbe1f7847c93eb00444fa42498492289a500ca01144d042609b8108974b35945154b49825e33da3e3c99f0f8d1af642586bc8ca704bc5d2421596920852181c3030ca516762ce8a368f3321b43cc4aff90da2bfa2b0c5611451032e3ce80ca8237003c08d42ab855628921f4c25b07d11c4e1e0871283df0ca40f74a138f46284a544ca8914692db66928a308f0b1e1451844fb8f4613ea583c79f1a592bee3d08d2e915b003c5e345ab947216ac4564a599472217c57d856485930b245b645a9945a16a4321455b840e156a256c4ad1449256e1388a588f5b1eb458348ef8f46256a3dfc7bf11dd0cee191833a948329046f34c17982e28e218cc45904c60c62335c133027228e44d9866a998b007400c81949943008c00f819498eb1d246b44655928e1952637c0c11a79318e4b0816898af253c42e470f929e378a0b1c163144d131e263870e988328ac63e8b3b0c4125be0d184c712de22b258cca33137e2c6261bc36f04e530a659583468aab090c2aa4c2783a61e52607c20316fe02ac0f38c2904ea09dc5584c0d88c231ba604c95918752fce13785f891f70d244f4434b869627a2242ce4d1c8631047288e671a190e8673687bd0f661e8451883a104de2dfc51143a19452121451687b30f4228c43de8e6d074223ec5bf8a2291f739b413a82771562329451143a195f612143d987a10f7a0e845138bcf146d17b62f685d6874328b45148e6d028a23ec38c8a31146e253c37e8a23063628a4736820307411af637488570d7a2a8a1d0c0ab15461ba43b6805107da0e8c1d0830a97bf090c17048fb9cda04b422188fb088129066f4885914812f460a28a2696ff118416843678bfe263c42f436586ce04841b28a6500c62e22242c4850dfa28da076c46117a103ae31a87f281d3289419a804f00b500ae07e80e901da03ac073802a875b39b41d68b7f14a12a16518831b00de2ec45bb82e500ca2a121cbce6d07320e5c5284bd184de33ca5d8ca31063601bc1704ba5929e33da242ca3710f633ec3de87b315f61e8451887bb174a2ec47368461146e28a40ab8131025a22bc511831b140a02ac16886e914420e8c5e98cf709092ec651b887b129e22725d2ca3710f6365c2a141298f3a35da023c68b030a011c09442e784860b9a5a5c94f10d22b4a012c02507d9246643d8b4a87e70fcc48c4b9d91020d2461f8b5096df28cc4df850115e92c0e3b88177142917e618d8ca083eb04b41f6405380c6014c17441f3947227ac3d985f916062dba03cc1f300f207d25cbc5ff131e218205ac3eb016a298a5bdcc09063d2db60378068842b01d410a4b5f945a29bc2f8897c958716ec56146d58daa28aa5a5c9e5129e1cb45694b3b8856263c5454b319bd2379c34c869b163d00ae04784df00560d12592c45f13ca) (ReplayFast.packedGroup 6 0x28cc4e684c3146e2014545838108fa198c5a482db14492f8e515899f0dba187c45184ef17c529360b48a2291e328e42fb88f114992f6618e8bee979312ac50c4b978486091a373c8690dcd2b9e4df8ae6964726cc5cb45d9975a000c591425184a217625dec6a3163d2eb634b8a32974728b41818dcd0a7d2d8e0508425118d2cfe4f28b3e8ae7013c2b94b4f944e04cc097893f09522b0a5a1c1f10d26077258ec9c1136616aa582c8c50e12310c2324947866a02e4160831488cb120c232847a924b251c4928920904b1c7441283108cc305cc33042d394721e841694ae388c22d12568c31d04b2328a566c2e317992b1e3908afe954729d463948e391c628da4e2c323144114f6099812f0a79197e51685a90d56197a4d8ca6f136227120c0c9b50bee21ec2878180953f129c3ab4a7f99ce28d253cc6fb1929298661b8a408b0b16146f3423182ee08c252dca330dfa2eb250bc31b0dd923e651c840f146e22041a48d0a91eb23d447c87b71b15195e5598b2c867f327c17141b3836606dc0784165884a0594680833e8aaf10942ab45f9858217e2328c50910ae15a2223c44708a2290a181c77f0efa0c0c32b8650806b00d464c4a0b8e3229524fdc04f066a03ca4fac3351ad926e66ce8bc2919f28d436c88cf06b11a0e670868319d1264e5b8831d0dd9196e341847e86b3196c51a433f9456327c4c981a1067d0a6e72e86a506b228d2148c2f905220a6c52249b18d5629ba2fccab30bf1260e0d08b628c2708bc125861292bf26cc3d08984913f30d451a43b1884628e451585f710f60ec244cca3711322c1444f495390961bdc3f8490999863362473cd7f0f5e341a347c6a30d1d15964f383c30ac923964e08d5491c725ec2cf48d1929e1cb46a848798e3618ac60c48658e461de242dc72319f917962f28a3690a71c646d541638246058a426c4b918952116215840e8ac7087c0774223944a13fc2b182230fe521060558a22907f213451c483997b22ed2110ca250a121aa411047e183921dda3e4ca3710d62e8a140c509109e0a023a2c84f163108863b3884f044230a2394ca2d0d5214244a945e58b3228dc4688869113109163da8dec845b08b41224191832217945134541864e1a7c2a0453d878614f232dc865159a21e22e1c6bb1102170c51b462b8b7e0dea2e3c9b90d5a253442d415f82be28e22c2cb1f1bd115963608d0c8a7b253c6c44511994e1f245dd44d991061be44b24427926620e21dcc7450e8617521d8c42b08462962179c3b907ba0ec216fca31084e0bcc16f42ff89a2213215dc5111bfd0aa62cc853c854724fc422429794561a4c36a4231825e04c4394884b0ed908ae1158230852b28d42118d45039a14ec0908344839b28d411d81cc846308c437741e383d2078a147c5c3146d0a0e32788e484a32b442e9424f8dd2214c5514225944a215c15541eb938226cc63f40d5946603540d185ff0c0a180c1128a230e4e07ac1278251095233fc626425196ea189c514424f88c2119c66e4225841a33fc51940d58e3203520f5c0ab144503564c78a2301560a8c4218835108220fc06a82a3131e23c451180ab05fe1b7443884c90dba163c4518297051e0aec0f5858f09de188a0f5c34711ce2ae438840d5942a285c26c898f11e2288c05582ff0dba163c43888a30552093406a824d007a02ac43888f10b1e093c32d8251068e0a0c4c181eb0daa08320f5c1eb14f630f206aca4511c60a5451d8347145a13bc11287db12be288c01e82d514fe035410a8ac705a218242e383af0ae1136601e858f0dd629ec31142bb852e0a3c154824d1b0a1c42151c98f11e2288c05582ff0dba163c43888a313f6372452d828f054609341a384ef14f10a8e36e898f0b1e21c445188f1054601d451182bb09b20a4c2ca44d98dd629fa15dc98f05761b742c7887111460a3c47882a309de0d1c4738297148a1b744c7858f10e2228c1478ab9068d0bfe43889db130a15944d882ff145a2d3c40e892108b2315451442bb86820aec2c242a3852e1f8431582a305261362478c7a11465026e254809a91cb1f945dd8a2d0006329c1a248e1825e1a7c2dc48b78f42277451848919416344c5ac4521947612fc2908346911b21f458348398e4620e23fec501100a1ff242ec97f150219646684187946e26fc37e889e814f029c01989f4830b28a40c28a61030d20e62dd89ed07e5142e5198509137e142a39bc735041a20e439b83f28e6b21f439a891e90730834333891c902b06844d68a2d05822b945184767944a142442786a90a56158a369c5bb073631cc514459f8b3e28da363c94f0d82246a1c4c38917151a0e0d08a2b193e2f22235c1e908d5057e438815e8c9b289c0a087668727267c326881511ca0e4a33ccae3146518ee0d48cf08c532824267454197862bfa25bca3b14550df61c1831e867f28b465a87e519c9082e51c83eb0b4d057e4c78a5882a71b2442e4083810628da0a7c31b152d044e6dc80ed84ee2faa06cc93f0c51020e29686d308b6020c0d086c71445020e36986830a5a28b451989bf01da14ac29385230c7636742848a23064e057c42b8083146603b43698a2d0a56149c29186831b3a288c0af8857137e18ec2cc812d064e116c33c814f06aa06a46788891145628d4091897f1312054c38e894514621b446d582c110ee)) (q (ReplayFast.packedGroup 6 0x359c19a8311063628c457d8a2a827f245c0b4813f1766000437d87bf144a013c5138935146a05a41218a3512b635841be413f800e28a426a81a7126a28cc296813f14622bec515416993ce21ec5d38446827f28940278a35144e35842fc8d9b027e04742e4840319e205a40ba80e889ab21ec4f385bb129e203a223c42b188a257c5184401987e04e409a813113ce35721edc45d15e10c4618884010619001e293852309aa0c9c32280011466150c29589e70b8e21ec0d3807b0a5a0e1c3938ac714620f6c32a8109145228d4160831b144e090c2118a6500c60bb440582f5145617fc4c28791000e13746cd895b07fe111c18f83c70b91137651985c510ae152c2bd44d590f616fc4f3894f101d069e0d38a3114662bec51543f7944a013c450424f86ba134437e83270a862c1c4b28bb0834f01bc0068013056611741ae8a3300f614b44f385fb0bb6069c51983f708ba1ba44258da6834f2894293852b162e366c18d83af0746093c514894f0dfa2f3c2e2854f15ea14e45138051101215ec2a6870f1b3a28d40d3806b0d16108c1e7896087ef0b245168a33001a004c2fd806f05660d7430880810a022b7c1fb8a2b0bfa28b443d8a330f662ea44c58afb0c16279c03d86fd09ba024c18d84d505ca090c44389fd07862a444928bbc8bfb28cc57d85fb001a004c159845d06ba14b458b8d9b17622f4c52382430326133c08485fc8c230b24516860b0bf6279c43d845d06ba004c0068a3300f614b440483c30c2201ec51987b314b5184658b8d9b17a6291c0c987630af624943be89210b3624bc51589b10c7d17f62c083268bf71174296871d18721c8a2edc9e7001a004c159845d06ba28cc03d852d0bf628cc2ed8afb1455176e4f3835d1466176c29985fd001a004c159807b0bb60b24516860b14661ecc5998243176117f60848b568bf728942958d9b063626044a78b570df2153c40445db93ce11741ae8a330a5a366c6d386e916ae31ec60b8a4702121cf22a7c54f0a961db22e4ca27146a047409f8383104605a20e6ca35084607342cf438f871e30fc2cf447d8eb21d5c1218b94881b14c429984d1081a28dc5eb8d96881b212c3d9843517650f2602185ce80f726cc519406d80da01ec161819f14b90c0e2678303138d0ee64cf8d14821304e42a18108873300f401d85d4870312ac2eb43719446273453842798be21a44347424d90da251413c8adc8497048c08e892b1456267c44f86dc831f1f843b6418d945a17c4354897e81cb1e0466940d5944603541d7827704ea118c0f88a2b146619b405581d90c120fac1e440d594560dc406a818f0246163c5138a2301ca28a206ac3710346092c231818d06e2092c06a8a391456267c1d7827704ea241c47b891108c60e043c081a31472267c36e83af075209dc13a86111b06228c663824d146612fc511866319da0ee21c0c61f0b1e289c6768a22831b06345118a2715ae28b43788a2886e3092c06a8a391456267c1d7827704ea118c3128751144e063416d8ced14450b6e4f089d709b5092e06a8a391456267c48388f711fe2444487846309de092c16d89e113ae0dc426d84cf0dde09043e3437188c6243c47f88f701aa092c515899f0dba241c0c68a0b1622289a16dca2b144613bc27583af04ee09d46768249099e17f4519424b9456288c27784eb01aa28e44cf86dd075e09dc13a890711ee23fc488890f08c61854451818f19da176c552824b0ef617f4519418f945609bc131890711ee23fc48789e113ae28cc6ab8c7d14ee2c0a0c6ca2301aa28e4515899f075e0ea413b8275120e118c676818d031e17c430a8a29145a360c0728c5f06e22a2a0c7ca2b031a13bc275890f11ee118c06a8a39120e23fc50587c70bfa28ca0c6ca2304ee118c06a83a9120e063451c8a2b133e048c6c1862106e204740d18cea831b039451440d59456098c36e8399075e09dc13a88f7121e118c4f380d5144e063447b8a2b04c6035451389e7075e118c5118a2b133e356c60681a3145a1fd459384ce831b28543ae8843144602ac0f3803d14f6289c6ad8ced16f2068c51c812318790396515899f04c60e6413b827511ee243c23180e513ce2d7406a8cf716f228b401e87f5164e2c2a072ca2b133e1b741d7827704ea241c47b88ff121e118c51c8ced13c2275c07283af145609bc131839911ee23fc487858d0b1e29340c7818d03120b6c27784cf1466355c58188c085b728ac2c3826308c6243c47f88f7120e0ebc13a8277147233b44f089d70702210c4f6826f05b628ac2c689d713c228e413783af07460ea413b890708c6136c26780ef16fa068c3378681145a045c5198959098628dc20686bd0dfa11041118bd3025a083c67142db942a11f416d81c30ee228ca16dc3af04ea09dc51c8ced075209bc1318a331456161c2c68a39133e1b746ab8b03097e34c425087d9144a0b04643809f152e0ce400282db047e1722072c8a314ee03945158a0b0bf611f2072c0e508fa188253bca2b0f02136c5f14a0b945613bc2758a39133e29dc51985fd84c61b743ae8a1504de09dc6ab87711606070c1938a0b06c2130c60845c9951628b223ec26304de17f45198a37160611f21c0ca2b04c61b742e4875d0ef6136c5f18a2b133e28e436e83a904ee09d4137858d0b0e0d1c2778b7d01de28b40d185fd022e) (ReplayFast.packedGroup 6 0xc7a030c061012e01e403b463d8c821fb431e43b58246163c51a8423076911d62678a9f0e6110962128c8318ca155a17ec6e908ea2aac18640b9817208240eb4265993e28ac28c86530fca32dc6a4416383e2058a01fca371452117413182fd146a253c6ca825f139a099438e84e1007e289a2b2c42b131e104a270c6d30dcd0bf612c825f139a09942618b711b2a0c743a682fd14521174313820308ba253c1ae871d14661bf460981eb031e2f4c0288af50102222c062860f0a9e13fc3338851112e1bcc56c42fd96e20994261874d04b2098c4a7835d04be273438e831d0ed22dc413284c30e9a0964131894f06ba097c4e68d950e3a0c7409881330b8215943a886e905fa35042af8a330102291c44583a50e921d043a38a2b00ea2e746da84e08ea3098c2e08259129e1c743ab87490ea21bf4519475787e636fc3ab47698cce35443a487690e3a1ba45238a328ed328cc2bc8a471aba212c3abc467061d1d4655e877300a22284514474f909608023a6ca31047a108c5d84249849208741a3897b1a4517b625585ec8a8f11842a347458f1606546a447219452013c104808e8e3f32045a683bc8e1f150c41f470b908e20cc41747079a922d3431d461f83e2127430f4701927e2a6a377ca2d15823082146c287051a1d6236bc64f0cc91b0e49f858f0956071c128468f94661ed452d4689997202545c44681997e335233ec8a7064d0ef61de8c8318ca34e21fec8d507f9100e322864f11b20fdc201467195ea28c21cac3fb072919be6d18c848cdb368c64b46639b42325a297c52f11e919862978d8c8933126447a447f99ae11fa329ccd719d111b62368cac801711b400540a1814232b2327c0a1195d1916050800a85630ac43b4463b85621daa312c2b119551096212870a8c43109446343bd877a1c2a30ac31b0f95134649f84d0830327940c0461193da216a1b8c01506e10bfe17f8a3885e711744a34223844628ca12dc25b05e50f3e1e78a30804f0134013447382722ada1f7c3ef08e50ee61dc8a308c1b1ea459f45738ae628a2305c25917b117f64a78bfc8bf71ec44a945f993f628921b3c36714710a061408a328bbb1d1451945db933624ea2e3c3510c75165e3d988b681b3036451a425d90d2315a053c25d014d164609888e086070c0c51c4109826604221fcc3f914710916519884f048915f64f085c68af31c84446454f8262194a2a6c7150f3113a63cf84e88237054408d454b8bea284a288c14b0cc113764278bc3105d1356255874f0e9a1f72268c58f12f61b744cf88a2889f1c7c3d88afe888f0ffc22e84211b720b2c4d6440d8b7624cc1f9440984c611646d9440197620c7a1fec8d908010c465b18ce1062232bc1fe8bcd193e0b8a201cbcd07f9100656683fc87ff00cc0aa8265016d0fee1de88c687ef28b465a87e512110df63278cc518c2144219bc9ed0e0d0c460058caf11b105be1e6816e8607279c43d86d6857b28945ee8b3d07290a561868337146509461288a2684833064490421b80822f42109c7a1146507066bf8d87171d06fe2bc8a32837b177451341a784de328a0c9ca25066a0fda003c007144505a629f8a4512961dda003c007179d04fe258817480f70c74131830c800f06fc0038459146604fc0038a2708b228cc0e0807b0dd2215c5128da714622bec515413f8f7a1ecc3dc87a10a8630c45188193129e289464380e280f706fc51986fd00f61fc410986c114661bf403d87f1000e06f41a48a27129e06fc22c81a713ce04fc0b48a29043609bc4f4421b8426153c3b68a25032603b41938001110e29f418f41c1837a001c0df83491466069c03d89eb0a5614c42998bb313fa28942688001048607042ff8a2a8383111c2c8889514fa28a4076831e837f22141b08007034e28cc03d852d13ce06fc6048a310f422eac51541bf9452279c1b08007034e183409a8131037a28cc37e845900f614ac3d9884b105a28942c881bf0382253c100c18f043507064ac83490cae27a45e38a30837f18342df8597110a15f4120844e837b279c51a813f90d628cc03d894f0e3224ac49081bf0b7e150c3618a2a800f28a44f3887b0e020c44513894f13ce21ec519871917aa245463d8c170a8619f414a8c8f1466279c4a78bd5182e150c0038a2510f601ec0e083ff08120fec2208a2b15f628c409f820f037a296c100857a827f28cc57d8a3113ce04fc63d887b00f6253c48a867d17aa305c2a18985057a19c400486fd000e28945168a09081a0c0c6648da6838321ec03d89e7027e253c48a867d14662f5460b8543130a289c22a8a870dfa001c512852d06fa083c2008a2713ce115443d80ff01fa070467c8a30880305d402880430a6e1ba460d81c119f228c21bec9e7027e21ec4a48c7b00f6253c48a867d14662f5460b8543130a0af43388009144e115437e80070a5a28b41be89e710f601ec4a789150cfa28cc5ea8c170a8633e44c2437d94620df43748a47153a0c0a1beca2d14661bf451281cd096203e4040857b10922d7c5154311946a350a14ac893172108063748da683830a542494175880e1ba4570413f8d1210040038a2513ce21ec296813f02ea04fc4954175922e1c740e08d67066a0c443938323063608045ff413f90f6279c003840109aa28a40d38a3300f628d409f8007144a1004519852d0e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c342cc83471412140435586a30fe6154c10f869501dd024651882c1017a288c29a8a2507b228b418d831304ee321c19c809f065e28dc4df85c30b46164c09780908b270b045128c870672027c1978a37145a26fc2c985a28b5728c416080bd144614d451283d9145a0c6c18986bd0be228dc51386930b1e017c5a78473075228c41608a37197a103c2158869118111ce23985aa8b87288c04f831b06aa1aec1b880e7074916ae533857a8b2717c44f3862b0b25168e0a282c1146e103c6388789100d14d651b84b9031a25ec32e42a3831a25ec49f858f0546263c43588a2854732f429a82a31102211205ec9ed017916364df85070d1d153651b8b1d167608ac62e4449932a176c2d1425d9786163205eca370e2e2fa4513805114461d5412e85bf035a28c42a682c111420bfc51284b9146628dc4958869119e2f0c22480bd0d7d15362a68a328a6b28b40c685f10d5214d22a6c5bf146e253c43487170582212c37e853b0a9a2f0c224818f197a312463e835d017a170c4d085ab1422139c27246bf89ee0d1a348c6910d46191c35f475983921d62460ca270d2624fc2c787e111360a243ca46e189d61f6c40086e08e231c4460a47db89d61e8c3ed48b793da2ecc06548a7933e1b7450188350f3a27e44c689968c3b289c349858f043a1872450c26f12c5227644d82890f291d5613b8978896712ec637444593f21d5423484b30889187651a8a270b7624b42c78d210c3922565b784ce8ca7289c6278b090ca5224e51c89b318d10306060899c910b289419a81050b591ea651c886b0a862c8a3c4c051025a060a32eca2d146e253c67a8a328b1b13e419342658cba099229aca35139e233c4728564891b393451b878915761232263ca390d9a1c643dd888482c328b44df8a80817b28dc4a7886912561bf40a581610466163426385350f5102466a18091017a0f0a263ca370466131c41b488d93ce057a443c1a30bfe331a2d4ca6f0b5108be1178d6e910b28e44f3887b0cd62d5a423cc3f07ba1dda2a6c7b10a9920de0a58161139d092e2ff8a38846728dc37e894f113a08cc22041178496045a216c60711420c7a209cc71185e10b4209422b845608741a3453b8bfe27ac51f4535946a2704459856510cd0bfe137845911f5089e1b788468327289441b8193063d0626087837881e328dc51c82ff0a6a089c2a140b3944a0cd455980b301e102464f3825c811b02340c480910a75220e39d8d4f031e1ba402d40f180aa03c243bc94f0cce2482436c35908562f7a431c9cd1b35216e51c84231a951f2e032857688ff32dc65f87cb08fd178e2f1827290a308f42118062908f0bc41a2451980ee05fe518832500de05fa15acac505690df628c837d04c91efe65b87bf1459025e6b98096905b12ec6984823807e1312404c1c70386175a3facc891676219c14487948c6f18d431b87f08bc7178c2c247ed946e2a746be47e1838e070c2e94593931e164a3eec8ef070d0a7614e83ec80e30e8c0384147828e051468640978cc2025a3ecc58903791efe64f8a1f0f7d1f3665b8cbf145a335423f837d0f97327c6a447bf84ca0df428c47b7929e2f523c8c9411a0a1e421c1c35107050d9e51c886b06cd1d06518823d08460ba20bfca31047a108c1704091812205fa311c99f1bae36d21e4c6ab0d46266203eca2500fa03f42e54163946a2fd41bf401d9456267c0778ac902c6188a00dc01d00362894258809f07911c5638a87408a3b24d428e47ad842626123d4c3491a8e28d23cfca311b761f4c6e28d268cdf116464442b59a0a0ad433747919bbe2ee44b4473f847a0a2a395c88f1c750a3e440828e8ddf374c6ed4633944e0eec5434631929e26f22e3c4231515147e48188ed142911261938bc30df62e6a151c2a31469096e1a4825a83c711240f144d988ba02e2249ca330ff618cc51186e9109630445128c870c611006519831b0d7a185c52987750f9a36c2128c0bd146d04de296830a817b11cc37c8715017a253c55e41338df228cc3dc84188213003c4b68116817b02f420084730e5628d45148a2b0ef61e0438a88830df211640ab8133034228cc3dc89b310ae042454e873d0e7e0d1c2c4861304a22d942e941338efe1df43bd87810f5a28c421182c108b204cc09b8139145a26d42fb870d1aaa081c35486af0d4e1e44564807514460c6c05581df05c205740d582430a3e302220cca3310ae2c6205eca2b08b21eb451882c10e5628d41a48423000211cc38a86f9129e2af43c0877b1452124c1f584191382051405e895d144502f651685f70e1a3554377863f03ae04b405e44018e5628a451384931446289c51a87ad1462108c16083490002100409981390a8628ca200c4d914fa100205ec5c70179124e4a787ad14621c5437c845904ee009c4bc8a2288e728cc3dc894f0e2a1be44418a2508b228cc4d984731366253c2498233112d11ce3a782010dd211cc511472b8da21cac0848a328eb3070c3ac41d7840e1aa40eb479984c60c743b5474f8e9e28ca239c1371b4e28c4239476b88b21bb23b4ca25109e14ac3abc6a9175d1d46020895b144d1d2649f89d5133620ec4314747813a2b2a3a0c6d110ed1cc61318dc0872b2cf41ca871f19aa196c65f8421189e1892329cd391a91025e682866f00f31edc6c34045944a0cd40224077814e) (q (ReplayFast.packedGroup 6 0x13bc3258ba518b617342aa42a39ae6239a0d6c9d9035907be1df81ee852f1aac29f42678b7624cc43b414f92661294367407986be0d6c631402187ce1c1a00fc66300f219b200cc021003e0064511809f029d08de2678cb1068d05ce5ad845f0fcd052e349814b02e6099a0e1cd7f158a070a0b7c1e7007605ba10ecccd0a22332a06cca31063608545b580d883db28e44358b2281b3085417380d8838734143d741af803a28cc0bbca390bfe22320b3ca39136a0d9a0a9c99f0d26163c14b821d0545041e6fe8424818328b43f28cb51a9a32fc6128c9f1a91017e6e88dda805b05842ad80e0803b017c0d080c11466288c516801d144e00b4055805f0b762e1c0bb8153144e041c3648d970cf9054e5188c3904ea09dc1f5410783460a5a060cd43146d00b6511801d144e16ec5c3803d02ee017c4f680ab146600b461f8152805b068c2988bc103a213b200ec05f0342041c00e8a23005a2bc4518402d945a03043548a37031a00b4315805f034628cc2be81c311de26fc28487dd02c21b6c3938d55072625f40bb87970c8e1c42083ca2d01821aa451b818d12560074434805f0346288c2958107035e28c417f826f119e2cb4519884f137e059c6aa41af933e06bc17f89ce820f27b40d680c1145a28dc29588690e461aa4495862b10ca041c32a894d1466142426e883316bd06b641d85da818324ac51b8a2d0c560074434805f144628940d681ed035a2894016801d1446030466f8a3083db069c1ec82ff06360b3c2028a33119e28c430a87850a9a08dc2d941ad9a8628da069cc9f098100b6511801d005a28dc02f81ed14620c64511801d00be28dc01681ed146206b45168a330ed2034a18cc0ab1b3507b640a8a33025100b600e805f1446289401681a90e09007602f81a1146e253c4348a2300a228b4315801d14620c646a181450802289425c84bb03d9100638c8d4306360b04516894f10d2369c1898a330dd20e8c37e89bf148e063c05e88c8863328dc02f894f0e5a28b44f68869034628cc42586fd137e35ec67a818f11c6282435586a30efa1122124cbb304b9007651b8a2d0c56017c0d18249145a28dc5728a23003a111c512424992561c6436e8759145a253c4348a3306321bf44df8387160623243b08b6e803b28b451b862b14461004516862b129e21a400e8a2d049212ec0f6401d945a253c396871300760c74512801d039235ec5194401896603021e0c64f067e196a0a1ce9114950306391892b1a4a05dc36e88350eba27b43b18761028621d44398bb30181050e391892b1a4a05dc36e883513da2074222402d828600b21cec9e1137507b60f68a3b0d5217c40c6897d11c6140c5904319946626fc37e87a30a0e29b418480e10ec21b6a124c4b5049221e42748a3284931c6c6ea401d933e17c425e8dcf14760d1c277801c82cf1d5c51240d3945a26fc31585f113da21a4511803b031a0cdc427872912f60d1c00286f501a624d41e083cd020e059a0d6c2c10c15059e1ac8bc3050e2b9a083c1ad12e1034e513852b13da288c192848b03ce059c4b080731866034c0838766838712d43ee40918dd22d4a02fca371a86017c25c853514461084512405f9466024451b824d0386288c4ae805e8387289c349858f169e31f414b8a270b1e1a4c5a78c7d127e267c4d58989049106be0e181c90dba267c0208a2706321d4417f8a33035e0d4c1aa8a51139a1e644e28aec835f0fa4495889f0eb21d4c2bc8587035d0c6636e88350ac1017e02f8a3285472624268405f812228dc1268319144a017c29a84211445017e5118a2d146e02441268319144a0a8c4cf805f0842288a02fca270d26163c02f8b4f0dc20c9a18cca2d0be2367441642a3946e28b44df86fd0dba0b0418d86bd0546052c0e481c309722894450849306320c4c38e84010f861d6a151c31b05821af451686dd146e0a8c20e82c1145a28dc4df86dd133e01440a2847311020d241ce8aa9017a36ba239c31b05821af451b8a2d137e1bf42398cc718b2253c43587fd1a0511ce51b8a2d125611d2151ca270d26163c02080c300be0a8c5a7834908e6331a249c717148d11d618d82c10d7a09344df86fd0dba267c44f8a890b0e12fc4168a2506320c4c2498b6f0e3a1f0c23a84a0883b28dc51686dd133e20d420e879d131a32f44f945618392070c49587230ebd15360e181c90dba0fa4495875915da18ac2bc81af835e0cac69881a7144914d63618a26845728dc4a78cf4817b28b42f885010c9618f2048ca31144602f404885350456288c4ae80908457289c349893f0b1e1f845a78a330b1e24fc34982c1073a30fc18d8a370dfa1af458e854d146e2c7437e8c5d06360b0435e858f127e1a4c59d85930bfe1f24115454d944a027c164831318121c741b088470ef6153443585430fd9153659d8a37197a153444f86d118f90e761a98355073a285a29ac091017a28c451180510a6a027c1648561181114d65128a330a6a024405e8a2314620c6c1608a370b460d4c1aa83a90dd9168e513858f0d262d3c49f87e114620c6c16086bd0dfa163c49f8693179e164e59d8b1d058232f444f86d118fa31043fa89890a0a08443f84535812225745114091946628b42f880bd144628c418d82c1146e1bf435e89bf0a6a28941ec83130e3a16ac0488c3f108e0b740c7877b0efe) (ReplayFast.packedGroup 6 0x322c24c8ddf122624c204dc323063a026a063cc310f890246374884b1b4d01fe13985e10bc501ae6b482a2808f28c4160825f02fe264a00eca33003a11640bb401d946605dc5198091003a01ac44080470dba267c49586b30b0e01fc3a88a2511de0d4c1aa84c3139a28dc06381290571031e063869f114d031e6cd89c5046e1c9c687406b869228e451b85ff1635011e519807f144a28dc0d785c4803b28cc0bb80d901aa0f741378a3714620c6c048888100fe28940658a33003a0d4c1aa82c110c627344c08315018e14ec196833301ee05144ad81ef0d7625b4209806b074a0204256855d040e061402381b9000a159449588370ade0dc207bc07f144a28c418d80d901aa09bc16080c701220d4c1aa89cd146626044318a37003a0f7444080cb144e1a4c2c781ad089e24fc2c8843d18fa03dc0ad804d111200f42e98ac30d1606443da84f7022d03de5138a250d7603dc1ae86ad13c6272a07bca270b1e1a4c1a98a311102289435d896d06ba01bc1d289ab034a020455288cb119a03da08bc4a5068d03de2b584ac81b30244519834902ed035651980d5003a05da06ac07f146e28cc51285c4818f14ac09b4091946605dc065895d00fe28945198a270d26163c5a78091133e23bc0208857146e262437e87010cfa286c0d788af0a6d024651981771462289c0658091083a08545198a370a7621ac4c7831b0d26163c5a7893f00fe28941608423003a0b841218abf06e6228c084876b10c61c744ac825109e60d7412788af13561452048ca3714620c6c51386930b1e2d3c49f807f144a28cc0488a371462289c349858f169e24fc0658b3b113e1b4463e8404812328e43d481ed131e21ac29d8b67026a04e41b085b50a2a29fc3de80d911362b0c0d781d3080222d445787390d2e13fc27980910a7101fe51981771466032c04f820f02ce054c06a80ed14a206bc35d807f00d228dc1a48881018e03dc0f98719149224ac45340f78dfa253c29b40d59466032c51b8153003a035407b80ed02ce093408b894f0986038c3d387ab0c2103de0a980cb02ce03b4107809f146609bc51b801d022e2564261807f00d22f4c063c6e910ae1af406380f682a7059c5198a37049a289c2c78693169e31f449f8152834f212c17e4167946628c451b81af02ee035618d82c111420b3435e86fd129e1db2065ca33019611640bb40cb81aa28b42f88a3302ce069c065826f0082289c222821b144a23bc1128a37035e06346ce87270d5213a46878c31106a0cac4208294846f2014277878507721e944e24225944a28cc15c81af08d5086e0b380cb0082289c222821b07ba09bc5198a2d01aa069c04f8335009e28dc4df80bd03e620c438c8d0e83e71d441f483550e09032e5198a2d01aa059c0d380cb052e28da0d3ca39136e0b4a065c09f02ce28b45198a370dfa1c64065880509de069c3c283b90f4a0cec5b740cb945a28cc0b38a37003a035436e80cb04d224ac4a782dd01ca166411b41a78dfa0c6c16086bd16dd032e4cf879d106a26344df80d7019612cc29985b31312184a0b3ca2d146628c40b381a7144a108442781af0555069e137831b034e2cb40f94167946628c418d80d5145a28dc0b382c1003a0892166c71d0e2e0c4a112c6fd0d7a253c29b40d5945a28dc06a82cd13da118c210831b146628b451b89bf0be2035451287291b3a14240c689ed08c61bf442b84cb035e089429686870a4e20ac3d483ab05bd0b3614b8a3085731d4413783e906a637aa14bcae5144903565198a2d146e26fc4f684630be2027c25a8b1b01aa09bc1ee8ad1066a013c524821b0ea2010441880bd059a289c1a5890f1a1d03562318a37145a17c451984b51636007404f89bf13da09a436e824d01aa0ae425a8a37145a17c45198b1b08c6007433986a30cee0dec2a588ff13ae33d464988cd052d0ae60b08a0909721b6c38c8a2d0be212e437e84d70ee61ba442a8849129620c415c40d581aa12d215cca2d0eba1d6c15c84a716be0abc283851284d328cc37e85f11636007404f831d04c609a426282fd06c229b44a786c10ed912e651689bf02c218a225ac4b502ee28ca25ac9ed08c628c418d81a7013e28cc51b82c11872007435e8bd2884328cc57881768757289451682250a4614b442b8509095a1aa42f88a0f0cb213c43ba81cf0aea1bdc1d58b7706c201bc60442df944e24fc2c786931466007435484f103a6124c3438650855f28b42f885a8855b28c4192823d05160ab4157807305bd05960b284208967212c38b89f08307060c26f812d040e2d62252ca2709562872249ca270956272223aca25167a2f7464f84c088e71a5c57c446b909e0aaa224c62d0c5e1fc20d2c86d10cd045e0d281168557289429582aa83ff07fc2e9444594660bfc0bb44299ba20eda004c6ab00110e0e1c18a34832728b465a87e50d0105ce13582710325017e71e8e911472371c6f08df3180e2edc0b98e4117ca017c6f7441d94720b042e3440590d21872200c1d3177d0efe354885c876f38f44798499191616bc68883be86530edc214832908d50f6666a87e50f99085e51a823b042e0dfa1dfce3d146a1ebc6a7879082a71b5435881528727002c46c8c9f08d90d9e45a818e86bf35a46bf87af1a110d6e0f38dca8633289459e8bdd0ffe1c1a173c14b0be21a4c3e7813b02e2))) (q (q (ReplayFast.packedGroup 6 0x37ec00e8e3d00be37447268bcb193a0e540608c8b1ae6244c4738923003e2fb46ef8df3180e2edc72a8955019636ec6e28ddb1bde2f9424284970fbe1e3c632847480bf32d45ee83fb0c8a28b43f288e900b635a403d8c51077a193c1fb88f30f5e35fc48280bd15fa01c45198a3715f628943e98dfb003a38f47368bcb193a0e540608c8b1ae6244c473801f124e2fb46fd805f0f1e28b43f28cb5144a2cf45ee8c6501a5032e51a81450c660eec1a483cb013e0c6c2118c391b4e00642e481350672256410b837080f701c451b805b006a01ec0208719081901ee038834100f628ca05ec071146e016c01a8a27017a010438c840c817b289c0388341146601ee4a78719145a143c49986930be2052c0a984a1160612e43be877f099e1a8c35584ef1859016e512805b088e289a02dca2519761c6418e8035145a17c404f807114660d0451b840d137e117437e82630e62069c3d28a470fe21fec25c870d0efe18d432f4035944a119c03d8035144e256c02d82cb1b71016e01a807b144e256c512833508ce1e9c1358db8806b289403d8335006a28dc0658467013e01c46fd80bd0596016c4ad8a251b72016a05ec07b08ce289419a87a704e209ac6dc8071145a119c51b8a25126600d456a809f00f627143498719140228cc027857904c21a34442854b0a420a145fb405b803a38f46dd8cb517ba0fec3228a2d0fca23a46b48bcb057a1c7c32783f711e628941ca84990b5e28cc3e98dd112462fb44f38e91167a313c64e8625197e016a016ca2d137e00b202dc0411cda28940278d69146628b44df85f10fca32d45ee87d31c7a28d464f814b0e0e30946b986610cf60824504805b091901ee64f801d1c7a37ec03d8dd1146601c43e980cb1b7635fc3d78cb517ba0fec3228a2d0fca23a401a8d69144a027c51b87a5017a31441de864f07ee23cc48285af12462fb451382cb13ce3a442338ca9032605941af8d731bbe239c6f98dc5180e376c5db8def17ca39043f381131cd902f605e86e90e3215e451689bf15aa17c40a9816101c219dc283855b1bf22fda0a9c719129e24cc07286fd061215e44df84cf097e19a4581811d8a0e2fda03dcc9f08ce28cc0388a37017a1ba43d3801d1c7a37ec0658dbb1afe1ebc65a8bdd07f6191451687e511d200d46b4811d18a20ef432783f711e624142d787d31ba2248c5f6807b13ce3a445128ca9032605941af8d731bbe239c6f98dc5180e376c5db8def17ca39043f38e6d01da09d46dc411d803a38f46fd80cb1b7635fc3d78cb517ba0fec3228a2d0fca23a401a8d6900e2119c51b8bcb057a1c7c32783f711e624142d78a330fa628941ca835f124e2fb438c8933146a2b545ce807b13ce3a4404f8b3d1ba202f46ef833b1be6301c5db8c650d9603046b988e71b8a376c6f78be51c821f9c73683bb05cd01ee51b894f0e3200d451685f100e228cc51389330a1e19ec34684b90a962c0c1c34035946e032c4f089d715aa119c5168a25013e01c400e8a33063a32ec38c894f0dfa02f43748849034e01ec187827b0f4a0c240a98a330dfa253c38c89bf146a0f3401a811d06a20e0c1ba83f5134a34d409684cf1a2e22643b8834711ae23740e281c70d2229120a9ca270d2624cc0a584d5123604e42eb867b11520a6415740bd8dfa1c6451689bf13c2275c2f880bc8273133c69f88090ee103e626a8d1a819727844eb8467145a17c4512809f00e228cc18d82c11b36369c41586e9146e26fc37e80bd948e2bd45b782db09721df43bf84cf0c6a197c35183c911b605a203cc23b00f101c603883db146102960c48a6a811b289404f8a3101fa01cc07c805d16d501c60528a31003a28d45198719146e253c0388139011a25745134071946e0294518801d146a01c4046895d144d02364a785bb179e19bc2a4407188ba28cc51b8a2500e228b451885f10e3202445238675097101c6512809f017a28b45198a370dfa253c38c80a5003a28d4518842300e2343443d8bcf08aa051c1a48c3b039a18cc09a40719462289451b894f014a0b0418d845d062601c444083a9101d01c67488a33003a28dc512809f017a04dc57e8a2d0fca2f741fd8645196a23a42f88e4d0dfa253c3d78719014a28d4518842305820c6c6de8dfb1c7a024447c831317a6291c0c78dd100a21e0c25c8037040e220c5308c65019639b41d6839700e2023454240bd946628dc51689bf0be21bf44a78719014a28c4160831b144e1a4c2dd89330a921af461d8bd3148e063c1d783a300a212e405e82070c022682071ca250b9e03e402880e28273215c4268a2d0be226fc1df4135946a0eec18d8019096217241b8895881532f2c64f8318814b02942338af11461029609a8139146e279c2338a310582007451a8a3302a626fc2f8894f013e02940548a2510b60634394885710a5054e09a895d146e28cc38c846714620c6c160830f0dd2291c2f8867b097104e64ae8a2c826f1c6451a8a3108460b041e6874d047a0e0c6ec8d5f0f06291a09ac467146202ac6cd8a27126628dc4f38ad508ce007451a8a3105820c6c5198719173a107444380ab061e1ba4523867b0971045e14f896a81ef0d74303850d063d036601d80d8803b007451b8d4281832bf406040d9879a2a1c0c582ac81ab0f3439f40cb9ad235fc6368c810c9e0f0419f848f06be) (ReplayFast.packedGroup 6 0x4e67478c42826b3a44461412b9d222312091ce911885044e03a84e4821308dc51841078b7a053a07cc6e30349039653c832681c71a2c0c140d9830228e2010c0211465034e0a0816e8197214451840c78d560e72060c7bf145502f61a4828e814f0eec28e40838bda289a030c0c500c101f6225832880f719bc51c401b80360ac2038c5fb146501b600680a680b7119c4154043856a070a00dc4250c49002600e8a35003628e451b800913ce2f3c38c8a27028e0d6a020ca3100c601b45534035944e096406c4009803628e45198a3713ce17fc36680091082165c23084c680131884519801b1472279c2ff8a370d9a1eec43d866b07860e8457d801d146a26cc0048e8f1afe153c42b894f0dfa1c3c2c08e4d1a3a31941c98c6d020e193c3328041144e314457e87190aae353423f8b57148e051c49080430c6631d41b580348083006c51c8a37179d00d66de8dfb148210a2004c01b1472279c2ff8a33144a027c51b8afb136621ec366866b1462311c3dd831b0786002419a8bf3104a253c48a4009803628cc51c8a3710f617fc4f3866b0d9a1eec1e18afb14620c6c1d089b3188e007451a8dbd17ba0fec3228035144a083c04f8e8f1bf635fc004894f0dfa32dc038871916ae248402d81470d7a24cc6e88a47031e31443198c9f0ef61e0c63a83bd014232a45dd80370dae236465f8cd51c9a0102038ca39144e2f3a02dcc1b00fa1ba455a404194820eda01ac01b1472279c2ff8a33145a26dc01a86a90a12190451b8ccf10f61b343358d9d0c321eec1e180c6806b28cc00d8a2d180228c418d8a39136e279c2ff8a25013e28dc43d86cd0cd6311c3dd83c300120cd45f988251a19002600d8a33147221ec2ff89e70cd61b343dd83c3136e311c667898713163004518831b0012131c5e78035144e020c13c40359472279c29f8719098e1af4523402190ae157a00dc02100362574513401b80e224cc5198a37006a01042dd801b00b621fc02fc94f16a1016e23b87dc808b24cc4ff403580e228cc51b801b0069010e0c786f3068d00d6349857911de153c4a786fd0e321f741338c7d157a160c16d84168043006c51b807115ca28b200fca2501fe010c0ba401b803e25745e58c4f193a1c645ee83fb0c8a0af438f864f11b2289400d8cbb1ad22cf462786250f8223cc0388a270082007c10785f90102007404f8c53008a28dc20684671b3636ec010894f146d008651389330082354420684671ad228cc57d8e91004221fc2dd86850d1a2a841c384a913521d9428f4021979a12642d78a27008239b46278a351a9e374451987d31bf638f464f82b106fa025c726813c8037007c4ae801d146a289404f801f00e228cc51b8afb144e24cc38c845d00b637447268bdd07f6313c1de864f167a2f2c31287c1193a191446c85bb173a10746dd8693129e1ebc6bf8e910af2083c3e98dfb1c7a327c13082b107b2123c48285af12462fb402f80e506be12fc6ef8df3180e06840ab820503c610540f28035003e37ec0388a25013e28dc5198afb1d22289c499871908ba007451a85bb173a10746dd8bcb189e327402d8c9f167a2f741de862505621a4c2bc826100be253c0728e4d1c7a1f4c6e883fb0c9e1f041ec835f1bbe37cc6038bb71caa35fc3d7864511b2123c48285af12462fb44aa807b034212fc6b4820f13ae278448386850d1a006c49986fd129e1c642bc89bf19f6152c5fb8639160616e43b08af4803732dc01080c1144a055c10281e50342083c04f81e3097e374422e87d31bf6270421780bd0f4a0cbc1c58e65160a39847288e4117ca37bc6ed8dc511ce35cc6128ccb039606c400d40c1955e12bc3d28b6d0fb602f4267813911662c0c50d8386806b248443f8035196e008406580e51ad23744512809f0fa637ec21780d30f4a12841978b0307161dec5278bbb0181034e21789c11ba228941078dfb086219e4374808116e6006c1c281cb0182293a065caaf095e1e945b687db099e2c0c13340c1984a2f946b98def11ce354a01ac01d146a16ec4998b9d0e3211744a78a25041e027c51985f1006a054c0dd87a51b3236d458784ce817b1bf44a78719040219e4374808101e6366402884db099e26a420b84fb0b060e1a03dcd691ba2393451986fd144a083c59e8bdd0fa6007471e8a3506fa35cc4738dc51bb637bc5f28e410b4a2c5472884970fd61f7c384878f1cc2397472f85d10e760e3446f80ff00860a0c203878b0dd21c1c5b78cb680bf289c04f84090e62005c08487a501f1016e51b8a27126616ec4a78b5110fe1c647368e4d17ba0fec62783bd0c9e289459e8bcb0c4a1f0464e864511b2007c0388a3315f6007451a8b9d08ba10746dd87af1afe3a442bc87d31bf638f464f826105620f6424789050b5e016c00e8a35173a289c22e841d0d26289404f8a3307fe208c0958151115a048c2ea84d50952128202dcd6901ca0d7c4938bed1ba2377c3cf893111ce1cec6b98cc518ca0fba01ac01d146a16ec4998b9d0e321174349894f1466143c01a84cf160612840a9403589de05c409d8a25013e28cc2f8823f0a4212bc08281b701c5007e51280bd003e256c19a82090282079c6c8401f88ba32d45ee83fb0c8a28b43f288e900b635a403d8c51077a193c1fb88f30f5e35fc4828a33146e02f457e807115f63a4401a8a250fa6)) (q (ReplayFast.packedGroup 6 0x27b400c887f1a6d01e651380ed05fe317c0c78db5106a00642c0849e809328dc5198a2d137e001c00480d70dfa253c2bc8d1f003100ae51b8a33001227b4003872d0f6e00662bc88b6800f002400e8a351466001c00c80bd0692092a00cc019003a28d40038a33001228dc01b8351069e00ac5138a3106360b044e681ae803300245198019003a28d45188a37006e001c0158a2700920b0403c802b0282289a03cc0791462108c4ad8bb117e9012629589ed1102153c38b87b711a213746bd8742803300ac0248a25144e006451840498056007451a80071466002451b8037069e0d445128099144e28c404682c917ea364c0248b2f0e3a256c5198009146e00dc00e8a35000e2fd41ab89ed110235ec425894f0f6e23445e184350e862ecc417408d945a001c00e8a351466002451b80371462108c440802b144e0b04046807917622fd44ad8723137e27b46bd86fd0f6e2344119853d099e1cf45c9824880f301e4513408d8056050451340078056289c5198009146e00dc4ae8006806f28e42ff86b6800f00dc51680070056289c00485f1146e007451a8a3305fe1ada003c009145a001c3548a330a56142451b89bf0be219043948d9d0056289c518801d146a27b41d886b70582025404680090056289c518801d146a28b42f88a37146627b41d886b70582025400c800913da001c2958a2d091628dc51985f10d6e007401581b1144e00dc3918961068a029c3da80a4811b08840468841063606ba046ca3714661bd40158a27001214ac4f681e7091606c4391884f003a28d44b0834502da048461f803b007a05ac39a828d1b3e1ed45734007800e00ac5138009006e007451a8a37013e28b451987b305fe0c0a003c0090056289c51b8a2d013e050451987b30606001c046409f9472007451a802b144e00dc17f809e814f27b451a8a87126a0fcc2e08667014d027e00e802b144e28d45188a3908460b0404a8a37144a28b401b8335013e002439180c70056050451340c7811a2f5c05384b117c1029e4f68a35150e24d461f891e811b007451a8a31058200dc5128335011a00ac5138423012a258405380090056007451a872313da28dc543893507e6002451985bf0b822f0c0158a271462007451a80370e46108c51b80a50786199c07286fb04860e3c1bc40a783ce2bda052c02b144e007451a8a87078e048451882c10796027c4ad831b0846013c51b8a33137e17c4004835d1782141c089850d01c62dac5bb82e1063e0f7c5c58363024a047a04aca31146a08ec0524037946e28cc004802b144e00dc04a85ff0d6e25740db4095946e28cc01b854f00121bf4396884b129e1ddc3188051036e28e4004852b0e5a28dc4a789ed0056289c518801d146a28cc03d841d17aa0c1426e89790e86234439a866718fa03dc60f4037801228dc519872d129e1bf401b87b3136621ec119874e806f00ac0048a3714661bf4396884b129e1ddc3188051144e007404a8a25147228c451a842306360b041e5809f083a0c1418084510f0625e407a8037085a08d41bc838906ca04541bb4095803a28d45188a39084628940048a3714661bf4396884b129e1ddc0158a270582006404f8095028a0eec31980ed0f0600dc1a28a85047629ac0878162812b28e45128a3714661bf4004872d1096253c3bb802b144e28c400c82c1145a031c2f8801d146a108c4f6814103ce12e433a83f3014e24bc5438b010476025453541b7946e28cc2a78009145a17c428489bf1372296a0d7c1af146106c6004852b144e007451a81e70916372a0d7c0730f962dda015c02b146e2f3a09fc06d14620acc28c4005944a001437a813e831b0204633408395d6020a0c3c21f1b5503ae37e841881bb063423d4095945a17c437e894f030e28b44df86fd129e0dfc04a80dd1a6a1764075418789721dda09bc5f31785037651689bf0dfa253c1bf8777030e23745d1407d8246120a015c01d146a28c4004802b00fa01ec19b8a2c80fb002451b84268057289404f8a37146228e4160831b003a28d42118693001228cc2dd89ed036201ec1a48cbd08b228b444388a112661c8c4df850f0c6235ec37e894f0d7a01443bf87810ef612e449080c7040e1a8c43e8bd702ae07440d4807d03560c1c18a8339005624cc51883b5026e1d2c2ea402b836e206c3da8bc3094624e4118824316f62fe453281af01ba0e241ea802a836f253c4178093040218dc14885890f2a22620d8c009084d06be53282e100ea1f545d68af9010214042e5805109e106467208190835b28c403982f70aed069609a8e65034a120a0c5c85715de15ea0c4c951031505de51382d90b120aec0de41699c8205dc0b48b15028e06220d3c94f040106962d08122832722543bb41919c7a05a458a85a10246120c0c6c3911c9a25420c2cd7f120a1eba041c083068d05866b482e319522f341af816502c22fb46e2894111ce051c6b9847b04ca04e46628ca10b422904611416182ca376c5f681611282301c0a3872f08f639940c2418b828e39940c4c483030b168409c407f944e09cc03f87d8815f12546f880ae830737bc2484181917a398a0bbc69d128505c634e8e5682df2edc4a14169976e395a0b3cde11be905966ef892882c3377c6fa415b8c8a23a20a7c64511b1002e00588d88297235446c41479d1e230a09ece8f1189) (ReplayFast.packedGroup 6 0x17451881df035206ac32b407188ba001c51286a1146e006400181591462054402e809d00ea28cc51a8a27125a163c0f88b7503a601c203ac6270356195a038ca2d137e28d4434892d0b1e10f422784a914762fdc69480ef0a0e139c5cf405d800628d451b8869000e28943508a2d144e24b400c8209013a253c2fe89af0b7a13d40f8894f144e143c434892d0b1e28cc4df86310dfa212c5e187e10fd9000e5198a25146e001c3508a27003224640038a25013a01d4001845d0bbd000e51882c10005016617582ef148500164df86310dfa253c028808c8007289403880070412027403a84f5009628c4211800314ca08d40038a2500ea0fac26c4003800e28943508a270132006451b8a2d0a1e16f45e18209013a01d427a8071009e274c4998a310846016411a823b0006012c3508a2704120fac00289ef03bd001608d831f187e0d7439b4003945a26fc51284b1000a101c2e581750dd2020402e86fb0fee0d14694881300062e7a02cca25009e28b44df81e91462082404e8059166a101c2e581750dd20cf419880810dea1bec3fb8d2910260bc417a80e114860d1c1eb8003151d02660038a2504121a8400c8a3700ea01c451389330e4628c428d81df035206ac32b4071945a1f9465a8007144a327c3508071189e2cf45ee8ce1179618ec3c5878f00e235a40038ce117ba28943508c4f077a0fec3278209013a01d427a8c9f05c62f346de8ca91ab2025c6b988e71b8a205c0b38a3700321c8c6bd87810c6201444a786fd145a26fc513850f029e154424c85af03e228c42118dd102ca1f7c506849b013216f45e1808c8133253c51389330e4639b41f9851b0dca27544ef802b00fe060a046c08d019a05d203ac007144a1a84513893300321c8c51b8a3102b205440aa851b056601d4164885a80eb28c418d807480f3143c0aa8151056624cc3918423048608d42518a7507d62f0c1ae8c0517422fda02cca2501fa01642e5407580e2001c51286a1146e006451389330e46056428d8a2d0a1e01d41f98a3102aa054415980790356195a044c7e3003d021e3fd8af90dd20632042ca2710222eb440585eb179101e649987231462108c5928c0517ea0d7403782e10486039440f84a280eb36f45ee83fb000e28943508c4f077a193c0a78ce100e235a42a8809d041228dc00c8a2712661c8c0ac851b193e0b8c5e684990b5e0fcc4ef89d5146205540a882b3084639b46bd835f129e1b9402f8b9d0f021dfc3bd8e3d180a2a2c5dd80750d0632d44938d7311ce31946e28cef1ba212246ed80bf00f200aa038c071000e2894043809d08ba177a038c007144a082404e808709ea01c4036804f14620b04518823d064a108c512809d0e8205fc0658411166a046420385cb067a02240424095944a1bf40498175018a0f3c25840898866022421c4087944a01c4518832502a204fc12b82f280e328c41608a37003218c40288a31047a0c942118007144a1a845138209013a1d040bf80cb00e2212c4a7872d0dfa063c3188051084605640aa86e708222fd404a8127010e0684592854880e313d459a85cb010202640f88019109628dc4a7872d0dfa063c3188051146208f41928423000e28943508a270412027428789bf011a1a3c57c807117861a5c10683570462179469a8bf517f10266516845d0bbd02564e08a25041202742d680f301fe02043f982270d2d021e08c823d0846289404e8433086e021c0428a730c1e044407f8101078a1a22046c6fd109628944df861702ea007c3a780fd018a0dbc1e7834480f7379c6f482ed05ea2a6203cc7af1afe35a46de8a250d42313c59e8bdd19c22f2c05480af0f163314650878f14821f7c0c14075944e1614598807f0bce2f22024c941034900665188007144a1a845138209013a0f6c22e82c106360c3c61c87190dd228cc00c8a350b1e24b451b86fd129e2f4c523877910d210f40c786e50b7a0e6c62a867f08d21d1c51684b9043207c451d82fb13ee2274381899b138500de00386a1144e24b42c7809d08ba30e418d82c1061e08244d6825f09b22d0c0ac8a7507322b7c03780e701b500665128a3105820c6c003845d1466027418786e907b61c643508a27084600244998a370dfa253c523877f006e31ec4d9857112e625d44e8896713b6315425c8019145900de0038a250d42289c4998a3108ba027401b841d18aa2e7201bca3106360b040038a25013a117418786e907b628cc51b86fd0e32253c0c78009148e1dec5dd8dd11b7a2f743508c4f077a0c4467083fb0c9e327c1718bcd030a16bc1af8165144e24cc6b48ca91bf639b41048a2d1ab226fc3868d7311ce37146ed8167180e1b7c01b8881173a08cc1cd867f134209cc3a3850117ce07c43f98563005500de6de83bd000e0c4467083fb0c9e0b8c5e681850b5e0d7c0b28d69195235646b988e71b8a376c0b38c070dbe28b43868cb5129e1bf47368a31198e068c6328d39003a00ac372886907361d1c375888f0b3d00ae71e8190803b36f45188be715b6379c6f488590fbe0bc43a2878e803328cc30b8a9d08922b2403a82e105ca090c4068b1f09922ae41a34009813a28c422e8c390582011c4d6815109b1001e00c80091466001c0944019805601245198007146e2bec00e8a3500f6002401b8459144a0d243ce884b0e5a1bf44a78079129e)))) (q (q (ReplayFast.packedGroup 6 0x82404e804b000e28943508a27000628dc519800500c21e74391809d0412030c499815702b205440aa83f313aa277c0388a25000e021c49e800702aa28943508a27146e000c04180c3013a021c31381ab17ea0fac0d18a33137e143c4998157000a0184391815907e6054441a85790f3a013c10483350bf2208426180b30cae00b404081f9172e2bd2038ca2d034224f45a1817700e2130c0f5407182aa0544512809d00e2033419a84c302e60c52025c4f50096077a043ca33146e26fc003800500c228943508a27010624cc0ab872302b20fcc4ef89d5000615e43ce809d03e201140bb808700e21bd40828521126e15fc2548d288107001c0028a25013a0824041800500da28940a88704810713d402581de80e328941048be114be1ba44ab4061944a082404e806109ea01c40ef404b835228940278209013a0cd402584c301662f840668bee80e3289402589f480c305540a88a25041202744fa83350986077418780cd17c1001622e8004805728cc40081be800b28dc0038a25013a082400186a1144e28cc37e800502ae298c27a8545034607c45168091137e00ac3ce884b0e46069a015c003000e2894350809d000a298c1048a3702ba055c0d58545145a289c27a81f1034602440158959129e28cc37e871902a6064c3748c90805728cc4df86fd08121e744a7872d0e9d001651b8a330dfa000c3e98dd117ba001c51286a1189e0ef41888ce107f6193c04e8209193e0b8c5e68185195235fc5138e6d129e001451b8003000e28943508a27005605644a78a250d42289c38c8571126500ae061815502a2130c030400589ea15140ef81f1145a35640d189bf0a1e2b1400287191246024404a8dfb010601ac2bc819302a6023403886e90f4a1e8c2508ddb19de0c3c10680bf17ce026c24d89770055025604c8a32812319246994083835226b41ff84c280c3001c0aa815102b228dc4a78e6d000628cc3e98dd117ba28943508c4f077a0c4467083fb0c9e02741048c9f05c62f340c28ca91afe289c38c86e71c7a018451b8007144a1a845138159129e027438c86e71c7a05547368a330dfa000c3e98dd117ba313c1de831119c20fec3278209193e0b8c5e681851afe068c34181a107d62b140028a2d124626fc0418a33034228b44df87e51ba21f4c5ee8c4f077a28941888ce107f6193c04e8c9f05c62f340c28d7f0d062b140028923000232d4513894f0e321b9c71e8e6d0dfa2cf44d68d7b0b1a1e744258bf706121d3c118836d18ca1ebc329878b179635d40e0846f00e2371c5348ddb091202fc0158183090e31d41178a18810701ac2a4807114d212240468ddb017e00ac5f38dfb105235ec4ea89df0612020c049877d0efe1a64048406183ba2d0c63f81eb03d2079404f8007144a027410481dd146e31fc3508003012a001c512809d041207740f28a37146607ac350871902a2253c37e80030846106c03086311af61e743a7805114b60dbc0ba80810962040c06280c9019a29cc11c87831116049c53a83c504be0a2a04aca3303d61c640aa8151129e1bf42078c0517ea08cc04c8094813f35a43d789330a92322c489891b124635c46dd835f14d2122404f879d13aa277c0bb8092813f38f46fd832f180e00ac5f38ddb1b8a01ac6ac842f1c9a0e2c0a140998f3a1d3a04aca330dfa289404e878d00c21ba468c8ade80c307a451986fd144a02743c68dc10dd22f4c5b88af500a2020405880610c1d02464018a44811b28b43f28cb5146e253c51986fd000e289464f80030d422f746708dc51b8e36ec3c780910f16064c63286528107289c4998a33008a24dc5498a071086304a038c6630f5d001648987ae8007000c0038a25013a28c4104815d08b6298c0d58c0902ae151451684f503e21a845138a37000a0f740278a33137e01c451a84231266143c046813b029a15cc39080830b7a2f0c18d8094811b28dc003800302ae2894104809d08b615145168a3102ba13d453181ab000a28cc4df826d009e20e460481a3011a1c9416380a30192297c0ba80810dea295a046c007000a28943508a27146e000c0ab8209013a116c2a28a2d07ba298c0d5815d04da28c427a8a3300e228d4287893304b6108c4df804f107230240d181f1011a0d2451689bf08b61bfc37a86fb12d628ec05a863f06ae0472046c899011a180404c8a31144a027401e84a901462f0c11a8b3502e902662058a3b1b860d1a046c90b1202225a038c003000e116c0ab8005144a1a84513892d013a298c0d5820902ba28dc5188c09034613d42a28a2d137e289c2c78a25107207c402e85070c7e01c4252857280e321a44df8bfb14750176227820d00e1001651b805d000a28d2044ca2d137e2894104809d1bd209cc530808901c1001651986fd0006001c512809d146208240ae845b14c606ac604884b02ae151451689bf0b1a1cb421184f50d42289c287894f126600140c782c50f622f0c1068357046215fc1f58a55046a14042398a6480eb07540ff405d946e000c512805d146101c649f8b7506f612a42a0405d9466001c04e820902ba116c53181ab1812055c2a28a2d0b1a13d43508a270a1e24b44a786fd089e1504106823116e900663ea80ef0c962952001c00700ba068451284d9000628d451b8a25000e1a8400c8159144e24b42fe405d88ba001c512820900e2) (q (ReplayFast.packedGroup 6 0xc6c08980e1068e12ac04a80030012023451b4095946a108c16080918a12213c23e85770f3607f40e48293102201842b44085925a28b42878a330a12213c003862703be075c10480870f6a1ec45e1820d02f22dd203cca37144e28b42878a33137e000c2848009000e28c41ed8af3109e24cc0488a35084602145138a2d012228d40ac8151150628c4159809514620544159842308be00241ed8a371466000c414881f0bba01e437f8bb114ea2fd41a140858132027400082c7069e08d42948b25034602141038209166e021c59584b7178620641424085946628b428489bf01c2299451883db144e143c294893315e6277c4ea809f0f6a2f0c40c820d134e041c04280510135027e5328a271266277c4ea8a33146216c418d808505c2044c106409d946e28b42878a33137e000c2848009000e0f6c57989e508be213c1f581df1122075c1048599010e1ec45e18819104e041c11188bb0f6a1c9410688b90416247204dc4fd15f22ed445c88bb1235021e5198a2d0a12213c04340999462108c51b8a2d0a1e28cc4df80030a1200241ed8af3064a08f404d8001058e0d3c12b8741164a091c0d1824515f203841068098813728c42118a33000628b4284845f0012001c1ed884f146e0fac09f81df03ae0d441048b25058a021a04cc0370d2d021e2858529010d02565188423144e24cc5198a37145a26fc00185090012001c1ed89df13aa0c9409f823d0e820d3c12b8247164a2be40d180e10109024651b8003001228c41ed845f00fa005400b808d144e28dc434893302ae056402f408d87b6289c516850f1466113c294858f126626fc284845f109e20a432b8281010e075c60e81a303e2017407084f9068e124c3f08480810f28cc51689bf05522d6203eca270b1e28dc519844f126628b44df8003000e0fac313805d06ba1ed42fa8a750032077a030c6a70d5e2912024ca27126605dc4ea8340803308241038a27146628b4284884f00f9002e513831d126628c44cf81090b1e1b743eb859503a6128c275880113461b2455287c6801328cc00188570e3228dc2a78a4700120184513895d0119002651987190006215c51b8a47000e1174055800902822ab44ae8479040e068c25c4009800e02ac22e8a330e32000c42b8a37148e153c513800902ae177c516850915ca03ac4df850f0e1a28c4167857b187209d413b83a907d6082c60581df0c4e28d459b849d10d20f9469440098012289c4998d69000e33840018a33146e319464f846d0016154422e8dfb0e32215c523877f0ef621344a786fd0a9e37447368083145a142457280eb137e143c3868a311b7a0b3c3f9857b0636021c0018a33146e153c42b80070012289c0418a2d0a12143c2bd86fd137e1fcc5728dbd0e32291c3868e6d1ad233846328c9f08da002c2a880ab08ba37ec426894f1ba21a94373839b0032081c59b8b59034616640ec8dab04e63934115821f00921cac30f4087946a38f421180870346331c6028e4d046609cc34b804905360ba2046ca33145a142407589bf0e1a04da030c003000e018451681a118d6020a043ca2d137e142442b884d1aaa03840438a2d137e142442b884d1aaa038435386af1b56154c10f82b71591021e35386af1b561a5c1f98553043e0ba434d8ac90486229417c83b280330e6c51689bf0a12215c42684f50cfe07c400c80e1030d020e49980ab08ba253c51986fd0e32215c10181a10bbe3154270802d02aa2d4451a84c30cce35c40f585050ce101f601f8bc5147a16dc2944071825601f2004c003000e002451b8ae5145a080c0d08087001228cc0038003146e2b94516802b0e5a0684635894f0a9e05640a88155011a2b940a08a2d0056080c0d08c6b144e01c451a815502a2117c261872d129e28cc37e854f03d602541228082811b245456786670a0a1494347845d098625ba043c45d03bd020e33382328057080c22e80ab0056177c0168155098901266bf83f7179a061464585af12462fb44a081350906048c2d08e650e5e301c53487af1a0900260248a2d001225745134009800e012451681a118d6080c0048a37123201c451a845d0342080c51881df005a0554159817f10b501c64a7872d10d22d2c4d7845f03bd01260048a33000628dc2a786fd129e03ac4df858d0f6232ca023c1fb039e174a01fc7ef166d002651883251b7a00245ed83fb1466000c42b8d7f1ba2001c6708dfb08ba02ac1608719187210fc64f89ad1cda028431381e7144e313c1de82e307fa32a45e681850b5e00ac5168d590a12010c51b8e4d02ca153c37e894f01d6143c4df818f0a861fcc01f8a31058202ac22e843f187205640a886e7008e28d201fc8910b3209cc34b8a690e82301c51a8e3b09361cbc352804880571174101802d007d0026519800310ae001c04e82090d42289c51b86fd129e00245728a2d034231ac038872d0c621e7448c818f0ab2326c0158021068e162c22e808280e3082404e845d07fe00b44114009800628cc51b854f000e1a84513809d146200240308a2d03420b2463589190e5a253c22e80708107001c0d0802d0bbe31fc0aa84c280e306842ef8b5509c20554163885b1469018651980eb0a1e2f0a025c7b5168d00de2948df6801328c40038009006e28d2016c1510352077a001c45d0005001649987230a35000e0038005144a) (ReplayFast.packedGroup 6 0x143c0168a25063600441ff86c5063e019c01f82c50f761ee45b4820d0d8d00fe38c8a330dfa253c51c89b317020804271827d11a500e62418e610e1204e2007cca3009e0a72002cdd11b7a313c5c28a39146600845188a2d144e143c0168bdd077a193c1718bcd080632a46ac852f0b5e35a404b81651a7228943f28cb5063637ec0358dc51bb6059c00e8c070f26126c4a8800f058a0e84187832f000a0ce41c5400f8e32289c4998a330dfa253c51687e5196a28e44e889db004237ec4d98dd1170208044c78987109238f42f48e411a922c54728878b027a1e3c24187df027216843848e6d1cc206044888d8f001e125a01bc0ab1466256458b88d3004e1804100402d94661bf40998419031627742a7402b83ca323200bc19d18e50046008801704be2c5a00cca33144a142451c85f7136e2cdc1038019007e186c30c8046804328e43d989e510f620fa00ccb291471003e5138b310b0a01fc2f3838080171c64513893302ae05640008a390ae2253c51b400998ee31e40cd8195032e0162002cdbd170a02841fb8bcd06be32d41de8d39195235640358dc51bb6059c00e8c070f26126c0c4400383e2079c6134001800e003c10181a108ba077c0a08007146e00040078203034231ac0ac8003144e0014499872300f2277c519879d02aa054406180ab09862d0c0f580490125000e003815502a2313c5c2800f034231ac5138933000239b451987d3001237440018ce11bf60f6c015845d0156130c6dd8d69144227143138c9f01a20334050814b17e22f2c2a8842505c62f3424c85af1246006465b802d17b60f9c31d80c1012e35cc01084ff0016084c0be8dc50f0e1e2c10e87190f9d002e51980010fa63744004800707b636ec6708c9f189e2e14050800f03421174055862702aa05442618a21179610941718bcd005635a40ac8019144e03345f880d1005a2f6c1f380c1012e29a40a58551093216bc4918dfb180e126c10180210102393419081f7146e030c18b8a5d15661e9c199838b12822d0c4e28c6b126639b40058e3d0e5e39942d0807110f6017a010c00f02aa05442618a27034211740008a370186000c01b8213004231fa01bc007001e06845138c6b146e000c01b8131010500de003815502a2130c00781a108ba02ac0048a371466000451380c303d6271401583db1266000c01b801504d60d3c31187a70dd22bd4123824309461ad42758386806f28cc0038a27018607ac10180ab1686189c0ac893315460d743938387008a12a42bf8ae8805b11746798069156500660008a3715ca000a007ca37145a00045728002800300044ae80070002050401b8a37001e28d4004800714620f6c434892b00021a840018a330282079c5168509137e006401c81a3151a00b41038aac805b28cc5168509109e00b2007ca31058200044ae8007000205040078036807328b405d8529183a166c5ac403788ba356a007c001000628dc5198009145a26fc2848a310636001c0d58a8d028228c40558a2f12b633b459c800f17ea045a007c00703562a345188423028202ac517895b19da2ce45fa8235045a08a4150806312c2038a000ca31000e00040d08203144e003c00483db146e1c8c499807908ba077a00cca330f62142a000c45d0156001c51b800f001228c41ed8723144e24cc03c8a2d0a1e28cc0018001146e003c0048a3107b61c8c513893300f2000c0428a371466000c5168509137e068c0708007035606a45138933001228c41ed87230a1e003c4278869089e2d0429480611462003c0018a3300120f6c3918a37144e28b4287844f0a520b04499886916820f842c781a3137e1424211803706ae013426e85411786038c41e81130332006401c81ad02162a3a01bca310846003c0018a3300120f6c4278723146e289c516850f089e0b044998869168214244df81a301c206ac0d48bf500fa08d4532804b11d60174106803704da30746aa8bad048e09fc21d4061919e01b44348a271266233c1ed884f0e46143c227852905821d242c7850903e201743da84f902260c6c385834701f2195c02388cb119a0182036c747183a2cac6aa4001946a108c00081df03ae082404387b50f661ec43928bc3041a169c6028970800328c4211893300120f6c3918a37145a143c51989bf0006142400781a301c200041ab806d1786142c18d8281033214a45fb825d058213740898347107612ac0484001835606a4518842312660f6c391850f146626fc2848bf507d60acc000823514ca012c106803707e62eb4136824715f101e60ab815907e5012e286804a805b2cac51a8a33145a26fc284897f1aaa25ec37a8359050e2be2007c00f00f2003c0048a3107b62bcc4ef89d5125602ac0164079946a02ac5188423146628dc003845f03ce260c51689bf000614240a086a100120f6c42784790bde30740d18b59166e166c0438725104e2f0c5958357147611c437a823515f22034532402d946e28cc227800708be079c4c18a2d137e000c28481410d42213c23c8c1d03462d644be859b01f602b40438b2b10322f0c51d81790db21d7a007c0ab000e28dc518800f034231ac22f85df040600b451381550da635c4499805e801f289c0048a3107b62bcc4ea8003146628dc5168509137e143c03c800d06ae003c0aa806d1786142c2d88281126614a4193825d1a52))) (q (q (ReplayFast.packedGroup 6 0x1ef4660400f800600ec4a78001147226d443d85f714620c94005885f0e66311c2158b0d171a28d416b845501a61c6406a80530c9a2b4c499800f16fd002e00180011472001c23389e5168a0b445198a250f7a03aa004c003000228e451b8009145a21ec4da8733146a11542fb885f1c7a00145188c4707f2253c0f381410016004400380011472002451b887b129e28b42fb89b5188e0014518871d000624cc5698013001e2b8c1e98a05144a081c3748dac8023372c5438a331ba200841d08a411bf600366de87af1afe35a40038ce1145a1f9465a8c51170a056c2a889050b5e248c5f6800107c6193c1fb8bcd06be29a460380111ab201ac006401187c6327c654400b86361c741318b8d15a601bc0a48b708013000451c8a2d0bee001c0018467168a28945568207146e28b45198517146603ac2a78542800b26442fb89b50f59000e00380011472000c51b8005146630045168881132226cc3d087f91126068c0558a270da61bc430186050d8e24ca002c719000a28c451b80031102289c0008007129e2b4c1d383a9001228b437881a3146628e401089b3188e2dfa004c3a9074e220451c85f7136a311c1688021146500166de8a31146e000c4408c4f170a289c0008a39000e338423389e51bf602ac18d80051442277406782c3146637440058a751366053c2b6802b10c2263c51a8e3d0012080c5518609002e327c55881f103d22d8403b8ab3009a00bc5ed8d6907a21fa460183bd12661544199838b007a03241718e4d17962fc45e683e7003612641be85af012e35cc0b28bed128200445348c070e5e06247328e6d027a0e7c48884650baa04e430d8709199a39847288e4117ce376c6e287870f1618ec0da8cb6802301ec52083d7011d00260008a3913ca119c5188a2d144e24cc003831b015628841618003019e29d451989dd146e00040758009144a077c0458b60800b28dc51986fd000228e44d98007000a080c4a789e50156119c5188003144e24cc008815707520e7c4888b7f194a182400b82c500ae07c401b4011944e24cc51b8a330dfa000451c89b3000e001410189e50156119c4a78dfb1462000c440805f073616f42db867f0da6005c2a1819f002221844c78a351c7a08cc00e4005800228e451b89e5015628c42338a27145a143c0168a25041228cc00188811266006451a8cfb025a007c5168a37129e000451c8a330dfa000c440800708ce27940558a31144e143c0168a25003228d4632859d1c9a08244da831b19c20e6c2de81df03b600ac2a1808b03d2327c100800518260ffc15f401f80be055c1d4839f069a2c5c01280b68033253c51c89e508ce263c38a8b810f7a1eec168820d07521b9a005cb85193e0282004c209144a080c5168a3310ae0062001c007144e002c0048a35000228e4438892d131e163c433828906d228dc0148a2d0156000c00f81a30c0a21bc2b68ca5006622ac1fc8255004e3132019c01308a6094c106401f947221c452c8a328007289c0058009146a000451c8871125a263c2c7886705120da451b8029145a001c10180ab08ce15b40ed800303e2243447e87950fc201d400f8a331366165c54a401f8ee61be4458801f152900a60008a3910e2263c2c780070bee2e044da84d311e21ef412a8cdb1462119c4ed89d101560c6c50289dd003e016c3748207040608244a78a250d7235541b38642804f0834475817b16e9007e49681db00060b54108820c8007000c0ed4015947228b42fb87e5196a35a46548d591ae6025c4938d490f161e1c6e28cef180e126c4a0814708f604e42d08e650e5e1e4c71e8be702be1bba009c46108ce2b4a007ca3913ca0364287894f025e16f4120400d9b8a376c5f38e4102e22c542d0813901b900260008a39001221ec51b4009801228cc5138001146e007a004c0011472279400384671466003c00a8013001600342b38a2d180228c418d80ab05860c3c0378b6b02221ba46de8d79189e2e1464f80a107ee053c6708bcd091e06142d78d7f00b6285c3f28cb51bf615b46e88a270f5e28dc2878a470dfa00b426687810e1a12e40448a2517ba01441038923167a02e43a38339077a319402a81e903ca1c0c65485cb071638f46ac80fd17da010c0048bcb14d211bc3b78c070fbe35d40e0816f092e37146ed8be71c8205c458a88bf027a00e2007ca33144e000451c8a37136600a45138007001602ac0008a3908ce003c00b8c73040628dc519856d112628c418d80211bf626cc4a786fd0e3200440138861131e38f42218233025a00745598d79061a013415283ec80530fe43dd87b9041a253c5cc401f947226cc1fc87b90f7608344a78b98803b313c5c28c9f0142053c0038ce11ad215443d7820314620c6c6de80ab146635fc10089050dd2215c4698c130b5e306c00f8959057e353c736802918ca06cc00e402792660b143dd87b9061608344ac805e803b32dc64f8007040636f46e88c4f170a289c0008ce117ba007c1de86d7179a0d7c0b28bed1a7203040358dc51bb6059c0138dd114662f9c00e8ca71481009e6038168802302ac0088b13156200cc0138888801f002c0008a33146e008451c800708ce02ac2b6889314620c6c5168a270a1e00b45128209129e110c096800f18ca26cc1198e4d193e1d1c0f281e9017233840028933000228e40558a330042) (ReplayFast.packedGroup 4 0x28dc43d800316ba28cc4498dbd000a001c0a08c9f001220fc3dd8c0d14621c64632846d19c2253c56983e307fa06142d78455150e079c6e58c511a1a057c71e8b8313660fc462380211bf6374410181e1033e06747368af71a9e08ec535810d1c9a03c46af854f083e0582005c1e716d60104032803101bd002600380050406000c2338aac800b28dc0028001147228b42fb8a33015600340008a37146602ac5168c0114620c6c51c89b510f600142fb800b188e003c00481ad0a12215c37e8538801f28b43f28cb5000228e400280031466300451b8021000e02ac4da887b00160fe42cb854718a22e140ad8ce10282113422b80351ad215440f38dcb074239346fd8dbd15fa353c00780231482327c05083f7179a109424c85af002a31942ab400f800605040f38001147200145168a33146e02ac4da887b00160fe42cb854716021154543400d946a263c0af8b8108ce165a005c0050006000451b8a33000e02ac5168a3908ce2d142cb80eb14490026512820901d100160008a2d000a30045194005945a002451b80050e32253c0008a3910f6000c518800b001a0084519400d800228e451689b50e6628d422a8e3d0bee311c51881e7028237ec5bf8e6d15a6372c5438a331ba229040064005800228e443d800f132218340028b8108ce)) (q (ReplayFast.packedGroup 2 0x263c004800316ba29645194005800e0014101800303ce05040f0800b12b606740cf8ab3000228e451b887b16ba02ac51980211366224c51887d108820a9415381f48017000451c8a3710f6001c00282030006079c0a081e1033a2d745c18009146626cc4498c4707e228c418d800d00e6002a006c0011472) (ReplayFast.packedGroup 0 0x28ac5118a29000228e40028a3510e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000000a000000040001000000000000040084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000a000000040001000000000000040084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000000a000000040001000000000000040084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 102, 156, 174, 205, 207, 235] 0x8000000a000000040001000000000000040084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
