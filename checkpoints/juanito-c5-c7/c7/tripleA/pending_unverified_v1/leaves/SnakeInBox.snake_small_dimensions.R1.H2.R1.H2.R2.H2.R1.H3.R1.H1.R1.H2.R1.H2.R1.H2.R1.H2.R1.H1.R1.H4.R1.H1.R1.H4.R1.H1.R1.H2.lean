import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2023c4708c1)) (.fork (leaf 0x113183) (leaf 0x1458da))) (.fork (.fork (leaf 0xce15c23807) (leaf 0xe8dca252)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xbdd742e6)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x112e1e26a)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1021c430851)) (.fork (leaf 0x115197) (leaf 0x154878))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xfc5f13e0)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd5da4346)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x13c848)) (leaf 0x1e23b468871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1322240c809)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xf3de03be)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0xcad8e240)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x11f637270)) (leaf 0x1161e9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb355f2bc)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x10915f) (leaf 0x108609264)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdedb624c)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13f84e)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(inc h 16 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 3 7 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 19 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 31 6 (by decide))⟩,(bitC h 51 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 38 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0xf3)) (.fork (leaf 0x19226444885) (leaf 0x148860))) (.fork (.fork (leaf 0x10614b) (leaf 0xeedd63aa)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xc3d8023c)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11862926c)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3345688d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x158880))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1035ff260)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12581a)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x13065927a)) (leaf 0x2023e47a879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xc21741081d)) (.fork (leaf 0x13a2644a885) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf85e925a)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0xd1d9c244)) (leaf 0x1141b3)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x125e44274)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xb85692d0)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ce12422)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe3dc024e)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x142854)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 5 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 20 5 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x5d03a)) (.fork (leaf 0x12e23c43883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xec5d1254)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xc0d7a2f2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d21c434829) (leaf 0x114e22442)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1021f43886d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf825e)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1322540c815)) (.fork (leaf 0x15e23c4580f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xf5de43c6)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xce595242)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x12263d272)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb5d642c6)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xc216428821) (leaf 0x10ae0e264)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xe0dba24c)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x13a66d280)) (leaf 0x1fe3dc778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 17 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [56, 20, 116] (by decide)),(prev h 28 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 1 5 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 39 4 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1201c02803)) (.fork (leaf 0x113189) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xf15db256)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc758730c)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11be3026e)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x119802)) (.fork (leaf 0x1422744d895) (leaf 0x2bb))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x105e04406)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2782f02003d0740d01601c) (leaf 0xdc5b1360)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x13365f27c)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xe21a418829)) (.fork (leaf 0x13e2644b893) (leaf 0x152874))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfa5ed25c)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd3da0246)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x10c175) (leaf 0x128e4a276)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xbb56f238)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xea19431845) (leaf 0x10f617268)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xe65c5388)) (leaf 0x19231c44849)) (.fork (.fork (leaf 0x1021f438861) (leaf 0x145e84286)) (leaf 0x2023f47c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 21 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 10 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 27 2 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 68, 36] (by decide))⟩,⟨⟨(up h 64 [62, 56, 48] (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x4e01c)) (.fork (leaf 0x3105209411021441004) (leaf 0x14685c))) (.fork (.fork (leaf 0x105147) (leaf 0xeadce252)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xbed7623a)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xd219424829) (leaf 0x113e2043e)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1021fc3085f)) (.fork (leaf 0x1422644a889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfddf425e)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x124898)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x12c6514a0)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x15e23c1780f)) (.fork (leaf 0x15a2344280d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf4de23c2)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x121892)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0x139842)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb4561234)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x109e0c264)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xdfdb824c)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x137e6827e)) (leaf 0x1fe3ec7b8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(filled h 13 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 4 2 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 38 6 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x19226448889) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf05d9256)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc4d82302)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x119e2c26e)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c2374688cd)) (.fork (leaf 0x17626c4981b) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x104e02262)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdb5af35c)) (leaf 0x1121bf)) (.fork (.fork (leaf 0xfa1ec3683d) (leaf 0x13165b27a)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c628c31823)) (.fork (leaf 0x13225442815) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xf95eb25a)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xd2d9e244)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x126e4648a)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xba56d2d8)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x10de14426)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xe55c3250)) (leaf 0x38c3986b0ce19031c61086)) (.fork (.fork (leaf 0x1021fc38861) (leaf 0x142e7e284)) (leaf 0x2023fc7c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 12 3 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨⟨(up h 62 [61, 54, 30] (by decide)),(inc h 36 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(inc h 9 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 33 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 2 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 26 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 15 2 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨⟨(up h 64 [63, 56, 48] (by decide)),(inc h 41 7 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x64048)) (.fork (leaf 0x13222443885) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xed5d33a4)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xc1d7c23c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x11662526c)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x19231444885)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1015fb260)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xd95ab248)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13d8ca)) (leaf 0x1141f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14226410819)) (.fork (leaf 0x1a62cc4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf75e725a)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x122894)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x13a8c4)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x11b886)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x10be10266)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0xe1dbc24e)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13be704de)) (leaf 0x1fe3dc5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(prev h 17 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 5 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 29 2 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 36 1 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 14 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 39 7 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x11221404805)) (.fork (leaf 0x1962ac4788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf25dd3b8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x120890)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x11de34270)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb155b2b4)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x106e0640a)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xdd5b3364)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13466127c)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1ae2644b887) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xfb5ef3dc)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xd4da2342)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x129e4c276)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xbc571238)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11161b268)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xe7dc8250)) (leaf 0x1d232444849)) (.fork (.fork (leaf 0x1021e438861) (leaf 0x148e8a288)) (leaf 0x2023e4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 24 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 10 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 27 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩,⟨⟨(up h 64 [60, 56, 48] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x42004)) (.fork (leaf 0x3105209411822042804) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xe9dcc252)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x11d88a)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11361f43c)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ae34c2b853)) (.fork (leaf 0x13225c4a889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12f82e)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0xd65a5348)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x12be50278)) (leaf 0x1fa3e47a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x12223c0880f)) (.fork (leaf 0x15a27446885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf45e13c0)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0xcbd90240)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x11fe38270)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x11a884)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x108e0a412)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x136e6627e)) (leaf 0x1fa3ec7a87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(filled h 1 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 28 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 19 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(inc h 7 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03402803) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1922a444885) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12b8a6)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xc458123c)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x13783e)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1a2334648c5)) (.fork (leaf 0x1b62744d81b) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x131832)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdadae24a)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0x130e5a27a)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xfa1741e81d)) (.fork (leaf 0x13a2644a815) (leaf 0x1508f0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf8dea25a)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd259d244)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x126645488)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb956b2d4)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x10d613424)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x128820)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1021fc3e871) (leaf 0x141e7c284)) (leaf 0x2023fc7e8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 66] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 5 6 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 2 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(inc h 36 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [14, 30, 46, 62] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 9 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 33 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 2 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 64 [63, 62, 56] (by decide)),(inc h 41 5 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x43)) (.fork (leaf 0x18e25c47887) (leaf 0x1478de))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xecdd23a2)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x11e80c)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x115623444)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1021fc3e87b)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x130830)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x12de544a6)) (leaf 0x3ec3f87b8f21cc3585b076))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x720dc0c817)) (.fork (leaf 0x1a62cc4a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12d8aa)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x1560bc15823) (leaf 0xcf597242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21b428831) (leaf 0x12363f272)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xb6d662ca)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x133836)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x1821041e839) (leaf 0x12781e)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x1fe1fc3785f) (leaf 0x13b66f280)) (leaf 0x1fe3dc7787f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 17 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 35 7 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 85] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 1 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 96] (by decide)),(pinD h 14 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 63 [55, 47, 127] (by decide)),(inc h 39 6 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x5209404805)) (.fork (leaf 0x15623c45883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf1ddc256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x138840)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb0559232)) (.fork (leaf 0x13a26c4a88d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x106605408)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdcdb2362)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0x133e6027c)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x13225c49817) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc216424819) (leaf 0xfadee3da)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd45a1340)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xbbd70238)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x110619268)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0xca15422805) (leaf 0xe75c7250)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x2022043e871) (leaf 0x144858)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 24 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 21 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x5a034)) (.fork (leaf 0x3105209411822042882) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb212423845) (leaf 0x12a824)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xbfd7823a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x114621440)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ce38c33863)) (.fork (leaf 0x1422644a819) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xfedf625e)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xd7da8248)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x12ce524a2)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x3a06c0a813)) (.fork (leaf 0x15a2744680d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xf55e33c4)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xcd593242)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x12163b272)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb4d622c2)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x10a60d264)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xe05b924c)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1fe1fc3d86f) (leaf 0x140850)) (leaf 0x1fe3ec7b87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 4 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 28 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 1 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 55, 127] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x19226444809) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf0dda256)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc6585308)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x11ae2e26e)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x2023e4788e9)) (.fork (leaf 0x17626c4581b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x105603404)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdbdb035e)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x13e84c)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15229c14827)) (.fork (leaf 0x13a25442815) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12e82c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x123816)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x13b8c6)) (leaf 0x1131ed)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11c888)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10e615428)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xe5dc4386)) (leaf 0x1d2324638c5)) (.fork (.fork (leaf 0x1021f43c871) (leaf 0x1438d6)) (leaf 0x2023fc788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 6 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 26 7 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 15 3 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x70060)) (.fork (leaf 0x19226444887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xee5d5254)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xc2d7e23c)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11762726c)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1b23244c889)) (.fork (leaf 0x13a26c4981b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1025fd260)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd9dac248)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x104a07) (leaf 0x12fe5827a)) (leaf 0x2023e47a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a62cc49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf7de825a)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xd0d9a244)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x124e42482)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xb7d68236)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x10c611420)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xe2dbe24e)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13ee764ea)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 9 3 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 26 3 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 40 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x9a11406805)) (.fork (leaf 0x15a2744688b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xf35df258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0xc9d8c240)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x11e635270)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb255d2b8)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x10760740c)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12689c)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x134e6227c)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xc216428849)) (.fork (leaf 0x1ae2644b817) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0xfbdf03de)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xd55a3344)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x106a0b) (leaf 0x12a64d276)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xbcd722e2)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13583a)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x129822)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x3043085109211421841802) (leaf 0x149e8c288)) (leaf 0x2023e4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 19 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(prev h 21 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 10 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x20238460881)) (.fork (leaf 0x115183) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0xe95cb252)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x11d80a)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x11361f26a)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1422644b895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xfcdf225c)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd65a5246)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x13c8c8)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x11e22c0780b)) (.fork (leaf 0x19a2b44888d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf45e1258)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xcb58f240)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x11f63746c)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x11a804)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x10aa13) (leaf 0x108e0a264)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdedb636a)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13f8ce)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(inc h 16 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 10 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 38 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x7f07e)) (.fork (leaf 0x13222442809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12b826)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0xc3d802fe)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x118e2a26c)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x2023fc608bf)) (.fork (leaf 0x1762744d81b) (leaf 0x158900))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x103e00260)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12589a)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x1306594b0)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744c895) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf85e93d0)) (leaf 0x1151d1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd1d9c336)) (leaf 0x1161b3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb8d6a2d2)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x10d613266)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe45c124e)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1428d4)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(prev h 5 5 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 36 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 20 5 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x60040)) (.fork (leaf 0x18e23c43883) (leaf 0x14785e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xecdd2254)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xc157b2f4)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x11562326a)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1021fc3886f)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1005f925e)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xd85a9350)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x12de54278)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x13a2540e815)) (.fork (leaf 0x1a625c4a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12d82a)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xced96242)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x122e3e272)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0xb65652c8)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x10ae0e41a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xe0dba372)) (leaf 0x3883906a0cc19031461044)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x13ae6e280)) (leaf 0x1fe3dc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(prev h 1 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 13 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 39 5 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x10a20c02803)) (.fork (leaf 0x13623c45883) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf15db3b4)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc7d8830e)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x11c63126e)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x119882)) (.fork (leaf 0x1422744d88d) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x106605262)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0xdcdb224a)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0xfa1b42e83d) (leaf 0x13365f4bc)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x820fc1c837)) (.fork (leaf 0x13225c49887) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xfadee25c)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd45a1246)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x128e4a492)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xbb56f2dc)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10fe18268)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xe6dc6250)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1021f438841) (leaf 0x146685286)) (leaf 0x2023f47c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 18 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 24 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 62 [54, 46, 30] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 3 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x5602c)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1468dc))) (.fork (.fork (leaf 0x107147) (leaf 0xeb5cf252)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xbf57723a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x11462126a)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ca38c32863)) (.fork (leaf 0x1b22844c895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfe5f525e)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xd75a7248)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x12ce52278)) (leaf 0x1f23d45a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19e23c2780f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf55e3258)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0xccd92242)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x120e3a272)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb45612c0)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x109e0c416)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdfdb836e)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x13866927e)) (leaf 0x1fe3ec7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 4 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 28 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 11 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(inc h 8 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 1 2 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 38 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1922a44c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf05d93b0)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xc5d84306)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x11a62d26e)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x105603262)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xdbdb024a)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x13165b4b4)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x720dc14827)) (.fork (leaf 0x1aa2d44c895) (leaf 0x151872))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf95eb3d4)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xd2d9e33a)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13b846)) (leaf 0x3d83f0780ed1d43906606c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11c808)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x10e615266)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xe5dc4250)) (leaf 0x10d1c7)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x143856)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 18 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 6 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(prev h 36 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 20 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 26 7 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x6604c)) (.fork (leaf 0x15226444887) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xeddd4254)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xc257d23c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x116e2626c)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19a31446885)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x101dfc260)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xd95ab354)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x12f65727a)) (leaf 0x1f23dc7a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf75e73cc)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xd0599244)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x124e42274)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xb7567236)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x10c611266)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0xe25bd24e)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13e6754e8)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 5 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 11 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 36 3 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 2 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 40 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x3a05406805)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x14b866))) (.fork (.fork (leaf 0xe218428849) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xc958b240)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x11de34466)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xb1d5c2b6)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x107607262)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12681c)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1346614c0)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x19231c24847)) (.fork (leaf 0x13225c43817) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xfbdf025c)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0xd55a3246)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x129e4c496)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbc5712e0)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x111e1c268)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xe7dc838e)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1021c430841) (leaf 0x14968b288)) (leaf 0x2023e4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 7 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 27 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 15 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 64 [56, 48, 32] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x4c018)) (.fork (leaf 0x3105209411821441004) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x104147) (leaf 0xea5cd252)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0xbe57523a)) (leaf 0x1161a7)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x113e2026a)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1b634c2d853)) (.fork (leaf 0x1422644b889) (leaf 0x15587a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12f8ae)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x124818)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x12c651278)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x13e23c0f80f)) (.fork (leaf 0x19a2b446885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x121812)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x11fe3846e)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb3d60234)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x10960b264)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x13766727e)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(filled h 11 (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(inc h 4 1 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 1 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 38 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15226448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xefdd8256)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc4581300)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x1378be)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1318b2)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdb5af24a)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x130e5a4b2)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1c228430821)) (.fork (leaf 0x16a2644a885) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf8dea3d2)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xd259d338)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x126e46274)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb9d6c2d6)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x10de14266)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x1288a0)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x14267d284)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 2 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(prev h 36 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 20 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 2 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 41 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xc3)) (.fork (leaf 0x18e29c47887) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xed5d3254)) (leaf 0x1b632c4584b))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x11e88c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1368bc)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x2023fc4087f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1308b0)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd8daa352)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x13d84a)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13225c0c817)) (.fork (leaf 0x1a626c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf6de625a)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x122814)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e21c436851) (leaf 0x13a844)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11b806)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x1338b6)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0x12789e)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280)) (leaf 0x1fe3dc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 11 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 36 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x9211404805)) (.fork (leaf 0x15626c4788b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xf1ddc3b6)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x120810)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x11d633270)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ba2744d895) (leaf 0x63e))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x106e06262)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xdd5b324a)) (leaf 0x20230458841)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x133e604be)) (leaf 0x1fe3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xfb5ef25c)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xd4da2246)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x12964b494)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbbd702de)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x110e1a268)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x18a19422805) (leaf 0xe75c738c)) (leaf 0x1a232444849)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x1448d8)) (leaf 0x2023f4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 18 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 27 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [50, 2, 98] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x5b036)) (.fork (leaf 0x12e23c44887) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19216424845) (leaf 0x12a8a4)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xc057923a)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x114e2226a)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1d638c35863)) (.fork (leaf 0x14226444819) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xff5f725e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd7da834e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x12d653278)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1a624c29813)) (.fork (leaf 0x15e2444780f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf5de4258)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0xcdd94242)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x121e3c272)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb55632c4)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x10a60d418)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xe05b9370)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x1408d0)) (leaf 0x1fe3ec778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 4 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 28 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 11 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 32 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 1 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3103205409011221842008) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf0dda3b2)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc6d8630a)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x11b62f26e)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x105e04262)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xdc5b124a)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x13e8cc)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x820e418829)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x12e8ac)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x123896)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x10a175) (leaf 0x128649276)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbad6e238)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1348b8)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xe65c5250)) (leaf 0x1d2344648c7)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x145683286)) (leaf 0x2023fc708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 18 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 6 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x73)) (.fork (leaf 0x15226444885) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xee5d53a8)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xc357f2fc)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x117e2826c)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13a26c4581b) (leaf 0x18c711620))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x102dfe260)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xd9dac356)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x10a17b) (leaf 0x12fe584ae)) (leaf 0x2023e47a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x820f41081d)) (.fork (leaf 0x16a2644a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf7de83ce)) (leaf 0x3a03c0688ce19832048050))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0xd159b244)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x125643274)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xb8569236)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x10ce12266)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xe35bf24e)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13f6774ec)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 11 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 20 4 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 40 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x11e21c07807)) (.fork (leaf 0x19a2b44688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe218428811) (leaf 0xf3de0258)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1520e414827) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11ee36270)) (leaf 0x3d03c0748e61c832054068)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xb2d5e2ba)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x10615f) (leaf 0x132834)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xde5b524c)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x134e624c2)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19a32c2684b)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x109159) (leaf 0xfc5f125c)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xd5da4246)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x108177) (leaf 0x12a64d498)) (leaf 0x1e23b474871)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xbd5732e4)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1358ba)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x1298a2)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x3043085109211421842083) (leaf 0x14585a)) (leaf 0x2023e460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 84] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 31 5 (by decide))⟩,(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(bitC h 46 0 2 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 21 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x386670c8e171c2627e44f289e71c46386c4cc897f130225b44b7896112ae25640538483100d386e6f08e191c16383c6ef8e13198e27e471189fb13c238844e689b31c3624744978e1f127e253c4b14e2393ce27944c38859131138864f389e51376218c4de4e1f9c16383c6ef8cc713ce27944d989b51342268c4ca897d1c362474497893f129e257c4ab8959019e12c44044e1b934626844f389e5122a245c06884b3101138666f08e1913c537864ea8de113ad386670c8e131c2e27444e989bb137a386c4b08981198226cc70ec9a110ba268a660ccc11331386e4de89bb12ae214c4ac4e179c26385c4b34e139c26331c4a84e139c26377c4a04e139c1e384c4984e199c163862707ce0b1c1e247a705ce0b1c12242a705ce0b1c2a381c47a88f711d623b446e88c9118620e44624e199c32383c7098e17198e377c4dc8cc1133226dc4d189a1123e24c44a0895112ce26044b0896312ae25644a7893f125e247448a891701ae12d44044cc19c2e382c7048e0f1c26377c6638e0d198238444b288f512fe242c4cd891f12f624c44b0894112a1385e70b8cc712a5385e70b8ddf1285385e7098e171265384e7078e131245383e7078e091219383e7058e0f11f5382e70a8e0b11bd385646b8ddb11b138464c48e11130d386670c8cc71bbe385c7098e091c1e26744cf8987131238344bf8cc112ca254c4a189331246243447c8e1191d621044764cc19312261c4ab885112b138364c4898712da215c4b74e199c32384c70b8cc71bbe38247058983130a25b44b78e0d121a248c499894312a625944b3895712b225444a08931123e242c66088df11ea23ac47680a9090a201a660c8d719822362706ce0f1c1623e447d88ed11be350446c4e199c32331c6ef8e171c2638247078e0b1c0e25a44b5895712a6250c49989211246245448688f911f623ac470802911862322709ce091c26243a704c9031bba241270cccc71c322552663c9471bce252270ccddf1c3225126efc9371bbe24e270cce171c3224d270bce171c2624944938915121e240c66389049c33386470b89289c33386470489129c33386470689009c33386470888e89c33386470a88d49c3332d465988c09c2f382470989109c13383470488fe9c1b384470688e69c23385470888d29c2b32cc65888be9c27382470788fc9c13383470488e49c1b384470688d09c2332c465788bc9c1f382470588e29c13383470488ce9c1b32bc65688ba9c17382470388cc9c1332b465588b89c0f32ac65488b69c07380c6374e0598da380e40f8c6a9bef37dc5aa4e019bee2d4a6ffcdf716a137f66fb8b4e9bf737dc5a64df9969637de40a8b489beb0024447800a9be70024446800a9be30024445800a9bdf001444380069bdb001444280069bd7001444180069bd30024434800a9bcf001442780069bcb000442580029bc7000442480029bc3000442380029bbf000442280029bbb000442180029bb7000441f80029bb3208440b882e9baf207c40a882c9bab205c410882a9ba7205440f88289ba31d340054dcf8e96002a6e6c7490015372e3a3800a9b931d140054dc78e86002a6e2c7210015370e38f800a9b831c740054dbf8e36002a6dec719001536ee38b800a9b731c540054db78e26002a6dac70f001536ce386800a9b63002c38580089b5f002c38480089b5b002c38380089b57002c38280089b53002c38180089b4f1ac40034da58d5e001a6d1c6ad000d368635580069b3f1aa40034d9d8d4e001a6cdc6a5000d366633d80069b2f19e40034d958cee001a6c9c675000d364633980069b1f19c40034d8d8cde001a6c5c66d000d362633480069b0f199c0034d85800e19940024d838c8a000a6c0c643000535fe32080029afb18fc0014d7b8a8a000a6bcc543000535de2a080029aeb13b40054d7389d6002a6b8c4e9001535be273800a9adb13940054d6b89a2000a6b4c4cf0005359e26680029acb132c0014d638992000a6b0c45d000d357e22d80069abb11640034d5b88ae001a6acc455000d355e22980069aab000c22880009aa7000c22780009aa310e40014d4f886e000a6a6c4350005352e21980029a93105c0014d47882a000a6a2c4130005350e20880029a83103c0014d3f862e002269ec315001134ee18980089a730bf40044d3785f6002269ac2f9001134ce17b80089a630bd40044d2f85e20022696c2ef001134ae17680089a530024175800a9a4f0024174800a9a4b0024173800a9a470a1c0024d21850a001268fc2830009347614080049a3709940024d1984c6001268bc2610009345612f80049a2709740024d1184b60012687c2590009343612b80049a17094c0024d0984a20012683c24f0009341612680049a07092c0024d018492001267fc005048e001a67ec005048a001a67dc0050486001a67cc22d000133de115800099eb08a40004cf382320022678c117001133be08a800899db044c0044ceb82220022674c10f0011339e086800899cb042c0044ce381ea0002670c0f30001337e078800099bb02140024cdb8106001266cc0810009335e03f800499ab01f40024cd380f60012668c0790009333e00080770005333603280009997018c0004cc980c20002663c05f0001331602e80009987016c0004cc1808a000265fc043000132f60208000997700fc0004cb9807a) (q (ReplayFast.packedGroup 6 0x3146e94fdf8d2e3b343d44fdd8ca21c943c14fdb826a04a46eb4fd98eba1d841dd4fd7902639042de4fd582ea15ca7e9c6070c22209a7e8c1c30b3a2042757c4911d5e10b440c4fcf902613542de4fcd89aa137c7c58fcb853220727e4c1cd101d3f1e41185850a3215dc3f0878d1bb13f16342868d1ba93f0e0658f331ba53f060b6854f06b9331640d8223198a089a7dfc12f026620927dec59b0b793eee402840b1132101a7dcc80900de03927dbc7511bb13ed6111881a9c7338e44064fb3898a20227d8c80708561a742484faf856620927d6cfad0732208a7d6c7bd072e20427d5c2df10393ea67d488371c793ea64028cd319b200ca7d3c0ed10113e9624c88069a0334047cc4fa38d3e3e327b9cf851ee63ae27d0c65910353e7e27985349f3b06944084f9b8a9e202a7ccc81b03de088a7cbce1f00de3db440d4f9585460a6414f881d0dee195440d4f93835e0a641db4f91903608cc7c7c1e504453e3639a87a29f17038c4044da99b5e36a419c8f8110453e2610888189f0f2024261889f09893e163ba876f1bb13e0e40e86f70df21b0c36d8dd49f031de43bd8dd89eff10f422088269efb196c32e835c9ef7204c4008f798a9e16ea7bbc5470a9a209a7bac5c908093dce3bb87731bb13dc611a835c9edf3cfc1b24f6d90161d7c2a785349ed7047408f8f3e9ed3202c3ab85190a6d3d9e3c5856c9ecb1e143f887a29ec70e341f283c09ec309ec40c4f5f900a20f47aec03510093d567aa8bee9ea73d4c61f4f5b9eaa2fc27accf5517e53d5e7a98c409eab2fac6f68bec9ea730ec6f98c3c9ea3202c18f83251bae14dc6f98f4f8a323bba7a6c355069e0542780cf0118053d2e7808c049e933c046034f4798260ad460a4f4598b60ce462e4d2b86ba0d846958f3e9e8737c41794f4184aa0ef46918dd29e7f0cb41938dd69e7b166c2df4f3b8b22204279ccecd0f1e203c41181c107ce3ab279bc6d30542206a79ac80b0a6a14f46e48eee9dfb208c1ec8efd065a375a799c4a3019a2042798c81309aa16ea797c7850f160c941e04f2d86ce21c41b04f2b8ed21d9c7924f298f0a1e2c1db4f278fe61fac3ff88231e4b0e3c1dd4f23903a08dc1f482dc9e43204c26c87fd0b753c7e40c830d046a3c7610a88189e3712a478cc4af1ba93c5e40585350a7a37243b28dd89e2b3a843d18db90e5a3762789c27104d6374a788c8231a1a34441ee4f0f8fe638da786c7a70f4a1e143c587ff07793c2e3c2878b07713c2629c880a9e0f202c28d85389e0b13542dd4f038d6e1b046ea4f0197fe37bc6004eff89be16ea77ec3d91a7a0f7277dcebb0ad93be640e86570d6a1be477bc6dd1ba93bd635e86cd1ba93bce40687850add3bc63ef88229ddf14446ec4eed8d2e3ba2775c7a7115e1e8a774c69d0d46206411d82d89dcf01ac03388249dcb1fa434b87a89dc737c419283230e22173c40d4ee1836a203a76fc0551d5d34de69b8dd69dbb1a2c3418dd49db7040426b88089db3364c6ea4ed78dae375276ac1b5038638fa769c5130a3a3762768c81d0dae1ae437e4ecf8cba090440e4ecd8f22203c1bc88229d970a8c14f86f70c9e206a764c299052a2024763c44b10353b1627b84f11bb13b0e37c881c9d83207414b82dc9d7f137c26c8807101201bc04480e29d7b0e443de88229d7713e44054eb987be208a75bcdd91d6b37cc6eb4eb3901613cc28d853a9d6309bc1348dd29d5f201c0288059100a119c2484ead87ba208a755c4670ad93aa64098e410b753a9e07f81031d4b16ec4094ea38ff61fe440980ff10393a863d488ad0f4d3a7e10b88189d3b1e2c4064e9b994e32da74ccca5196d38be7178bca9d2f38bc5e44e959c5e2f1a749ce2f178938b67168a929d2338b45484e8f9c5a2a3a746ce2d15193a2e7168a8a9d1338b45444e199c32288270dce1b14113a1e70d8a069d0b386c5024e839c36280a740ce1b140137866f089e09cff37844ef4e7d9bc2277273dcde113b539e66f089d89c2f385c4e74e779c2e2732709ce13136139d670989ae9c1f383c4bc4e739c1e25da715ce2b12b939c6715895a998f331c4a64e6f998e252a6efcddf127939b66ef893a9c17382c4964e259c4a246a735ce251231382670489089cd338244834e159c2a2372733ce1511b5381e70388ca9ccb381c4644e63995222d2730c8210f29397e40b85e89cbb205c2e94e5b9042157272cc81707fd395e40b83fc9cab207c1cd4e53903e0dea728c81f06d9393e40a821e9c9b20541024e4b902a080a6c4cd890d6a3752724c81d0dee1be46c488ab1ba9391e4028031106200ca722c81d068a0f441714e43903a208c15483dd07b634441a282e29c83138407d88069c7f16fc4094e3d8076201271dc80d1c7313cc2b64e378f0a1e8a71ac2d91a1a0b72719c4fd09fe3762718c32b0666375a717cbc11bca2f0a716ca851bc62a1a660c2db1039385e70989b51c2e3302713cdeb1ba9384e7078e131c4d385e7098e171301383e7158e0f12bd384e7078e1312c538ae4ab89591c5338a4404846508da201c04688049c530244045880508d2201a713c97d132a265c70689769c1f383c663894e9c1f383c6ef893e9c1f382c707892e9c173894705891c9c4b245448b8e1f9c3e2024226880a9c3f01c440284491015386670d8e191415386e4fe8de913fd) (ReplayFast.packedGroup 6 0x14d470f80e3011e3f846888d0f05fd40ce08f8df5023a375c1808c4317c620345928aef2062304c8198b1719463a6462a8c89189636ac61a8ecd1dfa1e3c56b8ae315ee2c2c58f8b2f167e37fc5b28b7f17262ea45de8e2f17ae2de45c78ba517723a5c5ea8bdf17d23d645fe8f49182230746158b6116ea2e2c5d08bb51d2a2f4c5ee8be71eb62fec7a58c0f1832309c6188c391eae31246288c5918c231a47018c7718fe3214646906b192e32746498c8f0f0a1f1c2b686bb20db117c6ea506b871e3dac1f1506996ae172c5ac5067a09608ec40c905f0d3e0d5c68b8f8ca0cb2dac5b685e50bb6209a831cdd11b921464408881b1b9a373c7e881930b7e149c2948ff90c721714406880f0382208c7f790130f1e366c6ea845f0ada3d9c830c78507794146409903720a1417681a8d17a0be0b3c4408f291019417e82f902f101d417e11d8819046e09046e48dd110164024402880f1b9220344048103046e417c3c58299206a33ec6e882411a2e3fe267dc80d1012387c29580e31c5215b268bcdd11b92090411b823b103220246e7904b101a0a6408190352082146440880c10a3e143c6d58dad1da622047fd82df19c6417c3c5881b047e08c46e68d1719f637ac1b58d0b01c6387c31c90591f7e06144038eed09a6137482e87a3071e0ad40e085ed034e191c0b888271e7e376c773816502c541763d48ecd100e137426980bd19c6347c40688231dd617cc2f6878f030640e422f84831baa1aec6cd8fef057a191c0e182bf104e007c6ed80a51dce028c0b2816303020d140cc83baa073201c406856d092a15bc29390431daa16fc0c087d708f640e268bcdd11b92090411b823b103220246e7904b101a0a6408190352082146440880c1017a22047fd82df1a3e417c3c58dcd1fca374c41182ad1fde070c68b8185100d345e68b8d151a3237b4671880d046e206c440823f046237d46d68eed1dd640847df904f20ae05c40ba81990ade11ac6ea86bb07760c7c1a282ff1bad417e82f880ca08f20646ea8edd0f4a36542fe505fa0be411a82ad02f101d411e8238dc90476206411b82411ff637446fa880902060a6481a9041101614648048811100a415482e8f8aa0ab0a6404790551fc1417e817880ea0bb08dc40d823b103237441208dc91c3e18e42e488050b9617147fc829b11023fec6fa9035107602f482a8f40a0b70d1475c5059902640dc0b39050a0ab22041de83b7032606641aa831f20aa203c7ed905705be041c2708806a0af203c68c8d1703014156409810903bd414e4058dc911023e7c27988130a6a042481b816f20a3405c0ef50479b9e412c6e4823b103208dc40d8881047e08c41208ffb1b9a37443c287c70d9e1b4435d86cb1012040c81a82df2082338c8238f8b1c3e330c31c880b0b96146412a88111fc237b415682a91a32345c6ea8fef101e070c827c80f1f7e06040c28175100e117c2b750479ba2372412082370476206440490352082206c4408e291016146482390091022201c4028eed011e1e8c2b6856f1fc214ac6f686391baa17cc6ae8494a09b204425485571e753e7e7cf880aa013206c2e484470c71411e404881b0112411c804504b830e203a824c1df1025411e4048e1f088e3e2c0448804a06b06b481a4f9f8a963e7a822cdef1ba9410e0ba880ea083202440d80e701d2387c41d9008a07f15cc406503d9932327281dc5dd0bae3dda81cc647104d40de0d5903590221464405503398f23b3463d503198e23a74639502f8306061440984d5100d40b60d38810a057366440781852053125440350278256049c4125025902207040ba81a6a04704b409d8dd69f4308e47d0500fa01e09dc3d1500f87de403a698c3611a620d72810c30f0e76206280fc83b01cd407640d8637114a18d280dc28f0526374a80cc4051009405e0da880e9d3f084c41b8e9ea02b382471250138fc2208a808c3f9201f09cc16c500d96ae17445ac500b96d62db40fc81ff1049402631c85c91009401e2e28638a00720244088fe1200540164048299102209b47fa900381d2068c0d4839519aa374a800c26719813fde16e82d904da3f927f9c23b1f830b647fac26704da3f827f8c7e310453fee43386eb0dea37246e68dd11b9e3fec4058ff10a32202440881ad1fea3f0440983f71fe53f0640481ad10161bb43798ff9052a219c75f88051f823fdc29a4fc1835a0a5437886f507e20c8c11b8fc106220c2c3d18f2910193fde27a880c9feb3fc4404880b0a3220440d68dd11b921bb43798ffb1ff20a5443386eb0dea37346e78ff51fee3afc402853509ea20327fbc80b0a3220447f88809035a3fda7ffc78f0f513fd62a88ff49ff73fec4054ffd901a16fc2bb85729ff7387c43385190a563b244088ff1101206b47c58ffb1036111c4028089100e137c7fb4ffb9c5206b41f88323101a3ca42b64ff189b2204c43386eb0dea37346e7880b0a3220447f881ab10263fec1fd81de9ff721bc4094ff98c6e206a7fbc81307e2219c0b381df10e6203a7fac81307ee05a47f9c1df1fe306dc0dc8fef8fba208a78dc8091bd6341c78d80e89fdb124c4034fd19fa2203a7f5c36106ba34f46988dd69fd3206c112883d044d3f9e40687851c713b1e19183251d8e14d27f2c2a50552374a7f1ce9d070a3baa720ce4109be3f2c0744fe1817a))) (q (q (ReplayFast.packedGroup 6 0x41be4058de10a7235bc8375077884e106c41350718d9e41c283acd5f1ba941ce39b873d06b941c63ad87c6a0df37346ec506b90460e3c4084f399ab6357479d50039c3e378281cc1e51035359624d84a11ba940ce20488049cef387c222844b1f22201270bc2dd103939961c683dc9c0f15cc4064e23835e3dea6f0c5351015382640585110a75389640e82e111020b7a710c0c91ba5384670889909c33386470dce1b1c42383c7158cc71bbe382c7128e091c2a23c44768de1100a014c4754de19c42383c7158cc71bbe382c7128e091c2a23c44768de1100e108c4754de19c42383c7158cc71bbe382c7128e091c2a23c44758de113ea279473980ab12d938867108e131bc227d471189909c4337844fb8e7f13ea38844e44e119c22383473989929c23384470a88f11c1238947058ddf198e38ac70689729c2b38547038e63116622c473288c3106623126f0cde11c2e39d44d189a11cee26ec42e89bca0c32a540b68a96a02f405c408906110262c9c0dc8b24a02f405c4118b270b462c92830cb271fa22c9280bcb271f922c926b1cbe11bd62f8a82cd059101230241518c0aa0b3302c79b8c08a0a730cc6f88c34a09f31148108c429ff7312c6fa8c4ca097412c4088c891d7a321a6d5c7b51021412e6448fad190d345e63c8ecd18f541466eb8f3f06020d7a81bcf3f1d71417e40480e701c62134683c2d905ba38d46838d1f1ba537266e48dd1048208dc11d881920be2014804880aa0bf417c16882cf0476206411b82411b9237444058519102240dc404903520820314828880b1a2e154454b8241046e220411d88192096417c16782d10a32204481b880906aa37446e490090a1e36ac6d68ed30d3e206c11f82311b9a410405e80c1016e3c4c40384dd09a6203479487a30f523b340b381650b7e20947e88ddb0092209c7fd8cfb1ff218e42e285cb0bda41543238cbb1b22366c8278dd49a2f41440b38812a06f08dc40d8dd11b920904405844b1ff21b3c82883550a322044825823b1032417c34f82d1059e220481b8d1707761ea41ca838f10461e3c8299058a06f40dc40984d5100e06144075051a0a2203a82ac037107600d2828c80b0a322044828904b20aa358c80b8fd10b7e152c82f823b10321a7c16882cf047e08c411b82411b9237440de902f037e202481a90410326030483088251f7e1e8c024902102a1358e82f880b0a322044828851f05a20b3c11d8819046e09046e48dd11ac640cc43b8395208206a426a880f100e05cc78950339ac6202c28c88110a3e068c81a8809205e203a6b1cd6320be202c28c881120a208dc1208dc91b9a37446e7880f206621dc1ca838f0332208c8098fef0f1e35948298809016e02f40608f132072152c0c185bea073203c0c19038a0a7206c22584d51ff2201c77a8de71e25358e407902f2096417c405851910224144819838f104606641ca8877101e16c46b1823b10321a7c16882cf046e206c11f8231048237446e78809016e02f406080c71e26201c81c873908561e942fd8ecd0f1e1f5c2e2880d20a6387c31780e30d663efc7148dd5030211d424a5039901e412c82f880b20aa147c287823b10321a7c11f82311f7e40e43d18d17068a3d340b1905ca07308c4407823f1f7e202c28c881120a2201c26e904b20be415428f850f1b5636b4769823b10321a7c16882cf046e206c44082411b9237346e8902102a2014c0248825101a058c1a28d170f5233ec766878f1ff218e40c085c50bda344c81c900308be34146ea86bb076d40ce407904b20be202c82a85191022147c287823b10321a7c16882c7059e08dc40d8881047e08c41208dc91ba240cc7668f3920c21e8c8108739205e202481a80c5016e02f406081a71f7e3c4c0ba8151100e203467d804902f215bc7fc8825209e11ac0b18dd5068a1aec1dd5061a0be0b3c4409061205e2022830ce9d206a41844065033a096417c40590550a32204428f850f0476206434f823f046237d43d487a520421ce4819831f068a40bc7ed880902a2058c05b80c120bb012441250339d3a417c167888107821e144065051a0be0b444409050a0ab415454a880b0a32204482f82d1110241447fd8183101d3fee12082370476206482f82cf05a2202c40490351ba2372482085191022031405e8f13100e203427c81471ff61e24235856c9ff7202c28c8811101237446e48241046e08ec40c905f059e0b4481a9041018202dc11f82311bea047c08e8dd71ff6418e09c813110493fee59a8ffb1846090411b8881047620645c0904b20be0b3c34f82c705a227944058a6d137a202481a8dd11b92410428c8811018e268c06280bd1e26201c4c39063164a2c5c57f8aef157e147c5298e771bc227d470d8e191cea272473f89f31d0e287c51c880d09f2283c50d8a3714a229a45418e2d154628ec5258a6514fe3a445508abd15a240244628e651c2a20d447588f11c1238947058ddf198e38ac70789911356271473e89ef1d0a285c5198a4714c229ec7478a9f15722b345768afb16262c8c5998b451bee047c6fa811d1bae0c048338c651b5636b4769850f09ba134c832881b20d22fdc6048c81175a2f3c6e68c5d1732373c5118a2d1486297453b8e8d153a2ad45648ae915f22c3c5908b31168238045b490330f5241743c28e9d068a0ef41c790130b56) (ReplayFast.packedGroup 6 0x39fa709ce132121377e73a9090a02b40544c64e0b9c162632844ce0b211139be64b8c9c9ccf230c7334e2b918a399a843c8c5210d414e8298c56a13b42747154cc7a13a307a738d09d1831358e6b18c169c57358c60d4e0b9c1625ca707ce0b1c1d40567059014a1173214845504b9906412a701cc691c0538166338e04a12b30b484a4e899856425284dcbd9213543165eb909a9c5f2efc71750c3977a38ba74bcbbb1d2d42c65dc8e969d2b2edc74a50af976a3a52749cbb31d25423e5d88e929cdb39b45ae4df7968e37da85bcb451bed38065a18e009bf72d047004dff967e37fa6fecb3d1bf9405e80b8dfa9bf32ce46fd4e6d9cda37e280bce6d1675428e58a90a2a16b2c4c85150a596224292850cb0f2149429e58690a6a13f2c2c85350b9961242e285dcb072171423684690baa1672c0c85d4e6d9cda42ca846ce6d160942a657690a89eab2bac85450ab95d242aa7adcae7215542b657290ac9eb32b8c85650bf95c242fa860cadf217d3c0678090c0a17b2b6c8604e6d9cda42f2780cadd1cdb39b45604f4b958a39b67368aa89e9339b45564e2d950638b2748ca811d21416653f8e909d1f29f4747509994f63a3a746ca791d193a2e53b8e8ca12f425c745506194e63a2a736ce6d20c1425e53a8e6d9cda295a7a9ca5b1cdb39b451e4f57948239b67368a26a09f28ac736ce6d1421424e7368a149d0f27cc7434e8593e23a12741c9ef1d093fee7fd8e829d0327ac7414e6d9cda3a027fdce6d13d939fe4e58e7ea123272473f4e7d938e39f273dc9c51cf940c68188e7a9cf3270473d4e6d9cda39e2818c9c31cdb39b44d24e119cda26a2707ce0f1c2139ce7398e109cdb39b44c55089931e39b67368970a02b39b44ba4e159c2a4052863d0c720293a666508e989a2f328c74c4e679162399a843c8b31ccd380e70190869c0b381468b4e039c064222702ce052061425684a9090a0a7414c7fd5095a12a424a829d053209d425684a8f56a0a7414c7a9509598624252829cc2f20a5426e84d9096a13b427484c4d639ac6416284dd09b1e91427684e8f4a9ac7358c780509ba1362ff284ed09d17f5358e6b18bf8a137426c7ac509da13a3d6a6b1cd631ea9426e5ef909aa13b2f7484e4d6397b6358a6fccb371bf1428e851908ca14b429484f50a7a14e428285cd0b9216942ee85d9016a16742cc58090b6a17b2b6485e4e2d9c5a423a748ce91215d3a3e74790b09d1b3a348614e8b9d164312830d06114e23a22740c9e91d0139e64df8e789c17382c7154e6d9cda39c2705ce0b198d39b67368e6e9c17382c6ef4e6d9cda24ac73588ef1cd1399e7338e63118d3eb67d68daaa05709dc83d88189d37327c74d8c9b1932325c74c8ca3112e3282802c26720093d4618c8f509ffb3ff44094fc78a223f1a82fd05f1039341e6698d069b1b36348154fcd89c23f32720ce4110113abe75788069fef3fdc40e4f839da23e0a722c8931c893b2e14c8eca9dd33ba440e515d89e6202a7decfbd10253f8e8108fe29faf03fc7eb4eff9dfe204a8adce1f00e54566810873e9d7f138c75f5055a0aa20127afcf5f1c79455e6f78288a2ab376c0235153835220428a8c1a31021453e6f4811aa29b0684408514b8302203a8a4c3d91045451e2ca8810a28b16f440951438a76202a8a0c537101544fe29c880aa27b1704409513b8b1a204289cc58f102144de1098818a26b1f6c411513389862022898c033100944be2c98810a25b15c4406512b8ade2032894c6ff1039449e37d881ca24b1bf440e51239bca191a6eecddd0875448631d881aa23f37d43a7511d9bda19f288dc5ff103144661ed8822a22f0f5c411511587c2208a729cecd1ca5444e31c881aa22318f440d510f8c062062886cdf10e21442e20388049cc33b34730510985c62072883c53d101544162608808a207102c4024e359c6a2072880c0e7101143fe0598806a1fb124440350fb8ada203287cc0e9101143de0758808a1eb0b6440e50f39bd60952878c227103543be170881ca1db039440450eb8dee2072874c497100d439e01c8804a1cb00c440250e38c022062870c5fd1031437e2fd8818a1bb0fc411b835ca1b7015c21188069d7b3eb475e8810a1b31ccc3958dd8a1af024c04a8dd2a1ab37ac335507589823ecc6c38d9f20e938ee40684631c75434e6f982fea1a337cc180837505fd433e6f18162a19b207414a90cb846e0b62864cddd0c1a10ea70ace1511e5431e70a88f0a0c3418454c50c5a0c22a6a861d061153943065778af2a17f2bbc57a50bd95de2bc285dcb17163542e658b8b1ca16f2c5c58c5017a02e2caa85ad017165942ce80b8b289ac7358c5f25059a0b23032829d053186d413e8278c469ff73fec6275031a06231d268bcd1718f9412e8258c8aa163418454f50afa0c22a82856caef15ed42ae5778af8a1532bbc57d50a7962e2c7a852cb171641428e58b8b22a143405c597509fa02e2cc284ecd6317cd426e6b18be8a13341646075097a0b2304284ad0531871424e8278c48a1233fec628508fa0c22a8a846d0171665422e8258c8c9c37386c50e5089a06231da843cd1718fd386670c8a38a10b153c2a8835ca107147c28a8dd8a10308dc172507f9fc2069283ec80905220314074507b8d2a20743508279100d356640685711ab215b283cc189100d)) (q (ReplayFast.packedGroup 6 0x202c27a806f103601ac70f8ebb103a43d470b82af07920acc7738f2d00921da47848f070a323b146f98dd723c241548a78d0319b63f928b9c80509ea202a73cc4df07e2207278cc1e91ba546fe3718dd4a3cb47940c3880ea3cb135426f84e11012202c27a8805107647942a791db1032207414c83f120be08dc40d906904822f3c5d68b810a4e29542d98d170b6a2cd42988c550aa216ac8808d23235202244c38abf011e021c27b84f114da38a475d89bd19023bb48ee8bf7104639bc8f191bf1a1a343c6898c1316d625b44078ad71e32135440484f5100a2afc51d8ebb141a386c73f852714aa38b427089e5137a39cc7438a1b146e292c53290591b56137c40e82990a9e3bb41f8883b20be478c5fb8c8123b6206411b881b20d209045e78bad170231942da8b350a6231542a385510b66440469191a91bda02244c384f709e238a461184dd09a63af451181511462436c01191ad148e23b47158a6122da384484c8e7b1e0239e455c8a191d0a3a045668a431ea63d2c7ad8e8d22e642a455a8acb158e428c7ac90c122c242948538dfb1bfe2d8c5b08b7916ea2e3c5c590c3174e42c45ea916923d20eac1a28c8f18b645ac6638e89184e39c45e990af17422e645cb86150c12184c7bb8ec50bc21ca487051e990323ca41b287a322563e043948d5d1bb2447c3058fd31baa479e6a385c521c546fe68b8e6f104628ec75d8a0d1c3639fc716881d07e2319440289e518463af47d582ad1a32345460a8ef11fde25b45b5878d1f0239cc4078ad71bb246fc62d83651d0e372c7ed83ab14362e645118151191e28dc51890db004645ac5258a4711da38ac6638a6514c245b47089059213239ec7808e791b562ae450c8e851d022b345218f531e963d6c746917321522ad45658ac721463d648609161214a429c8b28dfb238f37fc5b18b61238d34de8138d36a3cb135426f84e1101613d44028809010e023c41d881d0532440469191a91c523aec1f8905f23ba208c3f58d111c7e060c4074f199fb60c6469e8364a3c740847f1834f1e1e0eda688d1b70b36203c4088fdb1daa066482b8fab1a22344c8a551dd903a08fc11883f11bda3af41c5838f1fca473c4088d111a1e344c8ee904d23c644ac79d87891e31478e2ac880f1fb6452c0e483cb19c243446eb91e1229e332c412804922a94786664800f104947761c788110b3647728efc3250eae3ca476287290f4547761c7881107163f2440791491fb60d148a58f290ab244aa8e7c81d112a473a8edc81d10120a641f8823b20bd47668d58dd4a3af01440a84ff99b363fe28eac4731ba9474e2ab8559101e2b5c6ea8aa51fb63d6c5598a2321422b247408dfb1eb23d2c5b1909f1d16458c6ff8aaf16c22b1c5bd90c1171e42ec8618dfd16be2ddc5c58ba721622f548b48e89184e39c45e990af174247465cc860f172d47165bd8b7722ca47128e7cfe51f55473688f860b1ba9472e11d830d06b933460c3880e99ab3354668914aa39312bc89c51c796f62dd48e2cb8f17162e945d091c3a16247068578bd517a645a47388c271d113bb61f88eeca37f37d4762880aa37b36f43d251bb9fa6447a8dcc559227546de1c58393236b208c8d9c59b102146c62cf859720d5404640e823b202146be0288804a35b38a4056902921b7014c86d8804a3571b8c7f751a9810e023c6e951a7903a3f947588faaa34b3b0c6c88e489efb3df48d1c23d103146865c28b9ea33f2e145cd519d96b62dba736ce6d16e537e65ad8b72a11b42346fc50b3a16637e285fcac3217d42f656190bca12f425c5555061a0c22aaa705d097156145ce8308ab09eaf3d5c52c4f53947e29627a5ca3f14bd3a065098a28a127424c5174e85942628ba73cce791d0940c68188e809e0339e47404e6d9cda405e80b908da11a3c047a58f499e92425e84b8f531eaf413c7ab4cfb889633ea827d04f2127424c7fdd0311ff5341e683881c9c8313547204ee98d2e3ba2818ce112061385670a9172a18f431c705516da18e45b2707d0c71c1d466e86391729cdb431c7365017a18e405a846d0c721193c068638f009e97431c7a54f49a18e3d2284bd0c7212d3d4e8638f529eaf431c7ab504fa18e413a849d0c721253fee8638ffaa063431c8185015a18e4052844d0c7211138468638e10a2e3431c8b8516fa18e45ba8ccc6e90cc5465e3748480a32b1ba420151938efa17528c8c77d0a49463e3be8504a31b1df4218518b8efa1db28c4c77d0801461e3cb8502a30b1f0c2af5183839e0dc28c0c2c3058145fe161827ea2fb0cfc105517b867e01d28bcc33f024945de1be8208a2eb0e740b04e138f8217aa707ce0f1c2545ce70789aa9ce739cc70951719c1e45c28b7ce7322dd45b6739916ca02b40544d35089a112269a705ce0b134d45c680a89aca2df42244d6516d9c1626b2708ce0b1c21422e8458c94a2d7422c6494e0398c6380a663cc611c05425684a8c589d133a2462c509ba136331a862d0c5198d45a684d8c1ca2cf431460e4e2f975638ba861cbab218545965d490c2a2c72dfc5c9516196fa2e4a8afcb7f172942de85b8b689bef37dc5b350a3a16e2d9a854d0a9214542d685490b49eab3d5485a4dab957a2b42731cabb15a139a655e8ad29cd72aec5694e2d94d238b2848ca6b1c59386670c8a509cff38645274e759cea) (ReplayFast.packedGroup 6 0x3bb426e84d31d7a32ec40891f51d8a1ca43d187a70b5e1e4c6de8dc1209a4384887841d0b8a375425791390a5a145c28688270c0a3fe48914cbb8476206411b881b101613c41f88f29071e3c9c41187a923be1e347848dc91bb1404e40584f5100a13c40b5816d1d7620246838e171c6a417c1b38ce30792387c661806f19f2208c40d90130fd62044407819903263f847df8cbaa3cb137c40e84d510120a642708e41220220ec40284f5101539e673c91e49a6f3f6c40751eb8fd638fa73cc187101d479627084d509be2074404829923ca3e2c70f90f91cf247ac3fd880b09ea153c402806f10361d7c7848d3721ea08ec83388191d8a46f639a869d237a3f7269bc75f09ea20142788ebb205634dc7628f1520c637cc3918f290f4a34ec1a98dbd1bae203c7ee812923ae206269bc75f1e1247d46e688111fea478e40c87350ca21e0a831c4f11e2a0d647945027a04e418c6eb4de59fb645ce66d8cd7229547ae8f28e7909be207426a88090532138487c8f8b1986387c75d84dd09a63af477691eb0b6616ac0b691731046202c27a84f109ee14c42938547100a01bc035881b1bca08ec118824123c6206469b8811209a44bc89c880f0aca159c05c84af1f7e1ea40a8878f0f1a436c0588dd51bb240a42e2911321c6351c7e94d3780d6330c1c98199033602dc0c98d3706ca3c6c7a691f720b93c6e03590271bae04e40988ee69a6f01ac69b815100920084773914f0662375a6f2c5270b5616cc69184d51012138426f90f51c2e38d48f98de5102244bc89c8567017e1ea46e9878f1e35379669d8ce309aa202427a880500de206c035852709ee13c40b685b31986387c6918ebb09be207426981990336031c0c980bd1fea3c4c40c91ef20420c043d187a51bae15ac766880f1fb647dc8a7914b23c200746f28d110f1a3ddc6ec86111bb9344620e847b205147be1af8cf91a6e47dc82e8150a3e73ca484290210f4545ce8f5816d0b5616cc27084df103a135440482991dda479473c90f91a463aec75e838b071e45cc4058811209a149c8f9912f227215942b384af017e1ea43d1902102a2436c6c68dd51bd63f946e991dd1c2d47ae27084df103a135440482991dda31948f28e791d32320487c8f8b1986387c75d89bd09ba134c75e91eb0fd647bc737880b09ea13c427b880500de01ac40d8bad1a2242dc1d58769191e3c248b59013102239a411d8dc91032474c7624e69984620745e690f51cd2385a809c7eb0b3647d4762878d0f4a36dc8094e6999c601bc40d87691a762eb40358bf7198628344f2819f0332066c06381931fea2bfc4d188191702377c8348e871436474c5368a531476283470d8a371496299482c8e7f1c5a2a9455b8e6918aa387c6ec906f1da6143c6e88c5d20ca2e64663880f15ae3f6c7aa8a23157e28c45668a471eb6298485090991bee2acc8b08ac922ca3d6484f8e0116c62de45c791f723e22d846ff8183166947de8678341066205446eb8021229d42de79487a90f461e348108dd906ba1d5c6e48f089a2329b440e82991d76202c27b84f109ea1fac5fb8c65190228ec5068e1b1cfe2794611816702ca2cd471f91b1236e166c688880f15ae204457f8fe11fb6070c0cc819b016e031c5118aa514a6268c51a8e2d1bbe292c7438a65143641645188ab7148e39a45308f5521322acc5678f5b214237ec85b8cbb07560d1c3b48355191e316c62a8f09179a43d470b916b157e3fd46818cc7159220645c08b571eb22d8c84f91631bfe2d845bd8b8f218647c48e9c78d0e521e928f8cdd91da637448328b9916ea2e945c590b117422f548578bd321363a246138e71182a1b9c15888271bb6209265dc16510e2207479487a91d9a1e348a58dd902921d5c7848dc921ea385c1b38d0319f23d7465d8824a3d7138426f881d09aa202414c8eed18ca479473c8e9919023e2c70f90f91d7613742698ebd104640f47a3838b071e3d1440891ef0b5e16e43f9904d166a323c8b58cc7101613d4402806f103647cc8fa8ec523d647c411d824110321ca48e987691e9a3c2486d85170a1a43842f085d9104d474e40c872909aa202427084df103a0a648f28f8b09ea2014037881b20d22f3c5c08df31bae29b451d8ebb141a386c73f8a23146a292c8488bad15fa20445fb8e7921f2279461189bd18a63ca43d38ad71b821e4c870910f0912123c24390db0b9617144c3896f11d63d746ea8e7322da33c400e8cf3095e3a1c73d8abf2256294c8438aa51346286c7418a651cc63fec5188a1720b23d547428a47156e428c5218a61159a42648e951eb9be6375c402806f103601ac4118ebb103a05948f5823b046209041aa834d10323ca439487a71d9a3704870910f21b6172c7ae91e1056633848a451f58eae146478451f39fb6203a8f5c06b1986207470b91eb055e0acc81388250272375a8f7c38f10220e2c27084df103a135440482991dda479473c8f8b1c3e43e475d917300de202c40d91ef23e208ec120881923be3c2428c8ec50e521e8c3d28f291b820d3c40790e11fb6436c0a851f180de206c405806b1986387c40e8e1720a20abc1e483cf0566409c1b091eb0ed2433c0aa8f08a3df202c27b84f100de206c1c788110716387c40e829902ca203c7ed91eb04760d5440c8f2923be1ea43d18f091b7247b628c8dd8a3d7)))) (q (q (q (ReplayFast.packedGroup 6 0x35348049019005e009480f854709ba134c87a8e171b0235144088e071ed23f1a771c7870e623b8a7e3c8191f8e37646df8729223535166718d2300ce01ac40c8d3b033606640c980bd23de3c4c810902921be446c6a38649104d36061c79051102234dc28d914f0ab2381a6a8c81d197608ec1868d1d21ea38d41af826d1de20f246e98de7104643ec81f87870f1235cc6ea8f812355402640d844709be207426a880905321384269905f23b6090440c8421201217248718d51081a36046a28f7699f7202c8f483a11a7639e426f881d09aa202414c84e106460c7c1928eed1036450c6f08e1f088e33ec7e6910120be476c40287871c52348c6698819011e40fc8d48d7323e61fac411838f23ba204408e85191d6d47ce40e8dc91bb237cc3948dd70f4a04743c691dd104547a68f48187101d41b608e8e311fdd3bc61e488230f1e1b947784ddf982646fc60a4f4998ba3e0462d4f759eea20128f4d1e90b5616cc26f881d09aa202414c8f491e52377c4088e7909c23af477687a31b7241b440291e510163e2c8f98e1f00de08ec40d88191ed21cc47b6cdd90aaa1444897506d89be207426a880905323d2473c8f2908ce43ea8f4c4df103a135440482991e923ca473c91e920da47a43fd84df103a135440482991e923ca48e188191016377c4088e7909c23db440d823321ea417c815900f1c3e36e43968f34a3d3202c26f881d09aa202414c8f491e52377c4088e7909c23bb48f488051f7e20648f28f8b1c3e01bc8838de11036144478b87290f4e370487d848921c218a488d4fbfa3d2201426a84e109be207440482991cf23d247948ddf10223bb44058cbb23b608ec70f806f220e206c2888f171b721fac41183c91e5936e63d18db90f5147a626f881d09aa202414c8f491e5239e423390fa9e93137c1f8881c9bbf39e426f881d09aa202414c84e11d7a0e4c1c783951e4e208c6ef8f291e9216ac405854f0aa23bb43d187a923e64084766878f047608c411f823706ca203c40c881b0e6247a4402901f033203040c980bd016e3efc8a590fb1ab211ac6ea8dab1f56344c6e98d05076e404e35d8f858ece1f1a6d5c8231b561b8c6e98fef1f020ccc6f48dd7023e0dac0fa8f42a3d3119c87d506d900a3e5c83651c38d3a3e327a4c4df103a135440482991bbe3ca47938e7909c23bb43d187a91b723d2440291c320db3f348f2ce2921f5470e70f806f220e206c78b8d7322593fce7f9881c9c1708ec40c4f4988ce43ea6d5c80f05563efc82b4f7588423dd26efc4df07e220727b6c4471ed946fe37291be9f77442c2e88fba9ff7375c7ed830302a138568278e151cf63a0c50b8ffb1d0a290c7a58e8b1bbe3a1c50d8a311492386c73f8a371496424453290591b563d24530909915722ad47058acd15922b1c85a90ab215a42fc85190a1213e42ec8b08dfb1bfe37f45b18b6116be2de45ba8b71171e2e2c5c390c3174e2e8c8e14fbb9f76440c86d8f889cf339e4279880a9d7707c47a14e799cf2061c4074e799cf237c475d84df103a1354404829909c247943fd906d101613d4278854f100a407c69191e91c3e01bc40d875f1f0a3c2440885191d8a46f440c8051061207ac11d90551f1238d466c91e384da374a7c2c81d05320e3c4118f8523c620747fa9012a3d31fec26f881d09aa202414c84e120be0d5c776823b1e523e3440c4cbb903a3eac43e8e16a0db137c1f8881c9bc71a3c6ea51eb87ce0fdc8f58822a02708ec87a4e4183d63d0a80fc4df103a1354404829909c2407c72051e59cf237c475d84df103a1354404829909ba13842698ebd063e0fc41838eed1e52479480990dd06ba0d9440d8231047e08ec1208de3101613d42788805101e41b47c58e1f198632ec2d985ab0a62149c2a387a9225e44e42b280b91f7e054486d8049009e36348148ee723d20cdc411506d89c2137c40e84d510120a6477683f11cf20c7c7948df1060e4794809835d06ca437440d8de304762064405880f09ea201427888110482348c75d84dd09a63af471491a9225637b42ac906d02a2436c8d68183014238b441187eb1f0247ac8ef8fc70a8e47a2716c3c50796452a836c86b101d34462ac914a9bc7137c40e823b103208fc11884d510120a641f88f2909c23bb475d84dd09a63af41c78199018202dc0c98f271046202c3d491df09ea13c4766878d0f1e20147c08dd9101e372488f8fbf0c1605448a58049009e20946f18fd31a2211ac8365013a3ca348c27084df103a135440482991dda2fdc1f88e991cf20c7c7948c53060e31946408df114763aec5068e1b1cfe279461189bd09ba134c75e816d02d6059c0b2880b14da2cd427a84f1100a404c1188237047609041a6881b175a20645c08bcf18b641a465d8e1f0a6614ac7e68abf14aa38a4669808f235238b48958ded1ff2204457e85590aae203c56b8aa51cc63d5485191eb104640f47a391cf1fca0ddc6878d1322922dac4b68ce11f9245847398e3f22723a1c3f984af0186286c6478dd51f7e28dc8b585c521aa288c5258cc70c4628c45328b99148e41648b28a61156e42645668ab31eb62b248508f591bf6427c8e351eb8b3647aa7fccebd071e030405b8f27104620943d48e3f1bb61e343e991b12376376265dc4df103a08ec40c82371036090440584d510120a641f88f2909c2) (ReplayFast.packedGroup 6 0x48450651f99016283c27d8a0c9c3328d470c4e75a33639d26accd5923f2206291bc78f1ba948d621590fca4671d5c6ec52318f1e1e92917d1c31031487634e86970d46487440c522d92da34dc4b75227846a489c40d522b96ae07b45ac507fa0fe2042914c097013a374a913c06f1f1d330e7c58cc321f1489614f83b6a44705644085037a06e208a8b8cf5320c145be8b78e0d22e1488640281e521c9487e40e84df21d5487640e8233052e43d290dc81d09be3df2865c81d2056432a7e5c6971f963ba2865c2972195486611d835c9efb3df41ae5217934612a44d05215a272357c897521390223d3c89752118f56229c3d4520f853e206a7bec81d1efa43aa906c44509ea3782905cc5d1a46316a8b4cb7b171e2e9485890c317aa45a48e28e8916be309c6fe8e7121762f4c86090af158e2e845578b8b1d162dd452e8b6d16d6178c8d55209979e3b3c5e64d239a4638c2903cb6d10f62daa902cb5703e62d62901c4ef207d48064d184a3134136ae85d8a5d1b5643028ffcaaf158d36ae6d58ac6a3fb304c60a82b9056e374a8fdcb9910fe2e5a8fccb570b9a2d628f8cb99172e087410d88249edb3db44084dd18e4e1cbc6ec4e33944a38cc511506f96da07ec5b54e699bda3f8285bceb7102137765b88b86a0bb3ad484151f7958e47da831c4a520c547de86090bb1bf947066fc8b8d174e42c48ce8b89174647028ebc4f51009418e7e1849d1fbb37b46ea4f71861a3dc26dfc30d1b7d419e034806d1049471e60986e1182939ce70f8de099c3474c40c4d0f8eaa1d8c6ec51cf903608bc1b18cf521e13fe62e690dea3bf1e4c6ec4ed9944a408c5114da39b463b628d6c32f0652375a6d5ce8b155d35665ab81e716b13c5e7b48fbf8aaa478a807c55110153ade4048fe121f1477623188089f2b0a647ca869710393a7e74f88189b7f08d41b14fc7903a3b5c8814d45903a3b5c8924da590361af422584c71b4a40726c0cb6d20ca37047694d4d90463f248a44e499b263922771cfc91045476676285310a4e3bc6305911ea0331f4c19c8822a35729548418a529da710fc76991409e2720747be91a49ddf0c3440c51ef83ba3a927bbc8eb21b623b26a8caa520862a9a72acb99172e40cc307847108ee375270acc5d1c62316a819cb99172e407c3048826a207440c40e506b8b3216848354d43900a10647d28d43206547265128137144547ce4358150a1a7119c21090fc9daf1b6c76b504d901e02bc8a591e5a1d234de05080991ba5415e82b91731ba5348e6f48f809aeb34cc6eb50738e72382c83951eda28638248f64d079346031c4d0501f973218545cb500996da07f45b55103a24a22a47614f8f9f1e206a8f4d1e910193b666ad8ed8a0672014819889b220533ee40587570a3244fa73ccd6f0a32478e39487311bb1347640e8cbb0476347487a8e3523c547a68f48187101d47a68f48d3b1cf2137c40e84d510120a642708cfb0b6616ac191881b1016152c2a887691dda4024402901f1a0e09041a7823b103244346ba8d231f16387c8a08dc91a6e0e3c41191d3207e35cc6ec4d379c3e0c7c4088d371ea2144408e8dd902a2436c8c04d23869e0d1440e8231047e348c18f8d3b053246a404391e5011e40fc3c4904d033603040c980b7204e433c41280491e9a04740138dd70402434c68d9154a09b37b440e823b10323af4408904d0aaa37548f991c89aeb39e467d91e90b6a0c8c40d880b0ed2153c26f881d1a0e08ec40c910d20d22e041a28c5b04822f3c1189009100a407c27084d510120a647768bf7063e31542a58a3b18ca151c2a88a6d175a2cd42d98c8107423a641d58c8f1a76283c4f28c23137a13742698e29091a120c2448f8b130e25bc4768e1f228237248c08dd91da6420c2888d751ae24194529881115fe421c512880f071e031c0c980b71fb6208c73789a3219e45ac7738abf198e376c70a882718261b9c60a518190321ca43d28dc121c1341e8048805203e138426f881d09aa202414c8cfb1016153c77691e9063e152c2d5832310361da42a385510b660e8469d8e7909ba134c75e90f51c2e38d482f8d0719c6387c8a091811caa354440c8f7723de44363c387310b8e44328f7c82323a6202c3b48e1f228247bc4088f691ddd47be411806700d6338c6918d3b033606640c980bd1fc247bc7898deb207e40846b987a523561e346ae8dd91da640a46e6841d1fde1b9c4134f779046153c2a885ab0b66135440484d3023a375c87d903f1be60c043c38d7306be3e047698cf906623fbc77386e71bb63dda72ac8231c2e11ac22f8e55103240646f491ab20421cc41af8f811de247628d5c8230f461e943c3878d0f1e37646ea8dcd235540664118dd706020d7c7788e3123b14606402806b19c60e3c1e783c9055e41441e388111a6e047428d90cf22e63b9c8f08fe50092340c7ae4e559c2e338c71a8d23061a3fcc1af8cf91de20f246ea88231caa1b8c1cf91810579402627084df103a1354404829919f6202c2a78eed23d20c7c2a585ab0646206c3b485510b660e8469d8e791d7a119c22391412012354440c84210b924064015802f1dc634dc7a64ee39cf247a467d880b0a9e3af426a84df09c2207440482991a760e842d985ab0aa2152c18f8eed08ce0c8c40d8769088e45046a888191dc610842e4840d1aea)) (q (ReplayFast.packedGroup 6 0x70c4075307868a385a982c1d1201e3b5471f5303871a0a341de530183a2403c752913d11463b8a97fd2db03a6451297ec7530d8a1f1a963c8070d2e4b1a97dd2b310314be62358e1ca5ef108c216880500a2206297ac0f71f5d4bce2a58e3ea347112c8824ecf9d9e468a978d02b0d362072977cf7b10153cde79b82a310114bb6007801510494bae77a9104a5d33cdc764829922094b9e5c19207170148961919224a5cb20446d687b324254b8e14a83b69db7153c40552dba5b63b6c40352e1864a3e7a8dac38d072a46d296fc3251bc1493e8f483bca41f11149074e03871e484a7c9c3f71f2548f68a4911906ea48f28b4d06922d136066c0880aa09b3b6c826528999a64a22829d0531c05386e70d8a4c9c1f383c92752dd89f2203296dc0fb1012136c08288129db7138476d88129f773eec4024f1b80ce3c6a907d20f10113b4e769880aa0af347c82b4d439a86201a8f6d1ed101541d683a8808a59b4b3440452c38a9e4b0a952c54f254935c62a78d709ef33de44095291a522201a922d24510114836906880aa3eb47d440550d1865a434280bce9d202d39ce8078e72a1ab11bc3c490d4a5b3410c81652d79c56005c84352b7970e2e2495b8b82a5ab32043c28c8f22d54b4e2cd8fc8a5a3446443a9114a59f2e1c5d38eb09def1b6477b5069a40a41a440d4edd9032155c2aa8edd23c6437a966c4d508c64412965c35d210a4b2a807d00f259705bc40952c99026137c75252c789be43f27e4c8231f923ab2962d00f02ce3a9288bc8231d5a224c88b52c1a5820d72961d00f210a4b064498362a3af2034714808923ae43ea94ed29d10114afe76683830f514af684292bba0420c2c3d152559a4a0c1c92a52b9864e0c6c79652b79702481c8ce4eb197463a5c94f9208a533208c15981cb1d594a8e40488251dce4a8a7d7c81d07d20d7c70b8337066a3eba660ccc1103a406c94c8e17054a3ac295ace4721ed4ace88d88a521c1391e4028e4721ca44c40268cc910494ac670f8de0a413499490492af97a649d2956ce1f228138661fc8e18a557408418587a4a55343d41af902107121e92710c0bf1c414a9e3e587a8a54b403c7b852a3817643da950ce9724ea2f4c94fd0af1d2a47ec5ce4d71a01e0c341af4d6d9ada35c48a1529da1ee216c7c5529b8f6649aa94cc81d21de222487a529782b23ad294ac78f0d0e1ea2949c7f31daa3b8471f4de7855a0a9c8df8de71ba53aae27a8eaa9ef31fec7bc529189aa118487e4cd799ae374a947ca4523923a02946c8091f163e9c14e8fe0a51737d46eb5289900a02ec66c80b5104a012c71e4d57900e207434984df1aad426e6e28f34a2cb45945d290b117aa2e848578bd321362e748478bd1213a42546138c2918423d1c6b15171934626849008fc310213ad68d5926f1d6942e685d90b915fe42f493e91709e67268c79989a0a50f3094942d05318bd49464028e2b0036421a741ce8324a14a0e57f818d15f93fe686f8ff903e62012940caff0b122bf293fca2d148549f652a851b14a549d65ea909b1ce249d293dd27b16d935666ac881ca4f7178c5b552798aaa381a8ccd1cf1c9545668ac865f23321d0293bc67f0d1237526acc28b054a385a72ec8191036079c72e5205a40a35644025275984e3a22935c80d24d637626abd0fd1aae3fb2939c81d0d921364875527183de374a7dfc80d0f0a3efc71b4d51954a2a9c6a8855910213efe7df912ca4df2954529926d8a360574408526b9d8a49a62aa912ca4b7193c92d52678c9a209a932cc651e8a331a931cb6d0bbe2daa724c81b087e3922822c4752089330640e826905523302930ce1f1f15497e1b0925d87920eea92dc3231035411623e90451a6d49662cd880f06e6208a92bc44b101549561af835d06423cfa929d1051b3e3eca743c7a31e1e3a749125091864a0d72724c60d2039355e6ab8e491d85437619190dca02f40841c287a29eef3f240dd9144a3830e2c18e83c0a477013c75750d3a1a6201a7d0cfa10caa43d291cd239247647028e2d239247647128b4d23b247245a284ed23b213947e68fc8f77202d413e8fc8f77209d39fe73f9090a18f3ddc863516d9eee45b280acf77202942267bb90889c233ddc708516f9eee45ba849cf7721253a168fc8e84a0633ddc8184e0f9c1e3a1a8cdcf772335431691d90c49cdb47e47bb8e6ca13748ec84d5095a4724252740d1f91d013a2691c8e88a0a748e48295167a476459a738d23b1ce1358e91d8d629eaf3ddc8fc8f56a11b3ddc8fc908ca12f3ddc8fc9096a4a347e450b524fa3f2286a70dce1b146d367e6ad8d9f1ba9493676683810f493b567e488230b36203c76a88109aeb34f46ba524b9d3a1f1475e83bca49336646b251339012359489952478ca2194c1ae4e19846e3862922c06f053e3e2a907ce1f088e483c7c552438c1a18144134ff9903210947fc5241865a0c041b2523f9732184c5cb523d8716375a6b5cd931ad6375436a88269c830c147204e75903238f489890db0b96437a70ec5c521a933de8478e93233f47ec8cf4cb9997233dc4124e1986160d728eec1af23ba203273fce1b1cfe28ec70c8a2310da2892707cf771c1e26f44dd8e1d1ce947ee5d691fb175d48ee5fa8bf724761a6440e523b97ea40ac5fb523998aa0c946294e1b9c3647e68fc8805141e) (ReplayFast.packedGroup 6 0x3b6c8ee88130ff63b6c405875f23ba204c2a781ad1022388c14c8467100a118c71492ef1d4a38fc24584df1daa166c407882307ce4dac2b58f9721ee061c3c391ed1be646f439188190f4a01446c88ecd26524c4c7cd536b9016153c3af859b10460f9c26f91a725ba13c40c38f15238647d440c8e1f1b2243da8d3d1430aee44b26c8c80500a23ea465d90e503d23f92711cedb103a388c8ee84df10253b6e76d8d9110e6203a76dcd9110261fec76d507da1f241f405e91a69db7204c7e88edb1c7d36466c8936b0fce3a8c3fd882310260fac4379048a6d7364440592ef26d6204c1fb886f20914dae405936b23d23de40c1880e9ff720140288e3d19e23fea834d0691d1935466a88daaa56f41a495b51ffa3fe3a0a998d33122c942e66a890b8a47341a49989238a38b4cc48e251699aa24cc48b451f99aa247fc8fc504fa3fe413a849d1ff212540c68ff90309e0347fc7804df7a0d237da8ced0692339431699890c49cdb35448ff8e6c9bf341a46fc5167a662459a7abd1ff1ead42366a891ff2119428e83490a2a12f47fc6a89096a0c335448304e7f9cfe35447314e6b9aa239fc735537d9aa22aba9bdd06916bd4de69988bd09c37386c5324e0f9c1e28ca9bbce1b14cd4dd66a88ab2a6e7354455b5371a0d22d829b7d06916c54db69988bd29d434cc45ea4d159c1e28c2977c0ff1026153c7534d91903a364497750ef96da179c5b5500597162dc49a7cba7269d4bbe97788129e333c647a04f9b823a047c6eb4ddda4c637727cac19d15f94cde4d18d07266d4dae9b588131b23060c4074da19b4236427d4c80519b23ea29b5d36b0306203a9b5d36b1f2a0a643fd8467100a118c7148f9b1c3e3e5c977880b09ee15ac3af854f1ef2470c7538f090916206487c87a31b72014411d90211e9e420c408900521de3a7c7c48d1503d23f827cdc7fb1f9a3e6c7524f958ff6117c40e865509be1a5c7ca90eb234a1b147508e9d077a076c7bd880aa6d7061c40753698d0236229b3ce1f1f3d4d966eb8fdb003205dc8a7536392da431a977c4df25dd4d865bd915f24e934b61de8d2d07753e563fc8f94a6bf3c2470f8e3ca6bb16047f08f091c3e43b2673cce519ce40b29adc29f1f714d6696e912ca65320140f5811f21c949d69988b7b16ee2e445d290b11c5e49d48e28bd325ce4ca29abc23707d24ae29aac0fd01ee20927dbc7591f6d3e363488f8ca6a70a5c40e535196e24d3e5c392a1a6624a8293cd279101933de8d08cf6a5432e8c950534d902202f47ce501ba002406c7fb500185524002806d22d101d4abe7078e7f1c363544834933114ca416455b8acd1cd642d48518a3b1466291c530909915662b2485590a11bf62d8c8b18e85148629747458aaf158e42b484f8dff16c22dec5c790bf217637f45af8b7717162e9c717920516e247ec5c392aea17f354485f4f3590163cd44509142a40b383c70d8e7f266241a46a88e6314ca416455b8acd216a428c8b08a3b1466291c530909915662b2485590a11bf62d8c5bc8b8f21863a145218a5d1d162abc56390ad213e37fc5b08b7517162e9c858927517a642bc5d18b8716e22d7c6fe90bb217f430485f8ad520c247247408f529cff386c5368e7e9c37383c70d8a312392203a6a8cd51101941a68348819240a403440d534b89ee1e1c87d5349903a0f9c7f28cbaa68f142486d91f2a45703fc409854b1d4d3c961f38f249c1f383c8ffc9e725b62792746d331101a354455f8a5d1d1e2acc5648f59213e37fc5b091c516be37f485d8f5321823a348ff500da01a48ac4025345a3a2477c6ea86870f4d477e8e8923f23be37529a1c183101d4d065c58b71174e2e1c7178eb0a67f49948b54d919b22375299ece2b003a421a903d26320ca185c6ea5209a6624c245d290b121862ddc7a28c65198e48248e290af17022e849038b7117194cee6098ef7182936b66d68f4f1ed2189488f5339895e43da99bc4af10214cd65369098a6132dec5c78b911702481c5ba52879ce2358c61392869d933b249844e239c46202a948c42125214abe5d08b9d1d2e3a54957533386320c7c6eb51a390121b3c8d14d6f9bc235bc89f5331979e3b3c5e6525da4ba0d9a997c3c906cd4cb61a08eb89b6b44fc6f08db51e9d4b7696e880aa6571cd402a8818a6532dc48578b8d17413d8640987e51f7941ee83d8f60a64f153c2e152f7809e201c97b8d56a64b3cdc25f90f69b57204457e927d1b55488640486c72345369e4088f4f1b4e484a8d7d1af2441380e75e8e02a2533bdc8945323900e1a1c8748d991d414c8640e87e91f8d387677a8e1c9f5720741358faaa63f0e2c18c83baa63b0c941dd531b868e446298cc823066a0abc88c83a31e594a2694490ec9c4b207481591091c4a08ec07c88190d3a201a98bc38d051a0eea98ac1bb22794c4e4118d29071640da988c76522194c3e19283231f3e495e92b881aa07338f441b9130a0e70fc4839520f9c3e483c2258805207243928f2c7af20254c2e403930b25ee11ac8228feca28f0abc91e4da79b4e451a771c81d047609d41f8829921e94c2679b8299259935c611d8d7099af347c68c8cd6a3df4b6c80791eea5ff4bfc9848ee29f5720741f382a91f55435e86b91e4a61b1f5c8814eab9d562032985c8070d3a3aba984c1d325b61fac7de92ff1022))) (q (q (ReplayFast.packedGroup 6 0x10fc81a850d21b2142c9598dc51a9247b441385c70c92437a7e2c5690aee469c97ec8a1220d39ce4d0939fa66e3752660c187101d479673f8e1b20b24dcc56690b521464d848b28e23a3a23752829c80b1026414c41187e508d6117c7118785252a4792711c187101d36867c590f9016e3b9a829d053102632fe810830b1e1e1a741868818a0a7414c4058813103a137c3fb86c508d6117c3b38cbf0f0a1a5c3e391031b421ea265fc187101d414e405829910261d9c8298cbf0fe6388a65fd0530ece204c7148cbf102233043c287f3273e403c73992c509ee122c7e68db91c3e3d3c784539f9026119c402939f19821e149ac87f3197e2044829876705323b6c1f2846308d6117c71492fd24324b0440c92110d3a3c3c6dc87311e9e3f149d092ad25ca4e644074fc590263af48f490131baa203c6cc8fc4a5fb0f9476a88130f0a4d643f9881107564bf496d80fd01ee3aa497f8f612232203c19b91f300a2012440c8ee7104a1a747d380c3225a36e427b8527253644ea97ec2991f16330c035880f0fe61e1414c8eed0f523b346dc8f0f07564d6440883e523e6014402488190e6244b4935929b25ca4bf47e8859b20b63eba660c187101d32fe829876705320f9440984631c520e3c65f900f19821e143f992931ce64b148f78e3f259213c42458fcd21f23fcc78787a91c3e02f440c91e31d9a1f6489f8dc91d723ab487a83471fca34141e14cc1871e0a641f2881319820f0c1b487f307ca4b148f784df20f9330614c83e510260d543f992c523de137c87c80bd198132fe1c7939f20a61d9c14c8edb07ca204c233880508c611ac22f8e291daa32fc3c287f326b2409c1e1921906ca4b0440c8327066e08fc89692111d9a4e849cb92ff1fae0b243ec9116a72f2014033829921f24e5c05b8d2f104a01240a88cbd1eb9409e9ac83e51daa0e3c409831f063244b4813806b00ce4e5c07b92ff1fae3c6c0a88051009220644129211066e1f6488c539780ce01ac70f838f05320f9477690f91b721ea405b8ecd1e3605440248825066e07148678eb902ae4a543ea87cd1e1247646ea502786320c7c1f28ed5071e0a647d38f8b016e030407e902702a201440248819104a484419b93a106bd32fe0c3880ea73f414c3b3829910264e7c3f98e22a73f15a42b290531db60f94233880508c638a49cf8811197e4e5c4098767273632fc3f9880f05320f941d593911dba387c9568f690aee3f5c7768fbf10324e8e0288d71221b3dac8f94edd90261d9c3f9880f05320f947e68f8b1ec245147bb91190af615dc19c8f6b0f8e404c8a0934723e618bc311862d00a2447c76e539ba01e469c9cd4cbf830e203a9cfc76707ca204c1c79043273e1fcc8768e73197e0ec490c92c110321a7488692111b724e849c292ad1bb2420c6e4902d1fa245129d0cecd0532204c7e68f8b228a0b243ec8fc8a1db204c2c3857d255a3f348a24cbf871e0a641f283c310261fcc8218767101e3fee1f28ed506320c7c1c7880503823f6c8128f9d199602dc7fd92ad02ae0564773933306ea434465f914a9ff70c6418f829907ca204c4028fcd1f16451407e8ffb1ed63e6c1af837505920f8a7fdcfdb1daa20147fd81511032012490888251d9a1f6419b90eca73f061c4074e739ce63f34962539d9dce3e2a9cdc813201e39cc7e6913ca72b423c9bc51e5a3ca3752829c785035a20441d683b505323b6c1f2881308ce20142318e2920a644b427984f7101e061c3f992e51fa2166c9cc900f23de3bb46dc87a91d8a3b348fa8eb906724e529ccc8110b361fcc89692dd1daa48641b292c123e6206419b8ecf047e436c024869d24224604766929b1e9e4a64969913b1dce209416480c321ed4b9627b829925ca3f5c7628eed1b71414e0d68811076a3b6c1f2856520a64e5e3b388130fe64e44807921906ca206419c869d1e1e36e47df8f170e624e563b3929b1e9e447c9c9c6230f8d4e468d38e3ea0a7061c4074da998ca430485d8dfd26f62dc45c38ba3253e4a8474b936d198e3a847388c5d18b6309c6d49053235630947a98d6320c24de485e8cf72166467299fd33f20794e3e84f938b22d14e3640984d3227a35a47f6538b9bfe4dc29a8c819170241949a8534f8d26193c380534190322e049319340a5cf08ec80d4fc5a3e6013c7e24e21934638844d0535197164d429b0ca3b14ba3a2c9be8ac7215a42fc84f90bb1bfe37f49b8937b26c148e691c8df925ce2e349a75165a33639ec8ff8e8324c645929c4ca5514a64c4e0ad9312a70f3a2c9be538589e24ab46b9912ca70740ec8715381830e203a976d2ed1e7d4dfe8638f00a4d313bc9344cb99c7a013465c4e6394aa4a5e94b8a52a2cb431c78092ae9d0725b423e896ea1db43b41af4dab9bfa4dea746c34d07924422824c1f51bad3a8e43c9114a627055c4124f97957e4aba9b5c3c9068a442276ac33504620d7a876c2c9229144661af82c922313f1602890db10323f147f64fa79f4e21848764e2388c638a49b3922b1f154b5e68a8a4726ee41649b98acd1eb645b473d91ff145a290c531909926ea2b247ac90a51bf64dbc52e8e8b26fa2b1c86090a71bfe4dc45bd8b8f1cfe42a48519163100a431c7808e81217237f49bd8b7717162e9c71792a1170e2dc46fc900b25ae42328eed337134140e681c88049db7) (ReplayFast.packedGroup 6 0x331c7a387fd18460a6423189bd08ce2014235845f1c5237c47e885ad1f8a203c56b91c91eb634548508a471bf629849b7909926ea2b247ac909f1bfe4dc45bd915f274248e40b2816b274a451c73d91ff145a290c6a88dfd26f62ddc7588b9104760d9c79f933d030a261c7b090b3217a41847a98e811e024ca480a8ff7200233f47104f619bf22e3495b8ba71ec13ac656b8a3b101e472468a8a4714c242649ba8ac91eb2427c6ff937116ee39fc70d905926e62b3485a90a31eb642846fd936f16f6457c7a38c23137a201440c8b812612388c9a08b8b175a37545d3935700de08dc6f78e2f1fb60d9c75883351ed63cfc5c38df9216642f48308f531d023c0499e93291d8243dc71a82b307a245cc93892b4a65303e406989871342405299ed33d1009451e41183f1100a466c8b789a31342421c71580b90186004400e88251e7e451a9d2c805137a208c6118c8f19020fc474c903d22d6203c56b93a12472059414c811f274a08ec0288e4103d64c649948f5d01b63fdc65d800d05663b9a9d2c805023e26f46118c8f19020fc474c903d22d64e840d68afd157e39fc536880b102249f470d905926e62b3485a90a315ae3d6c8508dfb26de28ec40791c91a2a291c530909926ea2b247ac909f1bfe4dc45bd915f18ca208c7a28cc71e8e0a649d283a5071a3d0c75d81f5175a4034711905b26f637f46a88a43145a47fc73d919b22da38847d58986a74b206434e8805023e26f44118c23191e32041f88e99207a45ac4078ad7274248e40b28a6d101606b44088abf05320f0474e836b1a5e44b427893a506ce4b4475c823105660b2476692b50f4e387c8fa91e2a74b20141a693a5175a01bc0a490e4a74b2bf473f881124fa386c82c9373159a42d48518ad71eb642846fd936f1476203c8e48d15148e298484c937515923d6484f8dff26e22dec8af8c651e8a331c7a38c231c46416c9bd8e351bfa38846a8919b1f7f290c7b4ce7b23fe28b291cc1ad15fa2afc73f8a6d1016204493e8e1b20b24dcc56690b521463d6c8508dfb26de28ec8e48d15148e298484c937515923d6484f8dff26e22dec8af8f4707e2437490c8365175a388c7b5937b23e637f40278d51130e290c51691ff1cf6466c8b689a11d064e7a9d0c1ad15fa2afc73f8a6d1016204493e8e1b20b24dcc56690b521462b5c7ad90a11bf64dbc51d880f239234545238a6121324dd45648f59213e37fc9b88b7b22be31944118f45198e3d1c1f8880507520c8c5d6929302ca05ac1a393a125a20dd415982af2666437c73d91ff145a290c6a88dfd26f62ddc93a8b9123a2430c6ea92391d0606148598987217a41847a98e811e02431c70889a123c238aa949c323175a0ea40d68afd157e39fc536880b102249f470d905926e62b3485a90a315ae3d6c8508dfb26de28ec40791c91a2a291c530909926ea2b247ac909f1bfe4dc45bd915f10463d1c1f888051daa4a4c73d91ff145a290c6a88dfd26f6388c11d80511dbb44341af4df19016323c64083f11d32204c3f5903d22d6208c7a387fd18462cd4402913d201e437476a8bad197a4904965921906ca08fc1938f6b066e37c44078b81201e28ec0d68afd157e39fc536880b102249f470d905926e62b3485a90a3100a47248f98d15009e291c530909926ea2b2485590a11bf64dbc8b193911bae437c73d91ff145a290c52e8e8b26fa2b1c856909f1bfe4dc4711937b1bfa2b5c6a8539195fa39fc408927d1c3641649b98acd216a428c5c08a3b239234545238a6121324dd456490ab214237ec9b79163130e206434e836b261625b48b68e7b23fe28b45218a5d1d164df456390ad213e37fc9b88e2326f637f456b8d509be3204c3f5882307e244f480787fd197a0d9419b88051ed60ce4193921910164b2c11f8ecf24823b5486e8f4705320f044078ebd10321a745c08bad201e28ec59a81ad15fa2afc73f8a6d1016204493e8e1b20b24dcc56690b52146204c3fe8c230fd6208c40291c923e64d1c68a804f148e3fb4530909926ea2b2485590a11bf64dbc8b18df11bae437c73d91ff145a290c52e8e8b26fa2b1c856909f1bfe4dc4711937b1bfa2b5c6a850df900a466c8b789a3134238ac05c91e09be320646f88f4303ee437c871879d0e52365c9358f4f273737543ab8ef0997b203c59a81ad15fa2afc536880b102249f470d905926e62b3451d8319063e3b6468a8a4714c242649ba8ac9215642846fd936f0752403c86e8bad07e2208c76a8e7f216a428c7a38c23102620149d18b812526458c73d91ff145a290c52e8e8b26fa2b1c856909f1bfe4dc4711937b1bfa2b5c6a85397a18e06144c3529386320c7c41183f1100a466c8b789a31342421c71580b901860074008933320a20dd411f903703922092711c819261231947a28cc716ee49d49a08e22a0b72bf473f881124fa386c82c9373159a42d48518a3b1a2a291c530909926ea2b2485590a11bf64dbc7ac909f1bfe4dc45bd915f1702206407c80d3130e26848b2919b1baa39ec8e891ff24ea4466516937b148635446fe53a3a01e4e8a7b0ce2f25414bfe451913ca63b38a47e691e9263a4d9a9ccc187101d41f61c7907d06d20ef298dd30126354b9683f8cef22a13f764d08e21266e3f727e2c5651f894e861d483471d7143662798819035a20447cf91431c12)) (q (ReplayFast.packedGroup 6 0xeec1db8f271d6247a489e8abf201e4374405924124320d941ae8bad1f360cdc11f93911db2375c86f8e7b23fe28b45218a6d23cb2cd457e8e7f102249f470d8a3b1db234545238a611d224dcc56690b521462e0452e8e8f26ea2b2485590a11bf64dbc8b18e8b26fa2b1c856909f1bfe4dc4711937b1bfa2b5c6a853919db6403c86e8bad1e8e118c4de8467100a11ac22f880f14da4e4273cc0f71c8d4e4680791f3009e4e4266fca3b1db60fc48298299102633043f588231be24c7c6478c811d3240f48b58c651e8a331c7a387fd1846118c4de846b08be38a4192831f0646202c5368ed9175a3454523937720b24dcc66f92db091a122c24484831f9a47a42d990f9130e25bc70f916d1bc244fc73d92dd09ee2afc8ff8acd145a290c531909926ea2b24855929704763fcc7fb8811101e336c66c8f071e9e3f6c6f9914f26654a5e27b8b351026206494b8e791e9e3c346e092b2a52f2e0440c881115fe341c85090c71bf63c049b7929723c9337e76d880b063e0fc4829829910261fac4118df1263e1ff423388051c5244f48078ed519be08ec6b8805120a20cdc7b5935502a240e4095806b00ce4bd478d4cdf9c52119c22f846b08c63b6c4098b3520a633043fe87eb1046323c64083f11d3240f48b58df1227a33ac14c931f184626f466f8e2b966a29b451d831f1db23454523937720b24dcc405927d14c242649ba8acf1cd62bf485a90a317020fc48078ed506462eb47a38813101e2b5c7ad90a11bf64dbc8b18e2b1cf647fc5168a4314ba3a2c9be8acb1eb2427c6ff93711c464dec6fe8abf1aa138ae18f8fdb1032403c40583f1100a466c8b789a313424cdc8438e2b267a12b405c80c3094e3754008933320a23cfc6f6903b21a208fc72693a5040e072486791750a36057a66fcb8114da28ec1f8829910464c7c18f8ed91a2a291c9bb905926e6202c93e8a6121324dd45678e6b191e320474c903d22d63d1c683919b1cf647fc55f8a2d1592290c8558a5d21523a2c851937d158e42b48528dfb26de458c6d0c823071e0c8c5d6831f1db229b44058a3b101e2b5c0e090c1214e37fc9b88e2326f637f485c8e811e024e5c7069015267a33b69998375206d33ae1f8900f1daa0c8c5d68a6d10160c7c14c931f1e8e308c4de880510222bfc683838f157e400411d8d7100a2414419b8f6b26aa054481c812b19d633b478d8da119be40b2800ca3b1db23454523937720b24dcc566919b1cf647fc5168a4314c64cd49ba8ac9215642846fd936f1cd642d485188191702458c75a8a5d1d164df456390ad213e37fc9b88e2326f637f485d8ad721813ad652a8a530a4e05649888eb49be3414c6478cc119023b6c1f88e9910261fac81e916b18ca208c7a28cc71e8e1ff46118299166a118c4de8467035a2afc4088afd101629b473f927d1c3641649b98acd216a428c6f884f30a96455c800913d0b323f144078ad7225a3d6c74e87870f3a1e7c8508f63078237ec9b79293047648641b38e8d04ce09d413689871c42374c806919b218e494473d8f0123fe3a149478e0f1492298c6a890991bfa4dd49bd8ac91eb23d5a949c80b0a9613cc0d6881110324a4c215909aa00333048298c8f19023b6c1f88e9910261fac81e916b18ca208c7a28cc71be2202c59a81ad15fa2afc73f8a6d102249f470d905926e62b3485a90a31e8e1ff4611829908c626f423392db091a122c244848309ba134c4c3896f22da39ec8ff8e0f1b2208ec8008ff719fa4944710904f212629145248a63101e2b5c84c8f5b1aa24dd48508dfd159237ec9bd8f5926de3d5e84f8dff26e22dec5bb915f17223d8485990bd20c247247ab4d919016152c27981ad1022206486c87392622426e95988a12136142a8abc80b1026152c76d87eb10461ff41f8829908ce20142318e29064a0c7c18c936722ae44f496d848b09a643dc9498d91047633d60a1811d20a1455e40987eb104606b4408880b09e6152c192936706320ea43fe83f10532119c4028e291fa216648d38e43101e1e1c3cf91ed1be64ccc949823b1f36014481c90e5003207a47fb8dd31fca034c8ab92d119ea0cdc9aac019001e00549aa8ff6a527202c7cf84430a96206421590d89be32cd48298c8f1982320476d83f11d32204c3f5903d22d6208c3fe8c2308c626f4235845f08ce37c496d848d0906261c4b79293256b0fc475881ad15fa2afc536880b102249f470d905926e62b3451d916d1cf647fc7078a4714c242649ba8ac9215642846fd936f1cfe42d48518c651e8a331c7a38805101e2b5c8e48f59247228b484f816502d6290c6ff8d5126e237f45bd937b22be2ddc5c88f61216642f48308f531d023c0470890c724e34e944d180b913413ac619a823106cd4a4e4b79292a74b20148438e2b0022005c4125293835a2bf455f8e7f14da202c408927d1c3641649b98acd216a428c51d916d1cf647fc7078a4714c242649ba8ac9215642846fd936f06320c7c76c8a2d14862974745937d158e42b484f8dff26e22dec8af8323175a31944118f45198e3d1c61183f105322b5c9498d5106aa37f487a8e3526f62ddc7118b911fee09b47b092511c4242326f8ca3b166a06b457e8abf1cfe29b4405881124fa386c82c9373159a42d48519053191e33046408edb07e23a6440987eb207a45ac63288231e8a) (ReplayFast.packedGroup 6 0xc8c5d6832520a6323c632846b08be20645c091e526224c248e9916b1e9e3a6c648904b1c0a32f4769906516ea2e2c5d390b11d424e0c9bd8dfd15ae354265ec8110aca3b143dc9212a7072e0440c880b0a8e3b4c8a0906516e22e1c5d1929f26da39c46139285184a358c9bc908f173a2e648e8861b0c3e4e0c6ea4e4990263b6c4058df107e23a648298c8f166a118c4de8467100a11ac22f903d1c9232f47e8931d101e32049d1916b2592308c9d04e499db60fc474c903d166a06b457e8a6d14760c7c18c8ed91a2a291c9bb905926e62afc566880b102249f4530909926ea2b2485590a11bf64dbc73590b521460ea44098323175a0c946f89053191e118c4de8467100a11ac22f881917021a749889163197a3f442cc8597101e2b5c6768f591bd24cf408e909f22de37fc73d937123fe4c245168a431aa237f49bd8b7717164c74640916b24ca4e8461184df0c9e4b24962854d268e46046ec923f26622e1c5b8926320ca37546c48e48a63b061c4074cbd9db60fc474c903d102637c48298c8f08c626f4233846b08be451471f84df197a45ac6408187101d33066d58e229be30fc414c9053102637c4660931d234e3ca479388111cc244f44058fc509e644b2934c81110260a6482983f107763ca498e881908561ce434e92b324d21e9a730c54b101549a66ca8dc124d2204c40584f30a9644f4285880f1cc246c409b8d490a02463c3cc51a79026414c14c8edb07e21fac4118df119824c7498f87fd08ce118c7148325063e4d9c4058fa71f1613cc2a580f9227a35b48d38cf5847620140288cf519bd469e9818e9d018a469c4084cdf900a3ea487281e9230f374c7f28267221135b6409880b0a9644f47e884f3228635e440c842b0e721a74988938d1fda4acc2858d471ada408c6e291ed0a0216948c385a8998337c48298c8f1982320476d83f11d32204c3f5903d22d631944118f45198e3d1c3fe8c2305322cd423189bd08ce20147148a3b19be3f442d6902d07760edc7948f27262e3ac4408880f15ae2afc8e4880b24fa49c411d921900a23b8c1b3925d02ca05ac53689871ed63a3465d826704da03dc6e98e21201a4a2496b8ee7170600341078f5ca4e32afc40892711f8a4d62938c82324e23b6c233846308d6117c7148a6d15fa39fc7aa90a3170228ec8e48d15148e4ddc408927d14c23a449b98acd1eb642846fd936f22c620641f888231d6231947a28cc71e8e26f4402909926ea2b247ac909f1bfe4dc4984913102ca05ac8a38e7b23fe28b45218d511bfa4dec7118b77175a4d047b0924526b639e46ea80f901ee4cdc0f78987274a4034846513187e23ac44de880506ca47cc8988337009225b44b7900d013634247738e471f4d49c676d83f11d62119c402846308d6117c714811f06d634bc8068a6d15fa39fc7aa90a3170228ec8e48d15148e4ddc408927d14c23a449b98acd1eb642846fd936f22c63d1c4de880521324dd45648f59213e37fc9b8913102ca05ac73c8bad1c464dec6fe8d51148628b48ff8e7b233649c48b74e79900a49140378e7926b544c657e8a3b23923454523881124fa298484c937515923d6484f8dff26e239fc7aa90a317024ddc7489373159a3d6c8508dfb26de458c7a390dd23e62eb40278e23130e4dec8b68dfd1cf635448ff927ea05b204c66f85ad1fa228ec76d83f120a60a6466087eb104637c498f8c8f19023a6481e916b18ca3d146638f470ffa308c59a8463137a119c235845f1c520c9418f8323101629b476c8bad19e23b8c4c3902d24fa44c44078ad71cf647fc5168a4326ba4d541d1838d157e3454523937720b24dcc530909926ea2b3c7358f5b2152428c52e8e8b26fa2b2c7ac90a51bf64dbc57e909f1bfe4dc45bd915f100a35446fe937b16ee49d45c891d11ec237548598ded1d0642f48308f531d023c048638e1113423884928826d1e314d561f8829910464c7c18f8fdb100a014411d8325077a33b498c811d23e60d1c0b28eb926aa05ec81c914f1c3e3c1a9aec80500a20c9441183f105320e3c2c08e4319da3c249ae811d1c3e07a4872502d87e20a644118811071e0ef4721902d101d36865c88f609dc703e47714cf19db629b451d83f120a60a64411931f063e3b6468a8a4726ee41649b98e6b06462eb4405832510263f446478c811d3240f48b58f4718462cd423189bd08ce11ac22f8e29170233c493e8ad714c242649ba8acf1eb642a48518da115fa42846fd936f22c644c473d91ff145a290c52e8e8b26fa2b2c7ac909f1bfe4dc4711937b1bfa2afc6a85131a336268c4d093370afe37547848e831c3e45b47c580f9130d36865368a3b07e20a64411931f063e3b6468a8a4726ee41649b9880b24fa298484c9375159e39ac56b8f5b2152428c2cb8599170220641928f47184626f4683858123363c2473d843f088647fc55f9065145a2b248b08a431eb229748528e8b1bf64df49b78ac71b4133c641183f1053220441c783bd1c86203c816c82310220e3c1928ced19ce05c4816907f02b233c46848f091c3e44c2988c4f726214e464118811071e33b4673817123e63e748168049009a030405b8153104933b618f8ced1045337e51d8edb07e2414c14c881319821fac4118df1263e323c6408e99207a45ac7a387fd18462cd423189bd08ce2014235845f19be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29b451d8ed91a2a291c9bb905926e626f4683919b1cf647fc5168a4314c64cd49ba8acf1eb611ac22f8ddf06462eb4192829918ca308c7718ea51d4e1234245848909063f348f48da9130e25bc70f88191bc235bc89f93111e922afc6638ac9252d3b8e6119053191e3b6c1f88e9908c6119c4028df1063e0c6440588131c9248dc9c28ee51cde38a42cd8811101e061c640916b166a2bfc56b8a6d14763b6468a8a4726ee41649b989bd1a0e466c73d91ff145a290c531933526ea2b3c7ad90a11bf64dbc7358f552146167c2d0846b08be377c1918bad064a0a64632900f0a9a3ad40288d711dc647cc4c3811d1f362afc70a91ad066240245648cc716f23d648af909f1bfe4dc45ba8b911b5203f407b93a5202a3c047408f4b1d164df456390c1217637f49bd92751ec2474481990b31baa376c85e8e832712425a75acad714da28ec76c8d15148e4ddc82c937308c626f48cd8e7b23fe28b45218a63266a4dd45678f5b214237ec9b78e6b1eaa428c407846b08be377c405881917021a7498891d31d6a458c52e8e8b26fa2b2c7ac920b198e471423189bd233639ec8ff8a6d101611ac22f856b157e3b4c9c7906523a248146ea8f011d064e5a8e2c69d15ae377c94a87a91baa1f4c8e88c5d198e2afc9c74ee59026203c2cd881107e20a643ec838f077a3a740c387a924223b942458e2510323a9483ec3d51ae14e1691b8e4910263b6c405831f064a37c41f88e990532414c6478b3518ca119c402846308d6117c71491451fae38fc246848b0906137c7e691e9201e261c4b783bd1d3a2afc9c2907d1cde4714408938319024a54407916b1baa32f43dd8051197635c48f991bf20d947165368a3b063e0c6476c8d15148e4ddc82c9373157e2b3473589bd22da39ec8ff8a2d1486298c84c9375159242ac85490a31d3a308c14c90f91bbe0c8c5d6880b07e2341c7f990c710322e047808e811e963a2c9be8ac7215a42946fd936f22c60e1c64087a926223ad48b58ad71e92477c85f8cc7214e42e46ff8dfd26e24dec8e2507d87e2414c72482991026202c6f8914523d20ef474e8e291f9a387c2318fd721f2122c71f923708ce2014235845f20fa20449c192951dd636e43d4880f1baa1f543e693a3095e476479d8f17103141f676d83f120a6392414c8813101637c48a291e9077a3a7471f900f09be3f5c1928467100a118c235845f1c5241f481390ed0aca410c7fd880ea46f39244098edb101637c41f8829908ce20142318e29104648dc7e8939919d620444078e2b09be1a5c96492c527463b5440c931126aa3af4925857b1fbe4d649698eb9253247cc166833700924e729aac8190c9e3b6c1f88ed506320c7c7ed881110160a64233880508c638a49aa80fd01ee0b5c828835f1dba047419b90db0092460477388251e9e3e9c6648ccb018646e48a753559022202c1928467100a118c235845f1c523e2c87c9355255a4b742b5852723e64d1c3d4913b009e3fb42578d991ba94ab670f880b064a4ab47a88f4f023a4d1c8c053558aca15dc9564e2b902648dc6758811101e414c6478edb07e23a6481e8e2908ce117c23584631be239249cc8c8122d63f4441189bd184638ac7528cf123d24d52715c80f1022202c18c83f1102620149d18e2a99d738a4231881320a637c472492372732208c19283f105320e3c1de8e9d19d643b42c0900f23de49847844ceb9db60fc4724882308ce204c6f892371fa2201467584df258a3b549c8880e99d7414c6478edb07e23a6481e8e2908ce117c235846310262cd46f88e49246e4e64640916b10460a646758ea719e236a67f990f8a46f208c7a38edb07e23a6481e8e49063e0c6476c8a3b1026202c1918bad14da37c414c9053191e2cd423189bd08ce2014235845f1c5245147eb8e3f091a120c26f8fcd23d2330c807898712de308c03583bd22da3a7473d8abf23fe28b45218387190245ac67590ed23ca08ec0288d7120a23ebc7b5812b02a143b67248edb10160c946f88467100a118c235845f1c52409c2b290ec9c93204c405831f1be20fc474c829920a6323c233880508d6117c0d68abf102239244118e6f1f7a166c96d84df1c7e403c9c18c81101e45ac65e8051197635c48f991bf023a38c489acfef226a1eec91b4cbd966a2bf476d8a6d14760c7c18c8ed91a2a291c9bb905926e639ac56690b52146202c408927d14c242649ba8ac9215642846fd936f08c626f47de848d130e120c4b7916d1cf647fc5168a4314ba3a2c9be8ac7215a427c6ff937116f6457c409859b1c7e151c26f8c2309a61374245846b08be377c1918bad064a119c40c93112612474c65e90c31da62b5c57e8d15148e204493e8a6121324dd4564916d1cf647fc5168a4314ba3a2c9be8ac7215a427c6ff937126ee41649b98acd215642846fd936f10324c245c0906516ea2e2c5d38c651aa236a46fe8e8126f63c049a88e11198e4cf470a5383830e203a724c1ad1022204c4058df107e2119c4028f471c92166c71f880f030e4e8c6408b35035a2bf455f8edb14da28ec18f83191db23454523880b102249f4530909926ea2b2423189bd1f7a12344c3848312de45b473d91ff145a290c52e8e8b26fa2b1c856909f1bfe4dc4409859b1c7e151c26f8c2309a61374244848b1e8a4ddc82c9373159a42ac8508dfb26de) (ReplayFast.packedGroup 6 0x428c5c091631e8e37a499e916f1cf647fc5168a431aa237f49bd8e23175a47ec11b8ba526814ca6405881926221a745c08a3b1846323c6408e99207a45ac9328b35035a2bf455f8e7f14da204493e8e1b20b24dcc56690b521463d1c14c913d26520f0474e87a71d9a203c56b91c925323d6c68a90a1148e37ec530936f2132458c9ba8ac91eb2427c6ff9371261240dc0e48d2b1bd234a499e934522de2e9473d91ff145a290c8f28d51175a37f411b937b26830d8419c93409a574c4474e8ad7157e204493e8d15148e298484c937515923d6457e8e7f1c3641649b98acd216a428c7ad90a11bf64dbc8b18f471a56375c11b823f046237d45d693a519ea45bc6d78e7b268a47fc93fd27f271d40de40c8afd102249f470d905926e62b347ad90a11bf64dbc68a8a4714c242649ba8ac91eb2427c6ff9371261239fc85a90a31702458c34e87a71d9a40dc75c8de9267a0ce49a2916f174a39ec9a091ff2231369e6d38dd4a68338bc5c0881924ca2ddc9a08b8b1baa4a845c38b7124f63d3c6ec87570c161efc88f5329901620649888b811476308c93281ad102249f45368afd157e3d1c14c8b351d7a0e2c76c8dd71bd24cf48b78e7b23fe28b452191e5175a08dc1b083390792385c07c80d32652261c4d08f0122ca4abc6ea927b23b237643ab8daca2af204c76d8e4910161ff46118b35035a2bf455f8e7f14da204493e8e1b20b24dcc56690b521463d1c23189bd08d6117c233831f06460d4418c834f22ae2eb451d830d1db241445c08d15267a291c8b78a611cf642648ff9375145a2b2452190ab14ba42847458dfb26fa4dbc5639163215a427c6ff93711c464dec6fe8ad71aa1392672488131be2207426f8ef71cc23a9277bcdf1103a1ff440952fda5fa450a724c45f08d6204c6f88e491aaf207426f83e51006208c34b8fc69c93204c6f8881d09be3b6c233880508d6117c7248ea5258a355c77b880b25960d94767936910463dac8f9880ea6d3207476b8fc726d2449a77bc467100a204c6f88e491aae207426f91451fa24b14235845f063e1a5c8818fc71dee208c40791f31ed6047491e4d57903a014486d804f1032193c6ab4e499be220743fe8812a5cb20447f092e49be3414c409829907e237c47248d1f265e0eec8f48ea51026152c405532f9a3e39246f88edb07e20a648298813035a204440584f30a963bfc7528ea71c7e3f14245848909ba134c2cd912d10463a741e08d9104764cbc65d4d1f9c9237c476d83f11d320a648298c8f166a204c6328463137a11ac22f8a3b1a3e377c9cd83bb076e202c8f48e9d1f7a45149628abf10222bfc86e9219101e2b5c73f8d071e4a061c5d68819170247247aa919b1cde320494a92111a2a428c73d916b262237543c687d30fae291c8ff91ab23a231749bb8a61145a331c7488a4326e64cd456693751eb62b248508f591bf6427c9b78dff22c64dc45369169184636249a7539b88d6117c68f8ddf147639246f88edb07e23a6414c9053191e2cd44098c6508c626f40d68abf10222bf44058a6d1cfe3ef42cd927d091a122c244848309be38fc70d898712de308c80792cb20b245b486e921906ca3b3c9b98e7b175a20645c08acd23fe42d470790a3148e298484c9375159242ac8508dfb26de458c9cd8c812302203c98891c9145a290c52e8e8b26fa2b1c8568ef11cde45ac67a8ad71b6133d6408926b1eda3a7475e83c09b6336c491f8f49271e331a778cf4f06720f341e08e9d252a49ac6ea87570f6e3bc29cdc187101d347e7248df11db60fc414c90531026119c402846b08be208c86c88111a3e4c7c1dd83b710163af48f48e9d1d4a4b14407924124320d947cd881906724d1c8f9804f030e484434e93111b723fb47a7926b1b324e6a68fd0531c92208c86c881110263b6c1f88e99207a37c414c8c8f08c626f4233880508d6117c4058d1f190245ac67a85990b2e203c91c8c2309be4b2496292cb0a9a4374920836505a60b2c19383391ed64d1c8f98fdf07823af49d18467100a013c407881108d6117c71488190d3a4c4432791811e9e3fb489085cb21e63d0c9858dd71fb637a47168dd90ab21d5c89d911f1b4618749a74fdf9d3a0e947ef92d2a243206432790e31b2e351c6ea8d89248644844509110a4732b5c4078b351026201491c92c5091a120c4c3896f256933d672488131db637c459a8463137a11ac22f8467228a123424184df130e25bc61192b49a3f061c40750d9853206b47924e499be23b6c1f882991026118c2338e29064a0c7c18c880b1c924d9c7cf854b08863bfc7528ea71c7e122c2448fcd09a64a7487b90d9102232ec2cd8d1f19ea208a724c81310160c646f883f10532119c402846308d6117c7148e49246e4e142cd8811101e3b8c26f8ed725924b14772823b00a235c48f98f9b1a6a3fd416a8e9f04324d3c0f4802d1b1239a47d34ff59f1643e40168ff504313b9676d8813101637c477184df258a38a42318e49246e4e142cd8811101e061c964869708be11ac76b9053063e3b942d0832507e20a6440c864f2622474c9a78d891bda4a543c78e9d0ad6492c7698ff12076348c88e835f090a0b4c16b90e321f2172c05e8f409dc7414c6478edb07e23a642318df1063e0c6440588131c9248dc9c28ee51cde38a42cd8811101e061c640916b15ae)) (q (ReplayFast.packedGroup 6 0xf448b94cb9900a4abc7968b6b066e3dac65c500190263f4471f854f101536067bc880aa5b34b644085353a5b6137c9a98f8aa36746cc4095227a44e206a76dcf59271d455e0ac90249c934b6c97f8ea8a367137c7bd52ef9026153c3f692ef1c7e4a748d94d5792da41144b74da190261f9479e50bf903a3b3c11a8ec30d2620629bec1f121c933be4088cef20fd3a2e70d916d1cf647fc7078a4714c23a449b98acd1cfe3d6c85490a3218e3c047428a4314ba3a3c9ba8ac91eb242946fd936f1d164df456390bf214e37fc9b88b7b22be0cdc19a8327274a3b64827908d217237f49bd8b771b41414e8298183101d3cd67a78f34a643207434b9320a3ef47dc9bd4cef82e6374a8a8d15119de3e72829c46b08be204c82983f11aad414e8298813103a137c724902108be0c2c3fe86970f4a46943278eeea0a7202c8298c8f1d32455c7378edb102639241858c8122d6360441190010532408459a8c6508d6117c1868301060e206434e93110f46405c3d291d31e52492c91283bd0f1e0c9418c9333175a47a46ea8de9228a3a947de8dd90b3e16843e9854b0a9a204457f860b1a0e447c75a85291846362480e4d81a2ae208c3f58812a0033924810881308d6117c0d688111016166c18587eb1f7a122c95d87a50ad21e1c3c6878f1b4d455e14c9157200236044058e4920a60c2c701830d1031380e810869d26221e8c80b87a523a615a41de87d91c05360680087eb102540068ab8edb05323a647249053191e40f4405830b200232048b59265102639241859053263e408459a8463137a11ac22f8467061a0c041838ed910322e046eb8d150d3a4c446f4933d0f46405c3d291df22de15ac7949225077a39ec55f8325175a47a41c791ff1cfe29b48a28ea510222bf4516906b2362152c2a6927d14922b5c6c08a3b1c3629847aa8a4320b242648518d5126e64dd48b08dfd159a2b249bd8f5b1eb22dc4850909f170e37ec6ff936f26e24c245ba8b8b2661400640990011db6414c724829922ae0c2c7e885ad25be3c9456b85af0ffa308c6478e99207a32048b5931f166a118c4de846708d6117c438830d06020c1c76c88191bae4c4455f8cf124d228ec536934099e33924183830d20a60a648ab931f1026118c192834f19e235b49b380f920bd3c968108f25071e0d047e28f0ca5bf1a7477750019026392418587fd22ae0a64810905308c611ac22f8e2920024b6c24584891f9a47a42d990f91c3e0eec1de8f0d061a4b7c1a788190aca13dc71a90f5256634146e08d951fc2369a800c8131db6392418587fd1846414c6478e99207a32048b5829922ae4c7c7a38b3508c626f4233880508d6117c714913d201e152c51d830d06020c1c76c88191bae1a74988933d22de39ec8ff8a2d1486400488a8abf23ca2b5c5369340a3cb204c2a5832314da2eb48f2511585324c7c18383011bae3e6c8108f25071e0d047868ecd1d7244540e38191038a063c0ca82af1f4e3c6c773800f229d40062a587fd18460a6498f8f4710222bfc6838f25064629b45d68abf2001455e4098e49035a204440591570fd6166c7de848b25764aac2b487870f1a1f3490951579026392440581ad1022455c994854b25e63a942cc848b091213741868d90a6534ca48ab8edb20a6323c4098e4910160c2c6408e99207a45ac9328b35035a2bf455f8e7f14da204493e8e1b20b24dcc56690b521463d1c14c902108c626f4233880508d6117c7148a3b061a0c04183881917021a7498887a3202e1e942b583c11ec60e2c76c8f9b1bae34546f4933d148e477c8b78a611cf642648ff9375145a2b2452190ab14ba42847458dfb26fa4dbc5639163215a427c6ff937126122e9471792a909be4b243279145101e2b5c6bb854d0b3235446fe937b16ee2e2c5d08e971d42459c9198b71170e4cc494f8bad26da01bc7388e75212a00646148d63030a05349bc898721ca33dc0f7919d1ba640346f68e7323f148ce405927b24663602954cedb1c920c0418393290532414c8ab880b06160c3440c869d202e0f041c58dd71db24c444388a3b191e320474c903d22d629b40d68abf166a118c4de846b08be119c6118ad726814ca68ab9053191e3b6c4098e4910160c2c6408e99207a45ac5368abf035a3d1c14c8463137a11ac22f8467063e0c8c1a88319069e0d041d48bad2652152c9798ea51d4e3bfc7e8848b25523f167668eb8a653204c185902114760c3476c905110324cf434e916f0f4a39ec76691ff1d7228b47e88a43228a137c61191e4a2af414c6478edb10263924405830b19023a6481e916b14da2afc0d6829920422cd423189bd08d6117c23387fd1846455c994848b0912137426985af10e20c3418083071032364498892b314763f141e08e9d0f4e37044078ad719ea47249a0928a9f8b28ec1c58ed91bae2b5c9a05329a0a6323c76d88131c92202c1858c811d3240f48b591570ffa06b4408902108c626f4233846b08be4ca4279854b227a3f142cc912d0f3e1e1c1869292a653308c647881310160c2c6408e99207a45ac53681ad157e3d1c14c9021166a28ec438830d06020c1c40c931126523f444078ad723924d046eb838b07823a7481b534190322bf4408927d1c3641649b98acd1eb642846fd936f1a2a291c530909926ea2b247ac909f1bfe4dc49848e7f216a) (ReplayFast.packedGroup 6 0xfb46d3934b0b3620440d68fd1101e0fc440e88910a96403c1fa92dd09e213d4402923b23e64084186830706020d6c955930d249a20643c6881b1d9637640378f0b1bea3e648da8dd71fb6435c0b8914a9bbb377c6ee4fb9900e06144075287830a201a964c3e510453efe7df938ea6c74d8c96483f11039423e0f48f88a53f37e495b8b8d17462e7494f908f26da4de494353539c3e3cdc25f929ca6c7201c0c2880e9e03204c26f8f7a9d0b0fc440e4dc79b8e1d5c5cc8baf24e9475623c91d4a26f1ad435f8dd4a4f320342789278a4631a1c9184d399a7244da7cacf9515fd39ee8cd8e7b23fe28b47428a231e0205fc9b14dfd9bfa20727ffd23f24e94c9670f9324a61b4c343d252779baa49dc7ff4d639ac630929bdc80710aa43fa7fccff91f69369e6d3880c9fbb485c7ee4dfd8d8a195490f50e19cf647fa887d10f11324382867c165219d4dc60f790e49bff206457e8d15148e4ddc408927d14c23a449b98acd1eb642846fd936f22da39ec8ff8a2d14862974747937515923d6484f8dff26e24c2473f8f5521462e048b18d511bfa4dec5bb8f61171642cc5d390bd1c5e41847a98e811e02431c4d189a1095a129c9a8537fa6fe3a026eed2a11bba37526b1d3951ac54ac679b92b12539369e9a18807030a203a977c1591bad3e163628f84a0cf0cec19e9066a703290c51690d9a3fe39ec73e89bd2402431a79acf35101542be857936ca0a73c047405343a686119c4029053103601bc2318e2921b2208c14f9381101646cc977881ca703414c40d8e2908ce117c23584632702436441188130fd6345c737829f166a3204402806f175e0c8c913881917021a746d393531f163ee48a28ea51f7a47bc4088aff1a0e3a1c40e8c211a8a3b5c76190bf1f323ed47f081f11bda37547818d9d191e2e648b5880b08d6203c6ab8463137a466c73d91ff1c1e2b5c34e845f1bbe152c8e48a3b145a291c5218a63266a4dd4536919b1cf647fc707854b1476291c9bb91c9145a290c5318e9126e639ac56790b521463d6c8508dfb26de458c63292110f0e2afc9058ac91db6331a908c54b233639ec8ff87eb23a6319490887a30fa61cc42f78c5d23562db466393971e023e5a743c32307e243748108e869b4f4e0440990d910461fac233880520a6206c22f846b06460a7c91388190d3a474c0d6880b10223ef42cd84df1c7e207480790dd25564aec3c785690f0e369a86cc8132702119c4029053103601bc231845f1c52436477493531d4a403c14f8d8107ca0c8c9138f2910321a7490887a32042202c86e8f1325853ba686c88132702119c4029053103601bc2318e291dd20a7c80081ad101620448d98f790a9e207496d848b091247ac87b8e3723820794119901b19b2014487351c188c638a487b881d1022202c2a791eb1036119c402846b08be20648e187351d3a15a43c387a523823b3419183c11d7a49947679047230212bc7a7913aa4cb203c40e881b1f323ed470b8de59fca07c46f24e378f0a0ed48e188192677206c03782971f213ba686c8d17166a204c9c08c8120a6206c23189bd08ce2014235845f1c523ba440e8c2126761a5c26f92c9228a403c6bb8e37191e0a7c1f281ad0646202c5368abf10222bf4913854b0a9a39fc7de859924fa20644078ad7207a386c7aa916b20b2428c9329373159a3d6c8508dfb26de4a3c76791a525ee4aac8f98f6b06c94a3e51d91c91a2a291c530909926ea2b2440292271702206440d806f175e3e647f48fdd1aae466c9cb8e7b1e0247fc742928f26c24abc9038b989c6f43649c08e2908ce117c235846320a63ba440e92c9201e204c26f86970f0a38dc3d49021234a3b3c1da92c09dd3345c59a88131902201440d806f175e26f414b823707d23ba40d68323101629b455f881115fa3e447cc8fb51fd249f473f881917023f740f88e1b0d3a466c82c8e7b26e647fc5668e0f216a428c9ab8f2d1db2348419b8f3f1ed628b496d80f71d5203e407e933d14923ef42a592bd130e29844078ad7207a28ec96a90991aae3d6c521926526ea42846a88ac91bf637f47ac936f26f6427c8b18e6d1bfe2e1c9b8930916ee2e2c99891f10092003c71e4d21a1ee348434e832307d208dc68b8813100a3cb479f8f6b19c6137c964880f210a3ddc09492ab202e3b341e091730792374c8408d131c5a33cc0a68e3c99c7323c79183d307aa338c99f4ee99026206c4028ee923de32fc86e4ee98f0a0fa440d8237052e204c037929d1dd243dc4088e370f52408476683b5075a43744058f991f6a0d9c961930503e23cfc6d09117101e335c7f2812919b6452a86cd38110261fec64087f3191e1fac1f28e99207a45ac93287fd103a414c40d832321b22bf44088467100a0a7c03782371f6a07cc0f8845f08d63e647ee8f91170220647f48c2308c626f4714880b14da45947918ce307a63cb28b2c8190d3a3f745c082371e8e204c96d80f701f203f44c391650e72152c21584f30a1644f49c6911b1fda37146a493571e5a35ec6cb90231e7e203c6f490450a0211fc8cb8506a2cb204493e8abf15fa2cd451d91651e5a37546f7900d15ae3a2a671d27d157e26f48cd8e7b23fe0c8c40e82371e8e0f946118b3510263c8c87b8d5919c63f94666900d24a233648448f0119721ce42a5842b09e6142c9ab8f2d2046))) (q (q (ReplayFast.packedGroup 6 0x410c40c81db1fe644047ce8fad075641c47c84f05901a3df43c287f5103a0a642a78ea710224bc4668875d1d4a3c147d18fa11f1640bc4074fa38a9e3e8c40c826d04ce09d475b8f31100d3e8640684f5100a01bc40d8e2f1c3e3c2440e8ea71b923e8476287231b793c163fa854f1efa20343c2881d1d4e4bc427a880519a2475c41d880723863c148ed8818a5e34bc40ec875d0a9e400c6f0880d0f0a12f487d50038eba400c2a792f119a241ec7c58299053e206c6fe8189100d400e40687851c5243ea704d02b0e463e846dec7ab1b7a1e0a958ce1f1bc14bc64068f7d0f0a1d742a787f51d524bc440792b11f1a3c0440c880700aa475c9bd86991e1e36e439691eca56320342a7875d0f0a1fd47528e3f25e24ac47548cd1103a0a6470490031f154ac640684bb097214fc2bb85749c1338a487d52f18fea153c7be880d1c7e3f447548ea50f0a33443ae881125e238247c68f011032201c8eb92b10f8e3eb471792a700aa3464946907b9c3e378268ccf111a314a9e4038e3f1d4a4a9c3e7880f20f61bbc3c1932b26f5382640687f50a9e1d743c28ea525e22044754881d0532382494e8e1f1bc14bc625d8de09c1338a487d4f7d830e203a8c2cd691022410c6ae85a51cb646142d34cd19c5e33443ae854f0fea20347be87851c124b7427884f5035a20448d98807035e4bc28d9c80d0f0a3e8c40c827520f6475c40e8f1526c63e1440d52f18fea153c7be880d1c7e3f443ae8cd10f0a06b44088e0909ea201427884f71f4620641d692f123663c3c6dc92bf1e2a0ed440e909d1e9e3dcc3d9911f27264cea704c1ad1022203487d91431c124d0c28c906f100d3df60c3880e99a338bc6688807030a203a668c80d19a21e147be87f52386381440c881d053208ec87a4dc9903a372414c90f49c0b06bc7804f7d8a9e1fd442f8ea89f9343a444e8fa4a21f443c40c4d1b8d964be287fd043102136366c690291aba375268ccd1921fd41be83d8f149d2b3b34409900f260a0d3474a8e3ea5df37546cc90289d2b1f2c75c500b846e3c8c8cec3c91e59407e40c930921862e045bb92751716407c5d39350a5cb208c4088e9703824b928d0cf3f1e5a0c648284e9790460e3c0e08cec9d470aa47515187a30e207295bccd301dd3a668f483c2a4b33b3492c87a4a67f4cfc74c503da07a3a62737ce6f1d314b3e5b892ce9a2f1a7440c4e999d320fd468b4df994c24dda81cca2d1c1d337666e9038a0634cf48184cff95fa35446d58b7717062e2c5d390c31032201467f8e211ba649448188f5320c242f48598df9256e3d845d18c13182a3a5c8d082bb233a402c0338013207146868d08e94a4df2954529926f25dd489e40d8323244d47f679b86c5076d3da68cd8f689f0b1ecc7c24cff99fe47f48374d199a32346c7e44d6396e242bc6488b871ce2412c5ce8c271ac53e4e0b38f931efa0eda84ed09d10153df679b8ecb10320c347be4d639ac638128cfc54b1d494e5626f9144a13b378489f8db31e9d4cfe99f8822a18b107c2158805244e206277ed19b22da268c4d080c924593b6652e8f4b24de3b6482952a7a54e38fa751c8231e7e3a8c77e4eff9dfe204a74ace95218a309c84e9395233e3a4a77fc54b1dfd4a7e94f8e049d7f3cdc3628ebf1035358e6b19284a18b43147445167a2ce3a22749ce9326f14dde9bb8e909c37386c82c4ea1a6ee4162707ce0f14913a067078a469a2b34545235031a0623a0274bce971d413a5674a936c9c0338049b74e919d224dca82cd05926e53a3e7479374a13342649ba4e7d9cfa47fa958c6c9256148f691e8822a6d70d0c9b54e8d86963a32676c89119d9406e80d881c9c3b361470e4db59b6a202a986d30d102537f63fd8dfca17f08dc85f534ba696203297cc68d25f14c7e1f2931e9ecf4b747b35005a5ba048a7d4c3250ed53bee74e8efa9f4f3e9c4045347a01e4d1a669ccd31f514b469688822a49b0fd49264e519d3a3942837c819170641bc8024edf8b3638fa72ad1d11ca94c3626a9144a477369c8064fb9971e4c245c151fb8c96209a7ffcf491bb23ffc6634dfd903a1a5c6fe50b1a1623a826fdcdfb26dd39568ea8e54a6ff29b44058d512172341c9bf4da79bd642264b6896f1d064e7e23a8dd49c5f0fcc71752179342485c9cf4e0d8c463c2280ad0151c1a42229b1c80500de46ba964c80d09e643ea717ce2f25920fd49b18813201e0fd46d383f1103a1a5c95d880f23f64d1c96e90faa3f7203c1f8881d030a4b1a717c80f030a201a861d0c31c5e47ec5d24ec3903a1b7c3268ec2a593202c1fa936325923ee440983f50a9e0fc440e84df228a166c40881ad1fa2203c34b83e51122152c2a6900f1b4e20349a587892476381c7ea930d10320c3476f8d7f258e43a46a08d5d2642351476b881b1e6e3b0c11a8dbf1e163af48db91b51b6e21ac8a580a108fa026c822809f1baa07846ce91cf1e3e3ed48788cc51c9e34d483382211fe245dc3c68e4b1afa197c72f8e130cc136de1f883e511220fd47668db7249935fe0c2880e9b6f44948818ec31e6e3b3c7858ebd1fe236dc6bf9158a61b20342cd8811101e369c1f8881d09be1a5c91d8fd51c0e1e240d68fd111220fd47658f0b236a061496390e921a6357440293211dae206c85f8ec310d601bc2fa8f99249a435c8a5523b901a) (ReplayFast.packedGroup 6 0x42bc85d8ba1218247445639089270e431c52e8eb3a0a62912763ce9d1c714bf697e880aa0e740cc72a841b20513ff60d781ad1ffa2042964c80f029e061c40d9279103a0a64406880726860fc440584f30a964b2409f81472392060c71c934b1c0e493c8398325063e0c647639143137a35cc75983bd23d2467c89e87eb0f3e3f442bb8d791ec93ace40d880b101a3e7c223880509e6201c9a18e070a96450c6b99279103a0a641f892c9249e38e43c48abf1cfe2cd49a58a6d19022eb46118987191e06b481a881115fa376493e85590aae3acc7fe85770b0637cc56b8e1b0fd644f44d18dd71eaa2b34411903d25b6466c73d933d229e428c7ad8f4722d6438470790150032428453090531bf642645228ac91aa23d646d5909f27162dec8af92e71c4541ce406880b09e60a641db9073243206b440c88110d3a10ac79a92fb1b8a142a927c80b24f21fec3af8f791c7e450c2bb8811035a493a964ce9d25913d968c290e8a69b20440b9934ca6fb201408f937c9dff36ac9045279901e061493c4f6f90463a5c7b75279a4f2201c26f87f7258a49e440384df101a4d0c77f87850d2e3d948108fe71d5e363496e90fa9b1b47cc4074fe7900e203440593431fcd3bfe93c880709be20349a1830b1dfe363434b8eaf1a1e4b7487d4d0fa3e6203a6c6c78510193bfe403880b24f21fdc0c58efea45743a46ae8d44a46b201c3499234a4f3203c0c287f3101a1e1440e88072686202c93c92db24563a9c8f790fb0fe61e1496e84f5100a345c7e58819061a47cc4074fcb900e1a7487e92bb268e203a93cc80d100e4d0c3c290fb24f2201c7be87f3101a207414c934310160fc47e58d8d258a47a480781671e6238fc98287850f523b346dc8f0f09e213d427b8ec51a1e2014880881b1b92368474c8cd11a0a20648ed82671c3e20ec84e90b69b43403c3f98f31260a0d541a3905f1d72387c6d08f0921064b647794cd1901a3df46c6900f100e202c3f98cd1103a0a649a1927907e23f2c6d981671e6226f44c387851b723b1427a88052202206c8098d1b211245b487091d50f524c149628e3f23d213c46878dc9247e2eb427b91ab09a6137459a8a6d02d6059451d8f0f204232046118e99157e3bcc4078ad7239228b45218a5d270e2b1c860937f1b5634147a288231b423f043e987ad25b23f4c841911e9e8b386c8b690e11d02298484c8acf159242ac7ac90a51bf628b45218a5d270e2b1c86090a727164c245d290b11cd642a48518b7b22be2ddc7668c651e8e3d143ec8eb1241240f494c8f1121164e94710904b211a4a7a8bfc80f1fb645fa6e4d00f1d9a20343c290f51b920d3474a8f091d721f1c31187d3223d45fe6828e5106de45fc13e8d131a1a452c96990fe9b1b203440393430f0a43ec4068f7d101620741f888071f963c3c81084f5100a4b749a18db31b1a206402891f3101d36364068f7d0f0a1fcc4058cd1103a0fc44038fcb1e1e408486e881b1b723b1480992dd268636cc3d48d1b1de6203c8f990db1b19404e3d890129b671e1471c52799016203440393430fe61e14668881d07e20ed47f38eab21f6201496e880f24f24b6c8f78d17239647cc40c869d257549e640688071efa4d0c77981ad1022203c3c290fb25ba202c75588051fce155c93c934b035e0ed41d687f3103a0a6466883f11f963c3c3d48db91b6640847668f4f1a1e4a6c3e392ef201e4c1471f8edf213a3ae488b90191046387c1a682a5223e0aa487a91a90c4634049928dd310d645ca977c80707e2472c86e91f31032206c86d8d1b20264bba880c81d046e01bc82f50f9a1f220ec8804db38f0a3c3c6dc8db31bb146568ca85629f0b26f48274d37901e34dc23f4f1598462074411933f1e8e407a68bc8071d5e014468b4f0180de207414b92db1e013aee08f83211d7541e626a844b0942131a7d3c8070852137487e504f9cfe3d54851919b1cf643847078a431d42298c56690991eb62b248508f591bf6427c9c58b7b22be405452e9387158e430485d8dab16ee2e447b090b3217a41847a99053209e288c0bf896ca20344047d3828f23513c0626a8d59235243da7c6d1a925453f062a3859f1c7d3dd640284f5088e3dd2943d1d123aa40ca901c55524053346668880aa5e315242cb8e3ea3ab201c8ea841d20513df60c3880e9f933f244034cd18fea20343ae8cd11efa1e1497892dd09e213d440292871f823e3440c8f0120f23c543d98f850f8e206c75f806f235e38a48eb912b2646155c7814f01901a4bc427a88050fea3df43c28fc11f1a2064028928709e24b742a78ea91e02201c40791d723664dea7e0cfc10306203a7e0c80d1efa1e143fa881d0532153c753928725e213d44028cd10eba3a9479e880f10463c14770902f1f153b8640e880d09ee387c7d08f09205636e47a74f05a3ae021c047880723864d2440c5287a50e3c1283cc69720f14a1e0c1880e9e0b3c147809287101d3c16408880d25e23df43c28cd10a9e1fd440e8ea705323c147708fc101de0fdc0c4880723863fcc40c4fc1901a1e1440e82991d4e13d440284f10eba387c0378e2f1e12206c7e090f920e2373c7628e091e293f06717881d1d4e062440391c3103208ec7e04ee190223df44068f051dc21e143fa881d0532153c75392f109ea20146688e2923ae20ec403912b2386)) (q (ReplayFast.packedGroup 6 0x2eb440d8e7f216a428c27884f71846323c411933f1e8e49ac1e091cb1d3a405c40c8b810f461ea495e8ed506ca458c8f18ecd047e0cdc56b923f25324e947ac916f1f7d49ae71c8f7d103a201c93c8299101a4d0c96492dd1c5e06b4408880b09ea201490e8f69265a3f5c0d7914509a63f3c6408b35157e29b456b8f159046207493c8299260e0a9496491c9137a15342a38bad103628ec6478f1507a635c46ff5307a60e4b42996d00f100e3f442d5859b1a2e203c8f99021061a206434e901724b24cb41e04f69a43a2eb440d8e39101a49e440584f5100a13dc0d68811035e2cd455f8e2f14da4b749648a3b103a0a644038c8f1d4a3a9c71f8f311e7a13742698fd10b2e26f44078ad7104647247b48c811dda3c541e08e9d1b721ea49358ecd23ea3ab470f82a5055237fc8d48cd29e2b323c99f8afd102249f470d8acd1eb642846fd8e7f216a428c51d91c91a2a298484c8ac91eb2427c9c58b7b22be20744118f47137a201414c8c2319da390c99e916f21c228b45218d511b563c5493a8051197608ec186903323e60a9415782b31fee376c0b2816b1f193da60c3880ea43b206c71c880d24f2202c27884f71c5e06b40d792dd259228ec40e880726863af41d4921d201e151c2a685310a4e472c40c880f15ae47247b48c810d3a49248a2912f1f9e44e42698567137a1e8c95d91e3268e491c1b290291bca0f347c08fef223e368c8f38fd29bcb06bc59a8abf14da202c0d68c8f10460e346ff5249900e49e41d4881d1c724b24717921d201e472c40c92dd035e06b4405880d09ea20142938f690d3a320440791c915ae15342a38ebd10222cd455f8a6d14764d0c64785ab0b32166c8da8fcb1f92345c6ff85670f1247cc4de913b24924aaa7b4c187101d487693c83a91c7206b440881af166a2afc7178a6d10164b2451d881d0532201c6478ea51d4e38fc7988f3d09ba134c2cb91b5137a203c56b8823239248746408dff233b32ec11d919c9bff4cfc57e881124fa386c5668f5b214237ec73f90b521463454530909915923d6484f938b16f6457c40e88231e8e2eb440d8c23130e201c78a8dff1b563a0c9168d511bd6290c90b8f68a43b061c4074e39901a49e440584f5100a38bc40e88071c72206c90e8de506460a641e0933b1d3a48ba6f2c187101d487640d881d035e202c40381ad1022153c79e88231c7e3f447528ea71c5e0ea48db933b1032487439a92591a03206c037880f103a0a6411b90cd1e4638d46808fb51bca3c0271cd279035e202c4068807035a20442a78f3d104638fc7e88f31103a3a9c27a880509e213dc71792dd05321d7c71c8f051d3a4bc41e08f731032014465d82a5055246a487b8e1f1b6a08ec39190f5205649641a48eb89ee73f4434e86510e6a1e0c92c8f72a5e30ea49784f05835e3cc440e8ea71d4a203440584f5100a06b440892dd05323c148e18ee11032334e02890f7900a43dc8728cd303d24d22978c1af101a201c405854f1c7e46dc1d2881d09ea201471c875f035a20444078ea71d4a38bc96e829925e2387c7708db51e0e37cc8de88191c824d9468e52f1835e2034403880b0a9e38fc8db83a5103a13d44028e39035a204479e8823101e3f447988ea71c5e4b7414c92f11032390465d8d1d1fb60f1c8b98cd599aa43da978c80d100e202c2a78ea705323bb40d78e3f236a3af43af81ad10223cf44118fd11d4a134c26e8f3125e213d440284f71c5e4d0c8e191bd0ca21cd42b387891b6a3d3c762878324b210fc89d83390ee2452441382a923aa46a499c4e39830e203a964d279103a20344039343259238e41f892251d8e202a71cd2c924f2207414c880d100e4d0c4058e2f1c723b1c9018323046e0f0475487eb0f3e208c6e890c521fa3cb496d83c91d8137469649279103a0a64717880d100e4d0c4058ec724063aa43f5882306460f0411b84f3035a204481f854b035e4bf42bb913d25b63b041e48f2c9d5349e440e82991c5e20349a1880b1d8e0c8c1e082370a9606b440881af1e7a3aa44118f2307923cb2901c7fb101a201c9a181ad1022480c405854b09e638bc0d792c9103a0a647fe8ea922864bf419287511f6e374480890cb218a1e946e1850aa02320344039343035a2044901880b0a9613cc7fe91430ea2374440e81af220e387c97e8ea91c5e4b2414c8325103a432c11b8781218a40447fc52c9a4f2207414c880d100e4d0c40d92c9201e202c71784f31d8e4bf481a83bd076e47a419292b11f3e112c1aa905f23de077489e88a310460e3c4088577207d40d640d880d10164b2480784f325fa49e440393431c5e29b45d6881d0532308c4c38c8f03ae06b47fe9035166a2afc71c903f10222bf456b8e7f0b0649f428b850d0aee3d544d18e1b227a428c8cd8acd25b6135426e84d31eb626f485090e11bf6383c3d08c8126961fac3c4879f1c66208c99f8a2d20723d1c530909915923d6484f938b16f6457c973823b19763fdc152907319fa49d48068dab218e3acc6a85073a0e6201a973c819170241947b24e0f901a201c9a1880b09e640fc964900f1036075c7638e2f103a0a649274f659c3639ac7aa90a3159a3d6c8508dfb22c6466c870903914c242645648f59213e4e2c5bd8b8f218628b45d6881b130e201c5ba8b8b174e42c49509167170e309c5b88e711b56) (ReplayFast.packedGroup 6 0x32ec02882a9054a46a47709327241e3c2411d8577269a406a907ce1f241e3e2a770c80d09ea20148d48e9d0a9e207414c8fcd1dc23e846828cee9d83201c405854f101e38e48f490caa5db061c4074f7d9fa206ec71f50cb83063a9298acfd1262944d641191bf226938e696e880d101613d471c90cb1efa203c67cd2791c5e0c8c40e82371e5a20140378299101a201c9a18cf90fd6345c41192ed1d8238d46ac83c923520f047af90e526fa342479f80191fc94bb619b8335100a01bc07b80d901fa3d7c9be92ec99f349e47178323103a08dc796880500de06b44088299101a201c9a192db1d8238d467c87eb10464d5c1e883371ab20f2415983d31e0246a41e08e471d3a34bc684912b1fb6335c6884f7d8ff638e2865c80f24f2323c8658c811c721fac81e916b103a208c7a38f7d267e2eb440d880d101613d440281ad102206bc59a8abf1c5e29b496e92c914760a6461188072686261c8e4919b242a4b3c68b90ad04760c348f9900f260244f42cb859915ae3bfc5c190ab1b5635445218a2d21c243644de896d12de037404c901aa15706bc59a81ad15fa2afc536880b102249f470d8acd1a2a298484c8ac9215642846fd8e7f216a428c7ac909f27162dec8af8b8f2186203427a8e2f100e4d0c5bb8f6124ea2e2c859923f23a22e9c95090bd1d8a2e1c8308b711ea62db48778dbb1b82485c89587a70aae378a90bc987100e203474e87890782422490b903119d93bfe0d78b35035a2bf455f8a6d1016204493e8e1b159a4b2451d8d1514c2426456490ab214237ec73f90b521463d6484f938b16f6457c40688072686201468b881d1e8e308c7e4869d1f4e435487e8a2d1a82290c8198d511dfd42b6406880726864b248659279101613d440292cf1a2e466c0d78b35035a2bf455f8a6d102249f470d8acd1476472468a8a6121322b2485590a11bf6323c6408e390fd640f48b5881d10463d1c7be933f175a206c96e8c2310323f2486a8a2d148629749c38ac7215a2b5c93d50d5900e1a744069343130e438486c89bd12da3a0c22580e101be11d477a90e5098e172c86a8d64a59f466c96491c91c72432c3f5882319023df45d6881b101a49e440584f5100a06bc59a8e2f14da06b496e8a3b103a0a6440392db09aa26f48708a2d14864b3c028823b061a32ec80d90f523e60a9415782b319fa021c0b2816b254648a4006813320ab41541069154a59f2bf455f881124fa386c56691c91a2a298484c8ac9215642846fd8a5d270e2b1c856881d191e40f48b588231e8e4cfc4068c2315ae49ee57e8e7f102249f470d8acd216a428c84f938b16f6457c40c930921862e0427b8d51271e36ac91f8b771d8a2e2c93d92cea42b38e43f588231efa203440584f5100a38bc96e881d0532201c9a183a9074a0e2c1c6921519f6390411d91cb1fb63cb498083c507923a347128e1704ce09b406c80db209a33746e94cfba42a38e486587eb104649e41c68ebd259247246408f7d103606b440881af166a2afc536880b25ba28ec40688072686323c40c8fc90d3a43f47d38cfb227a3ce42a38527268e44bc89c902115ae159c6b38dff0f4e26f46cc8e1d1ac933ee40c8807101a4d0c90a90cb0d3a43f420e8fa724f206bc59a81ad15fa2afc536880b102249f470d8acd259228ec8e48d1514c2426456490ab214237ec73f90b521462e048b184f5100a345c71c87eb10460e341c5919b103a3d1c7be8c81191e4cfc5d6881b09ee4b7461189870b5a165c2cc8ad720663d646ff938f137a290c22580e101be48045168cfb21ca39f486c8ec5202a48b46f9933d209148561d48e390fd6208c7be8e2f103a0a6496d919d24f206bc59a81ad157e4b2451d91c9100e13544de8f7d219638e42d985af09a613743f58823071a3af46408c8f15ae2bf4536880b102249f470d8acd1a2a298484c8ac9215642846fd8e7f216a428c8cd90e1145a290c52e9387158e42b484f938b16f6457c81e916b103a208c7a38bad1036308c403880d1aa237fc6d5850d225e48542b39208a337261c403919b1dfa45b48ee8da6a41320649048e2317324be43108e0ca197061c4074f7d8ff638e64069279101613d40d6881124fa2bf40d78b35157e38bc53692dd259228ec40e82991846201c9a18987191e38e47be8323046e432c80792a50a4e421470c881920420c1c640869d0f461e9480b85670f120f0475e8feb225e44ec4078ad7267a16ac2cd8fc910464cfc6cc8f471aca485c7c250cba4f20c8c40e82371e5a20140378299101a201c9a18ea51d4e38fc79e90cd21963b0471a8fd1101e208c15283c9055e0acc780935707a20cdc8d483c11c8e4d8c74e8d2f2256061c8bf4f7d901e38e47be881d100e49e414c880d26864b2496e8e2f035a204440584f5100a48747b4932d1fae3bb40d7914509a6403c9358f8100a20c348f94f818a4e14bc298854d0a8e403c40d84f109ee204496e88071032474c76287b9225e485489c856725764a549a39029223e3e046e5835f203a3b3c8038d9ea23f3b1440c85270a62447c8ec8fd31baa351c2e292f90c32438a935d279035e2cd40d68afd157e29b4405881124fa386c56692c91476472468a8a6121322b2485590a11bf638e47be881d100e0a64406934325ba38bc27a8805243a3da49968fd71dda3f3c4de8c81201e)))) (q (q (q (ReplayFast.packedGroup 6 0x13dc2c5911f1a46372c3e8835f182a3b3c118938f20823e5405b80c1032a433c4124ec58faa1f3488f4e35a01e13d440292dd100e3af48f487eb1a2e451471a91f306460c3440d88190d3a46ee2d087eb0a4e14c42a6854721fa43a46a092ab0f1a1f4c8dd8ec49c6b403c1f883b723963a747e588189c93203c0c192c91476203c8e48d1523362b5c98f881d24f23df41f88c65101a202c27a880509e213dc71c82991846201c6478b351c9238d473792ff09aa47a44de91011a5a0ef4870881b175a29b474e8a2d1d422afc5218e6b159a298c7ad909921522b248518f59214a37ec3f58eed1c7e3cf44088aff1cc6427c52e938b270e2dec563915f218242ec6d5818719021ea46dc916b0fae30547ff52ffa5fe3a9271ac81d07e2201c71a83bd1d3a207497687eb1dda1ea43ec8e3ea5db061c4074e35900e47a43f58ea4a63f203c98f818316694c7e56b92c91476203c8e48d1510164c7c5368ea10a4e29545309099159e3d6c4069279103a3df41f88e39053238d455f8ac91eb242941dd8323175a206c807919b191e40f49768c8122d64cfc4118f4709ea201496e8c23100e4d0c4c38dfb260e345c8f99021061a0d0440c869d1e1a3b3475c81c102fa204493d896d27014c1e4069279103a3df41f88e39053238d41de8abf1d3a0eec191880b263e29b48078ad7101e4bb4640882309ea201496e92c9100e4b6c26a84d30b663bb49838f150f52405c15482a503823b348f991a91d7201340248cc3068a3eba71ac80b263e29b429385310a8e403c4078e3924f2207414c8f7d10460fc440684f5100a4b749648807268647a41c7838d1a2e20448f9886b03060c3455f8b3510323f2434e8e3524764894191823720163a7492f8f2d225644241e283cb0ab23416682904c9c6b3af48358d6722714c7e4078f7d24f2323c9768c81267e38e440e829910464c7c7a383f1101a202c27a880525ba4b2451d8c23100e4d0c4c38e35077634b41de832506463f6c74e881b22562afc7e693151a2e390c6768f4d267a060c98c8b35227a43d407b8f0910224b9481291511a1634240a980d11c8d3c265368ad7101e49f42be85770af22bf478489a3209e112c4de50f59c860c944118805103a4c1c87a82a51a0a46a46778fe50aee00649af4fcd901a49e440e8f7d07e238e414c8e35077a2afc403880b26863a7489583bb06462eb440d880f10464b241928a6d23364724647903d25da32048b5933f09ea201427b8a3b130e4b6c26a8eed260e26f415482a521c246a45168fcd1486387c78491571022160c7a789a324a236e42dc8b34a4a3204493e8afd15ae28ec40791c91a2a3a845668f5b14c642645648f59214a20747a3880d09ea308c6fd927b0476406c928904ea2af208c2c391571d2d38d64078823103a49e47be83f1101a38e414c8807268647a41c7838d262a204471a8e9d074644ac2ac8e0101fe44f48d8906b0af237e4186823b24ba3cb47129109078a38726fcc81d01fe2cd440688071efa208c14c838d1d3a0e8c1c78811268644ac2ac8a6d0aae2afc40783f110321a746fc82371e5a0f141e491091c3b34146ffc86b20993806407818324f2207414c8e391efa208c71a83a31c020fc480588071dda20348f48e9d071e20449a1912b14da155c55f8b35227a46c483585791bf1380640e83f119760c3411d925c9bf32eb440d882324f20e3c57e8ad7259228ec40791c91a2a202c408927d1bf22b347ad90a114c242645648f59213e38041c68e39100e47a48cd8c8f207a4bb4640916b1efa4cfc40e8f47101a308c9a18987103248ec93d8fa71142290c6ff8a2d137a436470e84c70d7a4222805d00b103938d6406880726864b24976880b09ea201471c927923d2345c411838d071e203c8cd91c915ae3df46478c81267e207414c931f1e8e0fc496e8a3b1846261c1db9225064a0c7c5368fdb1e9a060c55f8b35227a46c48358e3501fa48ec18691f302ca389c916826d211d48b657e8d15102249f46fc8a6121322b3c7ad90a11bf62b247ac909f27162dec5c18b8f1cd63d54851915f100a308c916918721b2021c5168a4319fd389e57e8d15102249f46fc8a6121322b3c7ad90a11bf639ac7aa90a315923d6484f938b16f6457c5d6881b130e201c7e4869d1f4e43f46a0903324ea36ac6a88a43145a438486c89bd12da3a0c8068da508ea389a91dc80710321a7491d4e35a592203c96e880d100e4d0c40584f5100a38e48f48d1703062cd455f8823071a20741f882991dda385c71a90f521d20acc15791a924760c3480d91f3256e02640b28ee7001a415291dcad7259228ec40791c91a2a202c4119279071e204493e8a6121322b247ac8afd1bf22b3c7ad90a11bf62eb440d838d1c72201c8f4919b191e40f49768c8122d63df499f881d1e8e20346119343130e206493d8fa7148637fc51689bd21b2369491d52ed830e203a7bec80f1efa202c2a7880d100e207497687ed1d4e38bc27a88051c724b74964927905324d0c76083bd1d3a470c895881900a208ec71a90f52056341480b91f303064c1479e8f3125b241fc408819721f13b06405854f100e4bb43f68e3923d2060c7524f7d830e203a976c7fb10464bb4405854f101a201c40e8ea71c5e13d44028e3925ba49e414c9343101e3df476083bd1fb23a748e1912b1032) (ReplayFast.packedGroup 6 0xc8c6f0914323da206c22385831be6268c999933d202946761d4919ca49f061c4074f7d9efa3204717880d24f2201c9a18e4910164c7c56b880f2592207414c8c23191e493c1de83b7244a3af48f483251a760c7c40d8bad1fb64b140c192ff166a45147bc8fbd1f8215347e8906b18ca204457f8fd5071e39bc8b590651ae24c44776881d01fa03dc5c1830d047620447178c23101a201c9a18abf21f640fc9a587891cc6482c6918cc7218640ac3cd8e251fe246fc6f38d5d1ac23e9486d8f8903d220142238fbaa18728ec8e48d1514da3a847358aff1eaa428c5668f5b214237ec8b18a6121322b247ac909f27162dec5c790c3101a201c9a188111faa341c4c390e91aba39546ef9275174a36ac85890bb22ce43046138ac71ce24e1c8578a5d1742290c5c58e7b16ea26f45b68b6b089603540ff81f922824c4c8a94eed861a2044407881d0532203440393431dda3fcc68e90fd21d2454c04c9347229633946ba5311901a201c9a18fc926221a748e98d2321fa3b4c6a085f90bee17c487d903f104e48c43d287891aba37543eb92432245419651d91c91a2a29b47508e6b1eaa428c6838bad1036466c40688072686261c40c8b811f924c4434e91d31cc6482c87e8ed314c2331c6a08abf21f640fc832909920662b3456487891aba45847ad8f591bbe4b9c85089bd1bf636949c790891486431c73e8a2ca58b203c93c880d100e4d0c724880b263e38bc40e8299249e0ef41db8d3b063e3f6c8f492c510464c0c7bb90cb0a9e389c40c823b1ae246849b583c9078a40ac1368e17230e05dc8264e27a4f22074964880f249e201c40693431c92202c98f8e2f05320ef48f4882303063df46408c8f2196153c99f8547071e4c0c7a39225076e0c94536919b23922b5c51d8c23157e2cd48a2906b1c4d493e7be8e2f101a49e440393431c92202c98f881d053206bc0d6903f269620442aa924f1bea0c646ec83c1236e34f41c58fd71c7e35c44118eed19c1493e93c81af166a06b457e8ad7259228ec40791c91a2a29b47508abf159a3d6c8508dfb1cd63d54851880b102249f4530909915923d6484f938b16f6457c40688071c924d0c81f85570aaa3df487d8789269638bc8cd881d0532308c647924f18ca35dc192831f0646206c5d6923f1e923f047de8f3d0b36377c96d84d509ba134c77689bd21c228b45218d511b5641f473792d5198e407c65d8d711a4644d283ecb7b16ee2e443c48ddf18ca3204611907d10322e0471191d3250e2e2c96a8ed3174a2e8474d90652162358a83ec81d20fa32ea91fd2791aee0c8c40d83a9064a06b4408880d100e202c7249343207e06bc717880f2592207414c8823247e45147528f770aee33b48a08d27088e2014996cf9b265948fe4068f7d10163924403934324f243ec81e92d5103a208c7a38c812592493c647933f1aee0c8c5d6881b035e2cd40d68afd15ae28ec40791c91a2a29b47508abf159a3d6c8508dfb1cd63d54851881124fa298484c8ac91eb2427c9c58b7b22be40fc2ab85550f124d2c717919b0532308c96d84d51dda26f48708a2d148635446d592751c4648fc8e891df0476406c6ec8dd50f4a33f487787291fba2e0c7b24d77900e4b24724880b1efa493c6329279035e2cd40d68afd15ae28ec40791c91a2a29b47508abf159a3d6c8508dfb1cd63d54851881124fa298484c8ac91eb2427c9c58b7b22be20349a1903f0aae155487d8789269638bc98f919b103a0a6461183c11d7a35dc7a48fc11f7a3cf42cd8ddf25b6135426e84d3201e3bb44de91cb21c220645c08a2d2612474c52190c31eda3d3c6a891391b562ddc5c58ba7239a39bc96a8cc71bba12ac9a851cda01e0f34805836510364084955875724621f548e64d77a4f2207414c8e2f101a201c9a18e4910164c7c1e092c91efa493c0d6881124fa40fc2ab90fb0f122bf40d78b35157e3204536880f2336472456b8a3b1846261c6478823207a4cfc7a392d5233a4b148a28ea5239649046bb906b0af220644d1869d21a63abc4028f9b23e60c1c6eb933d209e26f406e900b10362eb477f519d903a3d1c57e8d151d422b347ad90a11bf639ac7aa90a3102249f4530909915923d6484f938b16f6457c61192db09aa402c4de881b175a43845168a431aa236ac8ce8e22a49f06b4408880d268640fc2ac8555035e38bc98f880f103a0a642a78f79249e3ff47538f311c7e3cf440d9143220e3bb47e88823064608dc8668f231f6e1dfc3c08e1f0f4a49646808fb51a063f946e08805221e078c7ed905719a93df60c3880ea63f3a7487d4e49901e060c724900f101e4c7c40e92791efa0fc4406880b09ea201471c92dd25920a6440393431c6a0ef474e8d2d0fd6345c8f98fcb1ddd34b659a8ad7259228ec40791c91a2a202c7248a6d1d42149c52a8a6121322b3c7ad880d24f220747be83f11c720a644039343263e38d41de8abf15923d648528dfb1d3a44ac1dd8323175a206c18c8d2d1fb639ac85490a30a9a151c807919b09e213dc7a48c6509ea201496e8c23191e4b6c26a84d30b5616cc4de90e11dda28b47f18a43268e47cc0c3902900a201340248c81252a3bac3d48db91aba20645c08f8123c6458c91f8ec51cde45ac6638dcb15fe4e3c60a87d10f92447a6e5c81b247e2e0440c8d5d175a29b4298900f101a)) (q (ReplayFast.packedGroup 6 0x290c84c8a5d15924e1c7ac8ac7213e43049c590bb1f7236ac5bb8f61216642f48308f5320a6431c7089171267a3a8a6c3c38f25d20ef2831d06313413e9625b8fa521fa361c6c78d9ea0bb0c2c965526da4da41728fbd38723ee407a911c51b24453ee65bd8fb89efb3df44094d8b9b16364c8744f7d9c5e0614407523586320e2c1e04e2f9c5e48d40c1880ea46b203c91a8f7d100e1a5c3fe84df101a4d0c93c919f1d7a405c18683011032434c7658805077a0f040d68319228a3a9499688109d7b20344038f7d26864b1c8cf90db246a137c34b90e91a821ff493c8ebd064a0c8c18f880b103645147528fd11ad2151c2a693471ef64b7477d90fb207e20443c481ad077a339c79b8299245633b275ed235101a201c7be9343258e1ff426f92791d4a4d1c77d83bf10ca0f028cfcf7d100e1ff426f919f101548d64078183101e20344038f7d26864b1c91a90db1d7a137c34b90e91a821ff440591451d4a3f4483591b1201e15349a592a5064a0c8c18f881b236a206418691f325ba43ec70387891aba3dec408838f10463f1c76b8d711a463fc46cc878d226e3b4c8fd87009ef73a9480791f325ba381c8a2880b1ef63ef42bb9141088e10fc40288270c9648f28dad279100e3df426f880d10163dec952832310360c7c1929343101e1a5c91a87fd1d4a15348079145236a46c4835939519022cd496390db1d7a43a4647925b236e0e3c4118e6f1f7a45ac57f91bb23e6419496e90fb1c0e4c443c48d5d1ae23f1a8ddc80709be1a5c87487fd20424aac8dd92310fae381c3808d5d226d419640386971046474c406880b10364d0c7ba934b18ca2b5c40790db21d235048f992dd023a43ec70390651da61e246ae8c21104e3b5c38091371bda48c43c791a90be63fc47188d8306be444c16b9352a36f203440588071efa137c7bd92a50646206c9a18f7524b646dc91a880f063e3f6c34b87fd1d4a403c8a28fd1258e436c87488111f7a48f41808f9b269e4cca91ec82323e64b747b5811d21f6381c1af923d0f1235741658ef922514a96403880f1efa137c4058f7b0ffa3a94952881910d64902952d00f101a201c7be9343258e48d486d8ebd09be1a5c87487fd061a4a9490c91f31036486c8818efb23fa1afc6c981ad233549067be87fd100e137c4068ea50d2e4d0c93c8ecb248206b479483b71ece3f2a920cf7d100e1a5c26f880d21a620143fe8ecb2686203c4058f7b236e3a942a6900f228a46d48d8906b1fa24b1c86d8ebd21d235044088fbd104649047cd8fcb268e1e248108307255649646eb8d99269e206c0378d9b24ce44ec2ac914b21ae023c9b852679ab6368c6ea87010956499a6cdc81b1022203c6cf913b1aba15646ea914b1b36435c85f8f98a69f203440393431efa137c34b90e90ffa202c75292c7101e4d1c9558d991022451481092591f961e247de882321a620142a691b523623f4486d8ebd1a82193c8cd934f243e368c15a8d4d066a0cdc89d85771aba15646ea8d6b229610fc04d90d7013e4324773808f003a38f28cdc811226e367c2ab913ba276149c81f5395830e203a8dbc7fd236e4e5291acf7d0ffa2034403869709be4d0c91a8819258e107c40290e92336457486583a7244e202c2a592e125fa170c21f8d7920d646d483b8ec71c922042763c64b071e208c36f91030e0203fc9a98e07235235746f691369c9315dc81f50cba4f220348658f7d0ffa201c34b84df1c924d0c4058ec71f25466e7be87fd100e137c8cf880a9c9306bc8cf880aa197201c7be84df0ffa154c865880e9efb3df47178a6d101a49e440393431c92202c98f880f23364b248e48ad71476207414c8c23191e493c1de922523d2206c5d687fb0fd6208c7a3838f030e320499f91430a8e15342db8b351cab2bf468a8ea1102249f45309099159e3d6c8508dfb1cd63d546fb8807130e2afc87d903f15921e7c3c485571eb243a484f8e5527162dec8af9274a28749e440688072686392498f8e2f103a0a6492783bd1efa203c8f483b70fd6208c1c78811064a060c8a1903ea49f3df49648a3b101e472468a8a6d1d4239ac717880d24f2201c9a18e4910164c7c8cd8ad7103a0a646118987191e06bc0d68abf21f640fc59a881115fa2b342ab927d1eaa3d6c53090a3214242646fd8ac91eb2427c9c58b7b22be493c64087fb0fd64d2c3cf8789267e208c81e8f4722d64674874931507823cbc191881b175a450c2a3854d1caa49d693a8dab1aa2290c51690e121b226f474190891dea41e28a1d13d0aee450a98ad2c9101a202c7248807268649e487d8f7d249e1e7c40e829914762b5c40791c923364c7c71781ad157e40fc0d78b35269632043f58c8f0ff64cfc81e916b233a3abc87488231e8e1e2457e8d1514da3a845668f5b214237ec7358f552146204493e8a6121322b247ac909f27162dec8af855918460ea41c5838d262a403c2a3854d2396490440c8b8121a620147cd8cf910362eb472a90d524fd4c56407881d227a4c542bb910725fa387c40d823720163cb47da83c9078a44246818dfea33b20743f588231e8e1e243fd8afd1a2a29b47508acd1eb642846fd8e6b1eaa428c408927d14c242645648f59213e4e2c5bd915f0aae308c26a85b3137a43845168a431aa236ac5bb8b911ec242cc85e90611ea6414c8ce83c11e5e) (ReplayFast.packedGroup 6 0x37a67e888191f92357440687891d3a323c6408d251bd238bc411903d267e461496a91331f4d367e6cc92ab25a31fac9684d4ba4aa352c4038e2f137620244c38f7d0a9628ec2a78c65201e0fd46cf8de91a4a349c1f883f307da0f9440e8c21166a3a144118e6f0d2e4b1c8e3930d21d23b4486d8d41101e2b5c4088aff025205c4937880d157e4d2c7a4924d23e64b7408e8ce921f640fc53688051cce1e2496a8d5d088a10846638e5b1f66413c2b089a12326462424f8e5d1cae442a926c3f520424aec92692310f124e7c8a54d9f87ea49546a58807239638bc4048f7d0a8e0c8c1f883f307da0f9440e91451d0a208c34b92c7261a16848748d411b3e387c2228f7f100a3b0c36f8819224a3cdc7c74d9f9022203c7be8807101a49542a5881d0d2e3abc717880910463b4487492c72396153c1918d4b201e44147d98f370d86356c6cf92771f0637b4918847d1b2e3a7481085f523e60d8c40c92dd1faa21ac8a58d331ca60dfc8bc917b22fa34fc75d81e3198a3ed48cc8ccf22b534fe6eb8d3f1fd240128ccd1991e3949564038e2f1012118c40652b9a57249548284d4b9c5e202422591cb100e3df44068463259a488431986311a9620728e5ce2f1012201c7be881b23961b1c40e880d08c63e1c7d29091258640ac4078f751dde4d1a848c80d1c5e2024403846325ba40fc40d8f7d1f0e153c8e586c7103a0fc40a2844b201e42448a085831022410c6af8ef51b16353c6b991950a8e15349618d4b0d0e40ac672861d21d2396c6a18d671b2e158441391912246373429151cb9c5e202440d844b100e4b3440651959c5e202440d844b100e465436392cd1019465671788091036112c403881d101a4b3431586271a97152c4068e2f10123df440384631f0e112c9668fa521b6403c9618de9205620147ba84f50832206481f910b061a357c6a591410b062044407817123e6396c6749194a057152c4068e2f10123df440384631f0e112c9668fa521b6403c08e902b0d0e43a44078d99030e47cc81092ab0f4e1fac74e92d0a0572024403880d08c63e1c7d286cd0896494c7e48819061a4d1c40752c3901a153c7178f7d1012201c23183f10a963e1c22592cd1f4a436c366900f2586494c77a90e91f92357c8158819207e0c348e592dd1a724cca961d2c3104638bc404880708c63df4343878f21d2203c23e818310d63f3a961c54f201e4b0c8d04fcf901e38bc404880708c6153c2a5900f0fd64c349558fcf10224b2c1af91f31fa24ccc96e8d331faa452a961c307063e4b0a831d06313453df62da8f7d101240bc4074e8590263f441fa8813228a136474252e3852a4b8c43b83c09d43153c965516b8fde4b46411880f23922b5c1fa92d1030a21ac0c38183100e261c4068abf1902204c59a8e7f0fe61fac3fe87fb1c5e323c99f881d184620244dd8f47205e118c8b5900f029605040b2816b227a28ec4058a6d1a2a4d2c7648ea1159a3d6c85490a326023ac41db83c1071e4a0c40890a1240249f48838dfb1cf6413c5308a43274a42646a88ac91b563d6484f938b16f63ee45bb915f1ec242cc85e90611ea6414c863896d013625ba980c80b2602403c4048325063e495c906913f1f662014911857f10220e3c74b931b02e2453c15782b323c245328b5c80f030a201c4068183102638bc4048463205e0fd496887fd103a1fec7a387f3191e061c64087eb207a45ac611933f166a261c43591c915ae437440d8bad1f0e361c7d88325063e495c98783b30752202c53692cd14764d2c35e86cd1f4a422486d916d23e64b746f08e07228243ec2a3854d1abe160c911879f1caa3bd487481c11ede05d46f6847d229a3e9c8a58fc31ae209b47224fb1900e38bc404846306ca472c40c869d1f624a44757910d1009361e403880d1c5e202423190dd10363e1c6c383b71d92202a6c3c807101a38bc4048463064a495c987880b259a361c7d2881121b647cc96e8e070b06450292bc32324ad46568ca8e569ed73dac08e8ced06c9441e405880d101213d42228e07220e160c7d94e65854a3992968c80f25a2060c40951339012375435c9132a5d320248d192e924694b461fa880f060e1fcc3f587fd0ff6323c81e881d06160c341808871190245ac99f92d1030a3e9e55f881d101a20647a38c23101e2b5c40389871c5e1a7440489bb252213542318fb11f923e9c87e8a3b1a824cf40c18b3524da458c19192e307824a0c1c788112402202c93e8a6d209d458e4078183166a2afc8e48d15137645bc8708a2d1486298c9bb8acd1cfe2b5c7ad90a921462034404846309aa2e0440c881b175a3e1c6ad8d6722c60c944058a6d0896369484c910515921b3477a8f592112498c8528e1122c237ec8298ed9270e2b1c86090a721724e2c6605163966a2afc68a916f21c228b45218a6326ee2b3473f8f5b2152428c5c083b707824a0c1c790a1102237ec9009163202a414c7a58e8f15923d6484f938b23ee41a4827903314de151c2cb913ca4db3b2440552d19e7e375c8d0923507160b1496851f794aa294c93e852114de47da986c59b261934e669c815099db0ea46765223a44649b2740ce2f1376261c8b690e11d023a845668f5b15fe42846fd88111cfe42a485188231e8e20244039021061a04f418087a710322e04511926f1d9a4a448b18a2d14c2))) (q (q (ReplayFast.packedGroup 5 0x158c82791971e66418c6c28d36a0eb2024343869d20ea206492b8e769e4f201c6a58e2f10121354705913d1fa24bfc4118f791e62203423190fb09e244ac790881d1d923df4874880f10d63c9c40d8f87089615e440891851e5635e489f4f27a5a21fcc40e8323046e3c9c79693170776204480583c9078a156468291089c17060c4074f219c5e20246a58f210306203a752c183101d3df67be8ea5100d3df60c2880e9d4b0fc41fa8d4b103a137c1f98ea49a97352c0c2880e9a97201c6a58f7d0d2e1a74705881c9efb20347178809100e3df42a5900f08c63abc874880f1d9e206c2258f87220a356c77a8d9921124b4474e8efb23e6408418587a6a113152c51d880f2392345471789bb130e2024767881b1efa201c231844b220a1b3435e908922da43845168a4314c64ddc7358d4b0a9e488440e823b10323dd48748f871ab63bd46cb8b6d1b4630545c0847d1b32151c87e8d410a9a359c81991a318462eb456b8eaf201e4aac8f992dd1df6047c08e8abf21f629b456690991eb62b248548f59214a37dc8b08f6b207e39bc2a58a3b239234545319377157e2b347ad909915923d64852854f1c2a38bc404880708c631940c392d503064d2c6638b35261a37ec57f938ea07f403c2a7854b1efa203c7178809100e118c910881d1a9608ec40c8f7523e63bec7b592dd207e047c1f892e91eee361c7ed8f9b03aa0dd498690ff22953dae1f888231eee3dac6c34ecf9c5e202440384631efa43a46a58237103a3b3c35c86c30ffa42fc6c592531baa14bc6ae903e9d9f20747178809100e118c6a58ecf1efa4b34875852f263e45aa975c80908964baa8d1cd4b1d9e38bc4048f7d2346206c11b881d0fee49ca6a5cd4b24aa201c8e58e2f10123df42a5854f201e20344078d252572208c3f58f711d5643ec40292dd25753dc6807854f2396352c4078d252572208c3f5880724aa4d2c4068e2f1efa3a743c2878906463dc482e8d311d42206481083071f921a748e992311bae3fac9298df5078214bc6ec8f371d9240fc2ad8d44a577345c29791f3220a3ecc18692bb1f4a227440c4d25a01e153c2a58f7d1c5e472c40392551a96349455f880d137620244c38a3b06463dc482e8ea1103232048108fc90d3a3c3c8698c8f267a060c59a8d9f21f644ac95e8eeb0f4e14bc29387fd10464cfc7668d991f6629b452a8ad7103a308c9298f471bd63a04900858915fa413a740c8230a96060c59a8a3b10223a040e08e652019367e807854f1efa38bc403880d06463dc440c869d030640847878fc91012151c74e87891b3e494c297903f1aba375496891451bd24c3476892e31021) (ReplayFast.packedGroup 3 0x39fc26a89bb130e3df46a58e3b1d5643ec8958a3b100a13c468b8e0b166a3cc497f913d1ef21fcc4118fd1191e3d1c83a90e921fa3c9c6a08d5d101e2b5c96891c9030e0ebc68a8c81267e35a47d992810af23d5440891852146410c6a98d551af2396c5368a55227e158470d8a61231a46248c58acd213210bc72c8f5b1592421c8508f5922de37ec84f90e1271628b45bd8a4322be29749c38ac7218242ec6d58dc723c637647d487a70f264baa6b4c80f030e2b5c6b48d5d1e8e2cd440684f1100a2afc4dd88091c3e112c295881b14aa29b411b8f2d1f6a3e640f88e511e7e460c99e81b30362410c2be8e5b15fe)) (q (ReplayFast.packedGroup 1 0x3c844094ea590163a940c2880e9e43060c4074ea59d4a3c8474e8e2f1012201c6a592d11e613c86403880d1e4220747648c231c5e2024231934b157e) (ReplayFast.packedGroup 0 0x1d4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000000000114000000000000020020000000000000210120000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000114000000000000020020000000000000210120000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000000000000114000000000000020020000000000000210120000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [41, 44, 52, 57, 113, 125, 182, 184, 188, 249] 0x200000000000000114000000000000020020000000000000210120000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
