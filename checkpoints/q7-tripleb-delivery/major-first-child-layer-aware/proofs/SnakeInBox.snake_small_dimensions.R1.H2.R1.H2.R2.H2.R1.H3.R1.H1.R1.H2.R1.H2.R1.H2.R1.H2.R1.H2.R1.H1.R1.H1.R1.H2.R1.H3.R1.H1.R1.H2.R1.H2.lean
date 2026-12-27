import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xea1541a815)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x105603262)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd2d9e33a)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x139e6c280)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb355f2bc)) (leaf 0x19623445883)) (.fork (.fork (leaf 0xd212423809) (leaf 0x1388c0)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xeadce252)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1546a128e)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023fc4087f)) (leaf 0x106a0b)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x110e1a268)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xdfdb836e)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x145e84506)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc3d802fe)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12ce52278)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12e8ac)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x164ec2582)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 24 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(conC h 2 (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 27 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 13 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 42 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xde1ac1782b)) (.fork (leaf 0xea1cc32835) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x10ae0e41a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x12581a)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13f677282)) (leaf 0x1ea3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbc5712e0)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x125643274)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf25dd256)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x15deb4566)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3cc5a8b3)) (leaf 0x20220438861)) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x13683c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x128820)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14c691520)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xcb58f240)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xe214426811) (leaf 0x13466127c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xffdf825e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14f86e)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 25 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 3 4 (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 18 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 64 [56, 48, 128] (by decide))⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 7 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 22 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14227c1081f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x108e0a264)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd65a5348)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13be704de)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11b806)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x12163b272)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xee5d53a8)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1498e2)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec4f89b)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0xca13422843) (leaf 0x113e2026a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xe2dbe24e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14968b288)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc758730c)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xc214427849) (leaf 0x13165b27a)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xfcdf23e2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x168eca592)) (leaf 0x7506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 25 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 10 7 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 32 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 28 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 14 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 36 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 21 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xea1942a845)) (.fork (leaf 0xea1942a835) (leaf 0x2b3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10de14426)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xdcdb2362)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc05792f0)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x128e4a276)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12d82a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1616bb296)) (leaf 0x2023fc7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728e3)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xce12423843) (leaf 0x13783e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xe75c738c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14fe9828c)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xcf597242)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x101153) (leaf 0x13766727e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x102dfe260)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1736df2a0)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 26 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 4 5 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 50 5 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 15 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 45 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xba16c0e81b)) (.fork (leaf 0x1021c436831) (leaf 0x1538f6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x106e06262)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd4da2246)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13ae6e4da)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb5563234)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xb214424809) (leaf 0x11f637270)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xecdd2254)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x156ea6290)) (leaf 0x1f23d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3544e895)) (leaf 0x1021e434859)) (.fork (.fork (leaf 0xa611c21803) (leaf 0x111e1c268)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe0dba372)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1448d8)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x11f88e)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12f65727a)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xfbdf025c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x165ec4586)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 24 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 10 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 1 4 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 31 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 17 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 60 [64, 52, 44] (by decide))⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 27 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 13 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 36 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1722dc1c837)) (.fork (leaf 0xf21d432835) (leaf 0x1578fe))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10ce12422)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xdbdb035e)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x14167b4f4)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x11d80a)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x126e46274)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf45e1258)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x15eeb656a)) (leaf 0x1ee39c6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3946a8c5)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x105145) (leaf 0x11762744c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xe65c5388)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x14d693524)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xcd593242)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13f8ce)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1308b0)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1706d929e)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 26 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 19 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 29 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(prev h 15 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xea1941a825)) (.fork (leaf 0x1e61dc39833) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x109e0c416)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd85a9248)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13de74282)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb956b236)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12363f272)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf05d9256)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x15b6af292)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1622bc568ab)) (leaf 0x2022043f841)) (.fork (.fork (leaf 0xca15424845) (leaf 0x114e2226a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe3dc024e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x14585a)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x120890)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13365f27c)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xfedf625e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x14e8ec)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 25 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 40 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 18 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 64 [63, 32, 128] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 28 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 37 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 22 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xf61cc35863)) (.fork (leaf 0x108175) (leaf 0x2bb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1348b8)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xdedb624c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x144e82286)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11e88c)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13c848)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xf85e925a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1626bd578)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xb155b2b4)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11b62f26e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1298a2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1478de)) (leaf 0x1e638c698b3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xd159b244)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13866927e)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x103e00260)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x176ee65ca)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 20 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 30 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 9 4 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 23 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13e25c0f817)) (.fork (leaf 0x108a0f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x105e04406)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x123896)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a66d4d8)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb4561234)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0xb212422809) (leaf 0x11e635270)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12a824)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1488e0)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3345688d)) (leaf 0x1021e43b859)) (.fork (.fork (leaf 0xa611421803) (leaf 0x11161b268)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xe05b9370)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x146685508)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xc4d82302)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12de54278)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xfb5ef25c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1656c3584)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 24 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 39 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 1 2 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 31 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 60 [59, 64, 44] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 27 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 5 7 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 35 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea1d439835) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x10c611266)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xdb5af24a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1428d4)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbd5732e4)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x125e44274)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12c8a8)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15e6b5568)) (leaf 0x1ee3cc6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba354668c5)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x116e2626c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe5dc4250)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14ce92522)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x121812)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x134e6227c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1005f93f0)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x16f6d729e)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 26 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 12 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 3 6 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 29 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xda19416825)) (.fork (leaf 0x1e61dc39863) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10960b414)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x124898)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1418d2)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb8569236)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12263d272)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x12b826)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x15a6ad292)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3945a8a5)) (leaf 0x1021f43d86d)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11462126a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xe35bf24e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x149e8c288)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc8589310)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e8cc)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12f8ae)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1696cb594)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 25 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 2 3 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 32 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 62 [61, 64, 54] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 28 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 6 7 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 52 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xf61cc2d853)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x2b7))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10e615428)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdd5b3364)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x142e7e4fa)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xc157b2f4)) (leaf 0x13625449883)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x129e4c276)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf75e725a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x161ebc576)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3cc738e3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11a62d26e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xe7dc838e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x150e9a28c)) (leaf 0x1ea3cc698b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x122894)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xb215429845) (leaf 0x137e6827e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1035ff260)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x151872)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 26 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 20 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 30 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 23 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x132834)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd5da4246)) (leaf 0x1be2844f89b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13b66f4dc)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb6565234)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xd216424809) (leaf 0x139842)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xeddd4254)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x157ea8290)) (leaf 0x1fa3d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c4f897)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13583a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12789e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x148e8a288)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xc6d8623e)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13065927a)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xfc5f13e0)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1686c929a)) (leaf 0x6d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 10 6 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 1 6 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(inc h 17 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 6 4 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xba15426845)) (.fork (leaf 0xfa1d432835) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x10d613424)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xdc5b1360)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x141e7c4f6)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbf57723a)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13b8c6)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf55e3258)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14b8e6)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3cc6a8d3)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x10c145) (leaf 0x11862926c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xe6dc638a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1468dc)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xce595242)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x136e6627e)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1025fd260)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x10616d) (leaf 0x1508f0)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 26 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 4 3 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 19 6 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 29 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 15 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 23 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xee19c1b827)) (.fork (leaf 0x1e61cc31833) (leaf 0x185703604))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x10a60d418)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xd95ab248)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13e675282)) (leaf 0x1ca38c52865)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xba56d236)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a8c4)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf15db256)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15d6b3294)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec578ab)) (leaf 0x2022043c861)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11562326a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xe45c124e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x14be9028a)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xca58d240)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x133e6027c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xff5f725e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x16c6d129c)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 2 7 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 18 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 64 [60, 48, 128] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 28 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 14 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 7 4 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 53 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x2023e440879)) (.fork (leaf 0xee1cc33837) (leaf 0x2bf))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x110619268)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xdf5b736c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x145683504)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0xc357f23c)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12be50278)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xf95eb25a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x14c8e8)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb255d2b8)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xa212423809) (leaf 0x11c63126e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xe9dcc252)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x15369f28e)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd1d9c336)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x140850)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x131832)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1776e75cc)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 27 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 5 4 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 30 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x7e0dc0f817)) (.fork (leaf 0xde19c2782f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x105e04262)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x123816)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13a66d280)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x11a804)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xa212422809) (leaf 0x11de34270)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xeb5cf252)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x148860)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba3344e88d)) (leaf 0x1021e43b869)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x110e1a432)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe05b924c)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x146685286)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xc4581300)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12d653278)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xfadee25c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1656c3298)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 24 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 39 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 31 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 60 [59, 64, 52] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 27 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 13 6 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 42 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(prev h 5 6 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 35 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622b41882d)) (.fork (leaf 0xea1cc2a835) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1338b6)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12589a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x142854)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xbcd722e2)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x125643484)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12c828)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15e6b5294)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3cc5b8b3)) (leaf 0x20220438841)) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1368bc)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1288a0)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14ce9228a)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xcbd9031e)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1346614c0)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xffdf83ee)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14f8ee)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 3 5 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 64 [56, 32, 128] (by decide))⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(prev h 7 7 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x7a0d416825)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x10960b264)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x124818)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x141852)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb7d68236)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x121e3c272)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xeedd63aa)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x159eac292)) (leaf 0x1ea3cc72875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da394568a5)) (leaf 0x102a03)) (.fork (.fork (leaf 0xca15422843) (leaf 0x113e2043e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe2dbe37a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14968b514)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc7d8830e)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xe214427849) (leaf 0x13e84c)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12f82e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1696cb29a)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 25 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 32 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 17 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(conC h 0 (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 28 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 14 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xde19c27847)) (.fork (leaf 0x1ea1d432835) (leaf 0x2b5))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10e615266)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xdd5b324a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x142e7e284)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc0d7a2f2)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12964b276)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12d8aa)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x161ebc296)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc728e3)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1378be)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xe7dc8250)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x15069928c)) (leaf 0x1ee3d4798b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x122814)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1376674cc)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x102dfe3fa)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x173ee02a0)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 26 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 4 6 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 50 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 23 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1021c434851) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x107607262)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xd55a3246)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13b66f280)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb5d64234)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0xd214424809) (leaf 0x11fe38270)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xed5d3254)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1576a7290)) (leaf 0x1fa3d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3545a895)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x111e1c436)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12781e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x148689288)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xc658523e)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12fe5827a)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xfbdf03de)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x14d8ea)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 24 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 10 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 1 5 (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 31 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 17 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 27 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 6 3 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x20230440841)) (.fork (leaf 0xf21d42a835) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10d613266)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xdc5b124a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x141e7c284)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x11d88a)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13b846)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf4de2258)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14b866)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c6a8d3)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x107145) (leaf 0x117e2826c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0xe6dc6250)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xd619431823) (leaf 0x14685c)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcdd94242)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13666527e)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x101dfc260)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x150870)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 26 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 12 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 19 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 29 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 38 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 23 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e61ec39853) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10a60d264)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd8daa248)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13de744e6)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb9d6c236)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x13a844)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xf0dda256)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14a864)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec568ab)) (leaf 0x2022043e841)) (.fork (.fork (leaf 0xca15426845) (leaf 0x114e22442)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe3dc037e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1458da)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc9d8c240)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe214427811) (leaf 0x13365f4bc)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfedf63ea)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x16bed029c)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 25 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 40 4 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 2 6 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 18 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 64 [62, 32, 128] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 28 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 14 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 7 3 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 22 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 53 5 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x2023c440871)) (.fork (leaf 0xf21dc33837) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x10fe18268)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xdf5b724c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x145683286)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc2d7e23c)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13c8c8)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf8dea25a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14c868)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb1d5c2b6)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11be3026e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xe95cb252)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x152e9e28e)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd1d9c244)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1386694d0)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x103e003fe)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1776e72a2)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 30 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 23 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x4207c0e81b)) (.fork (leaf 0x1021c436869) (leaf 0x153876))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x106605262)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd45a1246)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13ae6e280)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xb4d62234)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0xd212422809) (leaf 0x11ee36270)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12a8a4)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1566a5290)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2bc4f88f)) (leaf 0x1021e43a869)) (.fork (.fork (leaf 0xc611421803) (leaf 0x11161b434)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe0dba24c)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x144858)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x11f80e)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13d84a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xfb5ef3dc)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x165ec4298)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 24 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 1 3 (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 31 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 47 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 60 [58, 64, 52] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 27 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 13 7 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x720dc1a833)) (.fork (leaf 0xf21d432855) (leaf 0x15787e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10ce12266)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xdbdb024a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x14167b284)) (leaf 0x1ea39452865)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbdd742e6)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x126645274)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf3de0258)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x15eeb6294)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da394668c5)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x102145) (leaf 0x11762726c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xe65c5250)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xce19431823) (leaf 0x14d69328a)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x121892)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xb615429813) (leaf 0x134e624c2)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x130830)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x16fed829e)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 26 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 19 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 29 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 15 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15a29416825)) (.fork (leaf 0x1e61dc39853) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x109e0c264)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xd7da8248)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13d673282)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xb8d6a236)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xda17426845) (leaf 0x122e3e272)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x12b8a6)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x15aeae292)) (leaf 0x1fa3d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de39c578a7)) (leaf 0x1021fc3b85f)) (.fork (.fork (leaf 0xca13424845) (leaf 0x114621440)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xe35bf37c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x149e8c516)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x120810)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xc214427811) (leaf 0x132e5e27c)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xfe5f525e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14e86c)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 25 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 40 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 2 4 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 63 [64, 59, 47] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 28 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 37 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 22 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x20238440861)) (.fork (leaf 0x102175) (leaf 0x2b9))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x134838)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12689c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x143856)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11e80c)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12a64d276)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xf7de825a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1626bd296)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb0d5a2b2)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11ae2e26e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x129822)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14785e)) (leaf 0x1ee3cc718b3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd0d9a244)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x137e684ce)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1035ff3fc)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x176ee62a2)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 34 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 20 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 0 2 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 30 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 121 [123, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 9 3 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 23 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1422741081d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x154878))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1328b4)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd5da4346)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13be70280)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xb6d66234)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xda14426845) (leaf 0x1398c2)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xee5d5254)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x149862)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec4e89b)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11361f26a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe25bd24e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x148e8a512)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xc758723e)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x130e5a27a)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xfcdf225c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x168eca29a)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 10 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 1 7 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 28 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 14 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 6 5 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 36 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 21 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xda19426845)) (.fork (leaf 0xfa1d42a835) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x10de14266)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xdcdb224a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x14267d284)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xbfd782ee)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x128649276)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf5de4258)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x160eba296)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee3cc6b8d3)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x118e2a26c)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xe75c7250)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14f69728c)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xced96242)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x136e664ca)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1025fd3f8)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x10a16d) (leaf 0x172ede2a0)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 26 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 19 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 50 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 15 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 45 4 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 38 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 23 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x620bc1682b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15687c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x10ae0e264)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd9dac248)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13ee76282)) (leaf 0x1ea3b4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xbbd702de)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x124e42274)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf1ddc256)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15deb4294)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a8b3)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x115623444)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe45c1380)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x14c69128a)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xcad8e240)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x133e604be)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xff5f73ec)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x16ced229c)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 25 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 11 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 3 3 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 33 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 18 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 28 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 53 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x63e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x110619430)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xdfdb824c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x145e84286)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xc357f2fc)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12c651278)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12e82c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x164ec2298)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb2d5e2ba)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xb212423809) (leaf 0x138840)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xea5cd252)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x153ea028e)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd259d338)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1408d0)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1318b2)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x152874)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(finish h)⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 27 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(prev h 5 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbac1768d409bbb37743618de98dc2351a6f3c5610e2615226f2c7c10b72215c2d94de381f603f46a24de18d461a9c6a14ddf840e20741014ddd8f961afc69686c29bb70b9c1718d409bb30d246ebc07701a5375616382cd1a89374e6178c3e9b17362c54c4dd19b162a5a6e7cd8b152937366c58a929b97362c5484d879b0e26ba6e4cd871359371e6c389aa9b8b361c4d44dc39b0e269a6b4cd69134137066b4899e9b7f35a44ce4dbd9ad2266a6ddcd69133135b66b689829b7335b44c04db79ada25fa6dacd6d12f936ce6b6897a9b6336244b94daf9ae624726d6cd73123536ae6b989189b5335cc48b4da79afe23ea6bccd7911d536966bc88e89af735ec46e4d6f9af6236a6c1c8cd1b0635bc45f4da39b0622ea6d0c7b504c9367e3da82629b3b1ed40954d9b8f6a00ea6ccc3410f99365e3e083fb08021f3c2ae85b69b2b16ec2a8859e9b2714f429f87de9b2319843a4872e9b1f03c43de4d8d955619bc5564d8b951a353c5474d6b8d321a743ef4d65832e1f026b3c17b0b4135d63e382a518ca0ab26b8c4cb099a1f0c04387ca9adb25dc6a689789ad326544cb8d690ace050c3e74d6982821f026bbc985102e261a6c3c9a31aaa2692677c96312c2203c49b4d7d929603844a64d899b1225744a5894d1afa36246c08d7312ba33bc486891d125e36246b98d7f12ba33bc4af8943128a24dc495891b1b0e242a6bec921101a248a677c94d1296240c40289049b1336246778d73123e36044888d7d120235e44788d771ad235b46b88d751ace359461e8c3b110135966b2888e9acf359c44e4d759aea229a6b8cd71116935b66b688c49ad335a446a4d779aee238a677cd731b0235fc6bc8d7b126624d44908923123a24344878903120a23f447588dd19de35bc6b588bd117e22e44568cf1115533be46688c7119203ac6774d899ae636046bf8947129224dc6c2892f123a243c6c3c8fb11e61ffc47a4d85926e248440589229b07360c4548d491155360e6b588ac99df143c3de4d739226354c48a4d819afe35f447f4d7f9afe36046b98d6f1ad6233c46888c9117a22fc45c88ad19de22aa6c0cd7b11bd35fe6bc88ec9afb35f46bd8d7711c135f66bc88ee9af7235c6a888d89af323946a588e69aef35a46b988d29ad335b46b488c29adb35c46b688b29ae335d46b888a49aeb35d46bb8c3b187221fa6bbcd65111935d66b3889a9ae735a46b788c09ad335b46b488b09adb35c46b688a29ae335c46b98c39186e21f26b9cd65111535c66b388989adf35a46b588ae9ad335b46b488a09adb35b46b78c37186a21ea6b7cd65111135b66b388969ad735a444f8d6b1ada30cc61888769adb35944424d6b9ace224a6b4cd691ad630d461988789ad735944434d69912a359e3dc88909acb1ed44414d63801221040054d61801220fc0054d5f801220f40054d5d801220ec0054d5b801220dc0054d59801220ac0054d57800a1fbc0034d55800a1fb40034d53800a1fac0034d51800a1fa40034d4f80021f9c0014d4d80021f940014d4b80021f8c0014d4980021f840014d478f761edc3ed4d458f721ed43ec4d438f6e1eec3eb4d418f6a1ee43ea4d3f8f62002a69ec7ab001534ee3b7800a9a731db40054d378e06002a69ac683000d34ce34080069a6319fc0034d2f8cfa001a696c67b000d34ae33c80069a5319dc0034d278cea001a692c673000d348e33880069a43195c0014d1f8caa000a68ec56f000d346e2b680069a3315ac0034d178ad2001a68ac5470005344e27280069a23138c0034d0f89c2001a686c4df000d342e25b80029a1312d40014d078962001a682c4af000d340e25680069a0312ac0034cff8952001a67ec4a7000d33ee252800699f3121c0014cf7890a000a67ac483000533ce240800299e311fc0014cef88fa000a676c00708f60012675c00708f20012674c00708ee0012673c00708ea0012672c00708e60012671c00708e20012670c00308de000266fc00308da000266ec00308d6000266dc00308d2000266cc00308ce000266bc00308ca000266ac00908c6002a669c00908c2002a668c00908be002a667c00908ba002a666c00908b6002a665c00908b2002a664c4570011331e22a8008998b11240044cc3888e0022660c445001132fe2218008997b102c0044cbb8812002265cc407001132de1af8008996b0d740044cb3851a0012658c28b000932be1448004995b0a1c0024cab850a0012654c2830009329e1408004994b09fc0024ca384fa0012650c27b0009327e1248000993b091c0004c9b848a000264cc2430001325e0a88004992b053c0024c93829a0012648c14b0009323e0a48004991b051c0024c8b828a0012644c1170001321e08a8000990b028c0024c8381420012640c09f000931fe04e800498fb026c0024c7b8132001263cc097000931de04a800498eb024c0024c7381220012638c06f000131be036800098db01ac0004c6b80ce0012634c0650009319e031800498cb01840024c6380be0012630c05d0009317e02d800498bb01640024c5b80ae001262cc0250001315e0028023000d31560028021000d314e002801f000d3146002801d000d313e002801b000d31360028019000d312e00080170005312600080150005311e00080130005311600080110005310e000800f00053106000800d0005) (ReplayFast.packedGroup 6 0x24844918f3d81661f326bccd7912963cf47908f3b1de224f44928da91dae3b7c6d28d6f1dde368c45b87f511713cf66bc894b1e4224dc49d8ef11e77248405689229e732d1c7338b489e6f1f14310885d0c493cd63e286391ce53cce0c087be9e6302dc05a8d409e5f17646f44f2d8f82058c09c8d649e57279c2e189e89e530dac6a04e1198d6317c7084f2781e61ef2792c3d10fa13bbe77788ca9af335e44aa4ee39dc63012791cee318053c866bc89569dbf3b7c47b4ed79dae241a78fc7cb0cca1bdc35f4f1d8d221f1a78dc7c303b220640ee4f198f960cfc1a287c70cca1b1a78bcafd059e2bfa76acd4b05ce3b5278aca370c2228e2789cb470dc62d22788c7c7054a32a41534f0f8f9a376c19d83329e1b17240e18d471e17355c6a24f0994e636145384f07948a291c51b8a39145620a45114f0585521f1a781c0d3100e0342780c7a50f421f3c13a83a49dff191c30f4efd8c62188277dc4010f913be63e382ad0fe60aa277bc20503fa0e8c63b8e9a9deb067c3e04ef38dbe1b6c3ef4d8381b61fcc06b4db18f021a943e54d7d841208126c2c7c51b0a08f432587c09b0b193c3de4d7386a60d543de84db0a3d36063e18d871d0135fe3e38cff1a0a1a326c4c31d0dc61f2a6d6c4a31b5f0afc3e44d6d873e1f3a6b4cd490911361e09485590f7d35de57e82df15fd3bb67768d771b0e35a46dc89931ada36bc6d68d891afe36046b9897312c225d44908d851afa24844b080b911e535f647d890f1afa248c490896312c2240c48280df0a161ef26bec91d1216246c49889431afa25626d6cdad125636c4677893e9b5f36c46778daf1286256c6c489749aef3b744de4eed93a2273c77689bf1aee2702776cdb9131e37046e48d7b9dba26ea6dccdb91af635e44ad8eed1b5e25126bdc9711af225544a5894d12de258c40889609af33bb44a0893f1b0a3bc66d589269ddb36ac6d6892c9b5736ac7768ef11af235ec7778d829de33b7c47c4eed9dae2422777c7c91dde3bb43de88c90946231a777c7c1119201544634eed918e39f44644eeb94fe35645404ee99572355c55d4ee78f9a3b9c3de8b7706ae2de2773cb770e022de2772cee517b21d9c5eb4ee58f8e3b945eb876917b13b963df8bd707d22f62771cc011d722ffa6d3cc1f1ac23082770cc271ac630a26d7cdad126236bc76b8d81121936b66d68ee11dbe369a770ced712153b7e4798edf11e6020c47a4edf8f86380c47a4edd93623b744d887c50afa26ca76ec7bf136605843e84d8d8f922ab45558d8d04f21f3a76dc7c30f22155c3004ed9826a06940cf4ed7920638fc4824ed580f201c2645c7c1032e322c0cd4ed389261682691cd291a461ca2768c6f30de21f7a767c6ad098212e2766cbbb076e2ef2765c72f10d21cc2764c6bd0f953b1e0e287dc9d8b04dc7454ec38fa61dec43687829d83191c28f4ebf8b361efa75ec04d05713aee2be87c49d731e6c3c987c3084a1f4a75bc7bd0a46343475ac52f1a8d3ace0e381c91a813ac63c787070f093abe6498d449d5b0f541ef87dc9d5720040ed4ea98f7e05643df8123034a061a753c20b02460772752c0d701ba18e4751c0350f7d3a863e1842b041e076274fc1c900e13a763e1820b038e046c0ee4e9b875a0ebc6a24e9987ae0f843ee4e978f920afc16187f70e021ef274ac6970d42351a749c78f1d193a463e586c310d21b12686c7bd0a46343428f4e8f9baa0a9a746c6bf0f953a2e10582049d1308346a24e878102034a742c22d0c413a0e5dd874d17793a063e181d70ff6076a73fc5b10f8139f602987c89cf72c8c35c8b249cf3175c2e987de9cef17542ed87de9ceb1f043e48e3907fe38a415c81971946322c6a24e738f8a15e42fb86209ce31e8470087ce9ccb1f1431c8e649cdf16dc42385b49cdb1f1432285f30c4939ae3e783fb07a139a631c86209ccf1bbc3758d469ccb1f142ba84e90c8e188a731c81b0339398670e877a9cbf0af43e44e5d93da280a72dca37042228e272cc7a10d5e19b472bc6d9109a1b4a72ac0f50f79394e3e285750c51394636387ca9c9f15e4726c54d0a91365e1ff8d969c972fac6ae8bec9c932eec5de874f0ea2351a723c7bd046e03da722c0f70f79390e6a3865f0d8d39063de880301e138fe04784dd0f7938f65908b329c772e0c6ad8b849a67302c6994e398f920ffc15e4e219c423052699ce21182538ae71587ca9bff15cc2b08dfe9c6b38d42924d2f8f8e34bc699868c9c6f1f1c6918d250d1938d642385269a331efc2cd8d190b3138ce3e483fb057d38c627384b89c5f1f241ff82be9c5b178c2a44e2b861a20c41874e298f820ffc6f94e278b7a17043ef4e239aba388a712cbbb07622ef2711c3d307520fc42064e21981e357c6084e1f8bf217dc6a14e1d8d621abc6a14e1b83421f0270cc66f0f9d385e3df859910b2165a70ac79d0f3e1f7a709c6d710de1b42708c13f07fa068a707c6650f1e1caa6eecddd0f9538363e48e0b10660af2705c2c10f9138262f987d29c0f357c190844a9c0b0d8c1e84e03810a133c3e54e018f8204fc1fe8d649a4f1b3c69386d49bff35342f5854b0a9137f609f839a9bf71f4c2f587950ef937e62e685d31bd137de33686ce9beb15cc6f34df383361f026f8c7110e26350a6f7c2e905ca1b3c6f6c7a10fa537a636e8de89bd7)) (q (ReplayFast.packedGroup 6 0x3bae7758ee8a0a728f45285007947a295a807d005144d372e5098a269b8f284c5164db39b66280a76ecedd13bd37364e289dea0233b744ec5015938a2762809d013202a2ca2809cd8d20262c6a6c6cd8d20222c126c6cf091b1a2bba784cf091b9a371c6e58aa29e133c2456d4dcda01a37348078a68a01b402c8068a52a01740248058a3ea01340148048a28a00b40148038a14a00b36cc8028a049b6736ec6d989ee9b773b746dd89da9dbb370c76e89c69dfb1f140ac81671dfa1efa828cd49009a009a786c5c5037e3c32827c7c50b02191c278861e9c5b15fc3848d4d0ac2153c7164e318d6212fc6a585ed09ae38c2727cd4d0e1e17dc727504d847e04b2825c35b007d406e202826a9dc711041344da788a610da772c45304cd36ae229803c9b8337046d54ed79b82254476b8ee512d1370e6e08dc31b4e254a80bd0171dc5392e725901aa093405c80d504797722f22822cbb71791410e5dc8bc6a0832edc5e3503f97322ea281ecb99174d40ee5b38d6ea0732d145ab503796862d5a81acb4516a940ce5a18b54a0632c8459a502f95f22c3a816cafb161d40ae57d8b10a05336d45724d8b94ba362a813ca5f1b15409651a8a48a04728cc5245021946a292a6dcca0b143d3bb677689fa9b6f3bb44fc4dab92a2370a6e0cdc11b5624a26e0c9251279374e60b8dd29b93305c60d501fa03e278a6bdd01f13c13bb680f8eed13c937166e289c8a03f407c6bd8dc91b8236dc6dc8990a03f37144e6501d9b8a272a6e9cc191ba538866068e209dc72ff4771501b97f63b8a791cbf91e4540665fb8f229c972f54725501797a6392a777cbd11ddd3b9e5e78eee9b472f346d14d6f96ea35ba6d2cb731b4938ee5b88e3b1dce2df271dce3b1711405658b9013960240465758d8d9e122b5a6dacaa91b6936f65538dbc9b7f2a946df4ee99542371a784cdcb1e123ba454f8d8d155d3ba67748abc9e132b1c5644d8b94de362a6e8ca6d1ba1373e5358dce9dd7299c6e64dcba01e372c7758a651e1229d2775ceeb1505403e527900d9476402e51290099422401e500900593d636ce4eb8dbb9dba270a6e1c9671dad3b767728edd1b8636ec4c489651b653b7676e89b49dcb253c6d3c925127136a645c8da89dc322dc6d44dd39ba63b846d38c249dc33b846164dd39ba63b946d38c229dcb3b846154e4b9c962fa47728bde9c97392c5f94eef9dde2f9c7728bdc9ddf392c5f84da39b462f947728bda9b47392c5f74d6f9ade3b9c5c04d6f9c762e326d2cda51dce2dfa6d2ce3b17153b7e76f8ee716f53b7e71d8b869b6b36d476f8d8d156d3b7e7748ac49b6b2b1c5684dbd9b7a36d46c68ab49b6b3ba45614dbd958e2b3a6dfcdbf1b7a36345594dbd9dd22b026dfcac71599371e6e38dbf1b1a2ac26dfcee9157d371e5638aca9b17362c6e38f0914f9371e7758a8a9ba337446e38f0914f5371e7758a889b9f373c6e38f0914f1371e7758a869b9b37346e38f0914ed371e7758a849b8b37146e38db7131a36fa6e2cedd13713b5e76b8dc51b7a36d44c54ed79dba26da6d4cda91dae3b7c6d28d6f1b463bba6c3c55b1b0e1f0a801c3730e161f3a800cbe11df62f8a7ffcb6d1b322daa7fec7010f7a0d643e44db1884210cc2188db09d3f352c0468e9e9ff735340b1813902313c6619d8f189ff30cec3e5878f1e313fde6a584bd09713fd66a5807500e13b4e3df85bf1da53fce6a580a7011a01c2753cea70f853b3e6a58ece9d571f0c10581231d563a9a726cd4d1c993fc66a58e9e9d633ac43e94e8b82663a2a6fec7a10f9e1e946fe4d959b2a1efa7f7c7d30f221c343be4de79a9a379a6facd4d1be93fb62e281bf12c6258429d81091e193fae1fa8d5d07660b4c2064fe98f86181442586029fcf1efc0c1881303093f963e98835083d39067208e549bff1c4c6ff4fe38c461f127f0cd5301493f7e1cd87ce9fbb16d43e04fdb8b421efa7ecc30b0f953f5e6a786589fab35743b84fd38e861f3a7e8c7410f9d3f3e6af87ac9f9b0ccc3e64fcb8c4a1f127e4c6210f893f1e36287ca9f8b1b043e54fc39a9e092a7e0c6c30f953efe6a884b29f7b356c3824fbb8d2a1f1a7dcc1d70f853ede6a681189f6b07543e14fb386121f2a7d8c30d0f953ebe18887ca9f5b356c1b04fab861e1f2a7d4cd550ae13e9e6a580709f4b0a943e34fa39a92009a7d0c19d0f813e7e1ce87ce9f3b0e943e74f9b87461f3a7ccc3a10f9d3e5e6aa81529f2b35742064f9383321f027c8c1890f7d3e3e0c187be9f1b35440344f8b87a21f427c4cd4d0a9135666ac82409f0f074c3e14f8583ba1f0a7c1c1db0f853e060ec87c29eff0aec3e44f7d855a1f1a7bdc2ab0f8d3de615387c69eef16743df4f758b2e1efa7b9c59f0f7d3dc634687c69edf16643df4f6d8d1e1f1a6b0cd610f5d3dae34987c69ed30b0c3e44f6785721f227b2c77f0fa53d8e3c187d29ac7358c3d94f618ef61f4a7afc6270f893d7630087c29eb71e143e94f598f021f4a7abc77d0fa53d5607787bc9ea703b43de4f518a4a1ef27a7cd4b09713d3629487bc9e97147c3de4f498a4e1ef27a3c5210f793d1631487c49e87148c3de4f418c461f1279fc61f0f893cee1d983b90fb93bc63b28eb90e5535e601c80370f8e12643df4db79b6e35e44b5896d12c6258467781031296254449d8ef11e43) (ReplayFast.packedGroup 6 0x3b848878edca03f443c80f50139dc243f488790131671415e770910f21fa415a807d10f1dc2403a804d10f1dc240226c6cee1221e43f46c68b18a0233b848879010a01b443c770900ca38b3b84887900b14a136ce8878ee11b6536ee8878ee11b75370e8878ee11b8537068878ee11b8140168878ee1200a28b26dccdb71b71417e88790fd1dc2417a824d0012091392e8008e4a9ddf40047774ee7a0023b9a81fd10b207d40f6885903c9b4b3ffc6d24d6f9ffe2da46b751c3a2162e528e0d10b172d46fe27584ed1a8546f637d8d60a37703f401780daa37304f47db4eff9dfe1f128dbc7cf027e08128d2ca451e0e396c5068a169da71efc76984930b7e46928dac6150c26351a8d9d1851f5a1f728d8c0d90fe2035a7e0cfc510ca3f028d7c6ab0d5a350a8d6c3fd027635928d5c7bd01563c9a8d4ccab1a89469e3df8fdb234b214c75f51a39f26208470d51a1867e00b4069519f946e088c51c519d84f21b628cdc7c7059a00c47bd4e039c06020c3e151998f9602042188fb2a32f1f4c2f987a31ec138ae3e5833b1c5546564b1853512c1464e6c385571f09464608381051d5939b63e285f30f8a39b4322885b0c3d463e383909d0e61459e83791671a8546365e18bc51d062eb45d8518b9776454c5de51899dc2443c6dd8e5d1b663cac4ea51879ef2461616482cb0fb9460e6ea82731ed135c633483071ae23a328c0c08101063a328bfc0d50ff603628bec7d107c605647c5517b8f8601ec1068f84a2f300d41a48e86a2ef04fc77a51158f8610c488a51758f8a3d047af84f11c3d45ce57487c916162c348b8cf1722df2bc45698adca2db2c1c5848f1715a641528b5ce21203234cc8b151698e9a0f043e74eed8c62458604087c2a2cf1e3c32e872a9b6f443c6db916713a645948b08eeca2cf35ec7765165a24626fa885c7d1171e400c5c8510f930a361c4c35001a0021f4287ed0fd221e1f1a7ffcfff22161f1a8b1cc1d1ba545866e2901ea1b343643e5515f98ea31cc06b515d9d2a38328adcf2b138145661fd8fdea2af01140148fa2a2ab2ba457851538ebe1d746a3515192c6040c4b04d099a1233c46a14d25809a453a698cd311a4a1b628a7c02b1f4545363508e0ca1cb0d1c08980d699f73d4467d8f4a9a5334a4872514b8a6214cc3ef5149909239428a3c02900863e8a8a2c7bf0eca155c70b4d2b84a6450a78ecf1d1a563db28a1c2751f85450665983231a8944fe29c85370fbd44f616a8d44a27710ec3ee51398f7e16ec2a88d95108a3f6a87fc08921fd44de1e987dca26b150406b51338b76351a898c7a309b61b3a88ac7c301024452897c9e7037627a276bcf2b19df275480a4dc19b8233bc76b512d9a721f7a6d4c1b502163562770cee11af236a2895cb0722532b74578512793ce17444f4512597761d7c5de4c6181ae3184069512393ce06b44f44f918f7e351483f802f1f2135b63e78d6d10663e6a890c7bf0aa217447b9511f8dc2134c36a511d973e2ec288dc7c300f6086c78d511993ce17244f45117941e285a88ac1271f6934467288d111d19444e0458fe0a223279c2e289e8a21f2a6c3338a9ca21b1e8421f87cea2172dac8388b6ca1df0eac8774d0f8db2343c3675109946e184c51c510792c62584882c109021e3512881cf891a85440659f8b50a1ff01cc7d350fd9536433c54e5087809e421a87dc2771f8543e66f486d49a033dbc6808f72a1ef3e5c6a250f597462ecc5e150f389b61ef2878cd891a8943be1d487dc9e8f33f46828f46a1c7438c3e750ed8ae615dc6a150eb942e28aa874cf1d10ca3daa873c5570e51439669a86d6a1c70ea41fb8f9aa1c312fc7a750df9a0e3afa86ec48b1ad1436e7a6884d1e85390e3e58ddd1bd2131c72150d99bd2351c32f8fc6a1af1f2c33287991d19435626b8f4ea18b18e48624f1f8f961e6478f50d38c62394a868c0af01623502867c66904ba1f2a866c7c707c600d47d250cb8402206c10150c9a1163bd2863c5550ebe1ca2862c5750c55430e017810f01a934f669e87de9f231efc7c788151f2143062fc90b32162387a85fc11302221f7285ec5831e7d42ee79f885b1f9542e63df83e3024e42e40af8f32a1731efc1f1812704a242d479950b78b0215fc6a150b582ba3502859c57b0af2350a858c4911ad142be0158e86a15b350475990a4a157361471f8f4aa153047c853c13b1f6d429608f81551f6d428e7bc882f1ef539362bc8e4c9faf196c7eb50a198c6319c06c509f9a823acc7fd509d8e921d2c6a34ff789a23fda84dc1590f7e3aec7345099a0060db484bc7911ead42563e0908b1c01424e6c28fcaa1231efc0d480331fcd398e3e08e631be5423e2118eb91ead423605890749e530da47944e8784523a1a845c23104721f72844c6410c5e3f8a843c02b0162055c7d14dd98c6e18cc0578dd8a10b361479f50838c8218b47e55081845e3f2a83fc1a50352351283ec0811fb141ee3e3825b07ce3e9283cc0751fe141de3df8229023e3cca83ac02d02ca3e8a839c4ef1e9d41c61a586f70f9541be386870f1a8541b63e285750c623d7a835c0db0ffa0352834c3db1f15419e084906580fa035a831cb9d175d3b7e5c98b6f1dbd41865a58b5ca0bf404c59e505d964e2cf282dcb27167141665818b18a0af3c24576505595b22bb2774cad915e5))) (q (q (ReplayFast.packedGroup 6 0x360296dc7d30d663d8296cc7bd06a601347d180c51b1d407e531929914c140fe81f901f25ae277280fd01f13e94b5e4f389e913aa20944e95103a0de440a96ac72910e21caa969ceb90f1e3ec2968c53b0a82351a967c4e90f794b3675c840f1ec54b2e0e3837123714b263e1808104524b1e7da92c5904e3e1a961cca1194a3eaa960ccb3195a3eaa6ebcd4121a2375a95fc2711f854af62f384510fa54aee0af8d24a5731cb44338730a56f07342f487c2a56b13bc2788d42a5671f2402883531ecd4ac60d581a70fb94abe2608f4ea55b1b3c43586d0a5573514744807f24bf31ec63f925f1fc14aa64e08dcd0f7e27c44f9912313a640526cccd990f8d4a9e3578df6a54b3c4c5a64e7d8f7e16ec2a98f729e133c2473e87bca547198c8a452a189423d9a94fc33d0fb94a7635a872a9b6b3e0c4008f849a7b28dc10f8a389f5f1f2c7d588011f5d40863228f3ea04b40948108a37147228bc4148a229a7f34fc69e4fe59d721e3c3cc8fe50f8536fe3e98f5710c63d6a8e0cf3d1f913c864a58f211b8133f657e8aff1e2e1a7c3e34d059a0a33f47a451878f8e3ab48c34ef79dee1f3a6b7cd6f238140f66b7903c9b9f373c6df4d7b9af627d281fd01f13ed47068e0903ea1fb47045d24e3b9c762d2c5b04dbd9b7a43f46da8ae6a53736f457151c39b7a2b8271dce3b238536965b28da49acf35e46b35299845e1efc31e822d0f85371666f8dc49a570b8c6955069a0d21f4283ec7cb086241f294bc7d30bce3fba7a2c7c50c8e3d128dbc7a30f4244348db4d25815234928d6c1632359434e86987c4a107420c3e250738bca130c83950a982aa42a2844d0890f894a563e9878f0e0e1df2949ceb90869489e5dd8bbd1d9a489a853c371214d3f067e087caa347468c3e050e9a1d21f1a85dd0bb0f894a462f284d1097641ca851d0a30f8d367e8678d9ea51f433c3da8260a51b433c3da825e9b9b40746e64f278f7a022c793528b8cba1b22944c7a11eb54a1e3ca8f58a50b1e8c7ac528386de4a061b88d40a4ff179c7ab527d8f1e1f4a93dc6650f8d49e61b79142a4ef2d8c6d25275887e3d6a939c04f1f4549c601680d8a4df1a943d186d4a4db125c6bc8fa4a4d71a943e95269a30a3df272ac04d1ca9499e0de81b70fb93ffe7ff903ca4cb3a0c3e75263a48a491c3ee52619b7636cc72e912313a5492e9258f130f953c2678484a30f8139163de8f270fee391292fcc7318ee3e0292ec07b1b0536868678da0a4b72d3492cd1c316be38ea927d24f1e7d495e62a8c4d1d12022c86552558eae2ef2929c9e71cee27a2928c9e7037a27a263fcc7f190a3e0263dcc7b19023e02899c5bf22653cbe4f389e9224e3cba927c5f10bde350a926cd1d1a8d444e62a8c53189a3a24889524b968e0c8c5a4518d98aa314c883516397362e7c5da9047209238848b18d332032463477352498f2e3582923cafd22162bfa922caff15fa0b643e4524385b20b743ee510b85ba1f22830d061221549063e285750c863d7a91fc7d107c63e2c8be85830f8148f619c87caa4771f1479f884f1ebd48e63e783af026e35b291bccaf1a8945065a39141169148d65158a40a46710c404081dea07724dc81d50f59dce470487a50179766405a76cced90f8148c601781a90315444e6f191129d13082c7444ca79fbe329c7cd50af867602c4857522f8aa61caa7f2c7d3087a072c7f2522d805a3e92915c0ff02023cec6f1513787b244da71ace350f793ac63d08eb0a453093c1575227877a1f72912c11f0315386651b91b514713b7e76f8e189e0b1f1c782882d1ef1488e3e383db1d1d48866328c6901a1487e8e08ba2a43b1efc0ae8f32a43713146a3506987fe41a290cc7cf07fa3f7a90bc7cf07fa3e6a90ac3bf0e9a1f3a7aacf53100e3d52853c163214d484e6c387289fa73bec1fd87cf0f423f4a867d0cf0cce1f1a908c5e723f5483e65482d71a89483612c8d44a41701446c74e698f8a42cc73452099ab61f7a900ccdb19ae48043e24e2980a238e27e8c7cf1fa6215c7e84e758f8239d43e487c100920ffc72f8c6b1c51481e0238e40a40b42cc7424f338f7e0f8c7995203a2a635446a252018c6242cc7e451ff8e5a214c3994f33806a3cca8fec0311d1f3a3c3e351fb8f86046c1058e80a3f315d43df51f7806245fa8fac205100608028f9c7c3023e08a47da4e7580a239d28f8c7c7069243328f7c031069203628f6c34923a147ae75d8f8aa3d31f142f386311e6d479e3e1822d1f6947963e382e1069200c47bc51e39af2385a7d0cc6318b63e828efd1df0f8947768ee87c2a3c308dc6b251df8c8641b28eec5e71db5476e03f8fb0a3b3363c63a8f52a3af11443e651d581a631ec06a51d393ce27a40df81c31a893ad62968eb4a3a31f1c12d83db1f49473e7998c8f1f1d32467da8c911f0147363e382551ef9472e07f81010fb9472608d81311f6d3c2602a87c89dbf09e43e4503b9b82370c8a8894aa02f2f0c77390189b8b41bc7eb51498f9645247e24f4589d23d12887d10f13aa1f043df89c1224637144ee89f0a003400480b4fff9ffe40ea885d10b1ffe3b7a6d1d0011b4538ee7ff8e3aa03b443c80e4eeba1fa3baa770d10f21fa3b847848af29b7f43f46df500ba21e3b848058a569b7b43f46de5029a1fa40a26bdd10f1af5471e8878dc49dbb) (ReplayFast.packedGroup 6 0x504e78689e8a8232c1c9d1540f9aaa4b42a06cd932139502e80a8e5c9a6708c46ac5017967e38845a88dc924ee374c90f90171a65502694c8f84a80f209c0ff54059f72204c7c054039cba2862a00ce5d1b9533f657e8aff19fa1a6c3ef4f239e4634ca9ffcadf15e14d0e52a934327454ff66e59368a7f72cec9fccb0727ef4e8c595516da2da4e8a9d4c78f27514fd659d925aa7e729546e753f19cba286451553efa4ee410490f8bb3178645ae773916aa7db10b43ee529fa53e1f1a806d00d1dd54fae71f8e349a2319943c78d10a7d32eec8558bbca7cf16ec2a98f76a7cb012c0549074a7c708d46c75051805a41429f0c02d1f454f7e95a93d8a7bb350c9edc4d720e54f663238eff10be3d0282bd0571b1a4e0c9ebcf1715a54f564258e42a7a7498c9e8d05527054f3e3708fc0a79b1f1c19f8fa49eab3d543de527f8fa61e5493f53cb9bc639029e4ca37042e28e26b1c6491ac54f1e3e285f324814f1673c85cf1a8d4f0e0458d44a78304847db53bf8bea3e262af8f88a77b38fc95653bb8f7e16ec2a88fdaa55f17c495753b98f7e16fc2498ebea75f274c9d787c0a76f3a3432e91bea2572ba43e487c715aa3c5c89552af89b24aba9d7d011275d4ed6777916aa1af132486b53b3842e35129d8cc831a894ebe72e915b26fd45b657487c915be2bc48b653ad8dfe358a9d5c209040d4ea63328e8ca74f17142e48d46a74b047c9654ee1a21a10f47ad5381946e4e0451c4f4d909a3d3282cce3f040d458e51b8a40a4c3354c6a35347826e3e5a9ccc029273144b65968b3a9a6f34dc8965019a03234ca9bfd37f268e49829c2d38522c546269bf934723114e0e9c19058a03f4dfc9a3901f1dc1402e9a3937f201540c69c190309c7b4e0c71e4edda68e3b72809d383268e4dfc80f9012a0af4d1c9bf9056a01f4d1c9bf900ea0134d1c9bf9008a0234d1c808500da68e4dfc80651c5a68e4dfc8e24db3a68e4dfc6d94dbba68e36ea6e0d3471b8139769bf8e5ca00b4dfc9a390049b734dfc6dc4db7a6fe36dc5058a20a0bf4e0c9bf9347203e417a710d3851c4134ce9c28d32a7474e0c58e53a1a6fe28229cfd37f140d4e769c18b1ea7373ae42108f569aeb3df46ba8cb11d11435e37a90d6a73301047d1526989d23ad4284529fa53e49a29cbc12f1f6d4e563e3833f219936369bf9383268e2ba46c6516ba70a392c8b550aba61e354c8a94ec5826e082c76290ab040145863c7879122c21f2a9c9d37f268e404472e91651b65437624d90dca00f401c6e75391995a3eca9c7c7d30f2249fa9c6c7c302424c4a9c5cf5910e64b6a9c4ccb3192e351291bcc8318d248da9c3c38507123f629c2d3850f9e301c3d48c08a70b301c21f8c08a7071f34589938316261aa458a53838f960ba458a4f0794623c1a714ce290f914e06111821f1a894dfe4fe92b713fd46965118a2f23494df67448f1aa0e341c43e3537b98ce3512790cf2126f31f3419f9352a6ef191c8ba537580660b34782537380663a3a9b8d1e71fc543d65a890f4a6df487c5d9522d869248b29b6c34926c942d60af90b4a6d73aac9b15369a0a63baa911c7c71a8a00c4911536784b63df29b2c031055d4d8e3e18e891a8a01fc7c253618e9247fa9afca37042a28e29adcc4d1d12085c5068a3926b54d763e18a0f1cb64d6e50b9234a6b31f0c093917b8f8608a48bd53578f9e19ac7e88d351cad4d564b189610a8a150c3ef53538f9a0d4c0558fcca6a34d1c3de894d22a236ea9a7c4510fa14d363e483ff1ecd48f635986a5247a3f329a5c1211ff54d263e483ff1ecd40ee74482069b874d1c6e1903aa68f248479e8922a68b2864515930aa56f4adc3e25343960e373c8945341a3862bd2764c7cb0dea132476450f5a4ee43d299fc6490ed6358a99ecdd5043646128cac1251f71370e6e18dc1232a2532879cffd06a643cc709533ba39642fc7a153399c0602047e253379bd21b2c3668cfaa66b361c093872aa53f0cd494f532181fa4c82999cc6926414cc63e286331e6d4cbe3e285e71e6d4cb66e78a4114a94cae9958f609b9f407c6e74eeba03e3baa6e8d01f1ba1409e80f90269b17407c6c55057a03e415a6c6d01f1b194cae4308f5aa6533ae47ad53279c0602047a785ed0f854c961a487caa64702dc0258fa2a64300bc835531f8fa20d8c98ec3dd1f154c6e0f781e51e354c66784849f1ac94c5e3e987950d4a3d9298acaf722e5445e5228f071e2a445a989c7c308623ed2988ceb90f223ed2987d21522d23512801d0030fa146d68da82110f854c364f385d913d144268848e5b0f854c2e5208a431cb628346e55309a60e0f6c3945203a2d2480a926cd01249a3dca983c3e50ece1f1a982c6510aca183a89ecafd15fe35dc89e53039fb621147b950d999ce33ac86c53018f86130c2f68f5ca5ff18bc31d87dea437486c3e552fd9aae351a901d21524054bee03d80dca5f31f3c8ac83fb25ef32347ce4f8384163e0a6eec4d71e95486e90d8ddca22701ec88952a38f961b749515159a2b21f3a97accd919ba15cc2a6855f22054bce6408202a5e31f246ea8e2ea5df1f3c09f9218a5db083c10487dca5d7022c72252e9841604dc8fa52e78f923da43fb8daea5cb18b431f8f5ea5c72bf474a8afea5c31f2420180511ecd497607d925ca5bf158c7c452dd9d12)) (q (ReplayFast.packedGroup 6 0x35b46e18e5b1b723bfc85d9023203a27546e4903f13ba286ca6691a526ba507c9f991c315ba40b498a939d20663ffc7fb8f711a6e252c02893890a3a146470686d70d3e3bca69bcb9b15a63dc45748af12822515c59f8b5124ee487c9c28bb324b2411c5a6904916763884596901927063b9c82a8bc326d22ef46e58d3729d53fde3b284950922163c6a187291fee454aa75c963272535863c68d60a9d31e3c7ab54b7993252628aed15d296d4df69be87c2a9cf1f0c3ee92ed044a3e02a72cc931f0d538e3e7813f1f31538631c84e91fc5537e6a28dd500920b12a6ec4510f99536e11b8e00a63b056498e4fc79c8637a47e353dd9bc24f72a4cc165293153669838f8aa9af0a6414f917ea9ab088410e8d44a9a30ed4a6854d3997a53461dd93e2a99f03f474454cd9dae532e8b29418a99304047d654c797963b9aa62ceb923fd39e673c8ebea4ab49545dd4d9b9af2366aa61c5530e961cbaa60cd851e8145561588afd22a9347e97f8ebe9e8f1f1c24a8f4719f643a468f92b4a6174c2c9c1544d9aa651326d7cca1195236ba92fc07b24bd5136654910b05be3a243ee908b1a8a0894a2654bf99563a227c6c10d1f1952f60408b22a81b1d143a3940ca9773c240288f4aa9734a6431c80d2a96f37a4a5ac4951ee152ce76f8daea9631adca57cde90aa61ca291aca17246a4fca76bcdcd28323b5c9cf54ada8225122a26c1af1ab1322e3de8c8b2899529e3de94a7289952ae3de94a7279552a676f86cea94f328465482c4a5d71ef407d92eaa947528c3e754a5994232a47bf54a3826a0ebc6b654978416525aa50c13f040a5274700549f99423a22a4ec0491d11512e3de816502c63504798944aa93733a46768553249a1ca2a4cc1631a81525e0928e80a11b013c8465495835e06d46a2549387d63b8c1f64fbd8bae39e46818d071de63ef2a48c5e70c625232a47cf5910ea3d5a793c7bd01f63c9aa46cfc910a23d7aa45ca411ba152266e08dc3129a506c49b54878a6a0372a42c035067e035277dcefb0fa1520e49b93509f23313c7c84ec990d63b227c8cc4d18a23e42a40cb0b273951fe9b48f1526b549ee93d8f6ca8fb1efc1148f32a8f73c24706521ba27a354c971544997364e8459f90371ffe5122a3bd477243551e63e48ae91e2e50a2a3bc65f229151d68df93309ba718d47af4fed8f7a252c7f64e219c42374a7a2cf450f894f3e3cc93cea01702e47d653f787c64fdaa1cd0072872402a6eec6470afe42dc95a8ddca7ef00d49fb53cf898e4f3aa39cb4d1b4939fe3e086471cfd51c694d8af49fcf00bc7f3543ba8764b8aa37cd1b1a8d5016a0287c2a8db131437086c8a74b05749d2516395d21f2456f945915e22b4c78b9410a39f473c6a2542da85a458aa35c96325a225827a2cdc11b86253449b86331e8951a66e09014a8cf2c2c9d05465966e416aa31c035067e034aa30c42301023e02a2fc963217e2582a2ec20f04124a7a78fcad328b141ae06d80d520d6380c78f5425941e285c3e18dc728493ef67688fbca2ab4554a08545b93ce07044f454599dd24e8c985cae920a94d6e50790090f86396c9b44fc790963f1aa10c10928424b4299ed33d04324612a16ca23285a4d6c98552af89d64abaa09d41313cd40c65dd9203177936f64f393a713d151265959448a2d743f49c28bb31c4a2f0c823916aa5b302c496c52f599c217d497a5027a04e36f26c5cd8b1b7940a681390289b93362c8144e219c4237229ced39d2061515e9ce8b30a7434e745974d7b9af64e8281fd03f2741374652d8dd0a73f27cc9cf52aba5561f0a810d0210f894f7e9ef87c49d4b4a6475253a9a7521f2a9ecd3d90f894f9e9f387be9a2334443e55375a6ea1f1a916d22d0f8d4e2e9c587d29dd711443e6538986a61f326e2ccdb1b89484695b9210a837506c3e250518152414286bd0d70f95359e6c38d669a570d9469551ada35a1f02726c5ef0e12158c7264d9d9b0e3672642cc852711414e8298eeaa1eb2cfc87a53e38f7a472c9f187dca8ab1ef48e591aaa40f1ef407e92069fe701d47f9543792c62584a1b9106a8a70d347e6545180ea479aa27cb51166e2cfa7e1c26f1f8551366f18d8ea89702347a94e9f80f23a7a924c6f9249147168e28eeaa8932d4459d9414a1b33ffc9f7cb5127dd31de0fe8c7704093ade5209006a88351049a24dcf966e2cea805d00b1b9d3d363de8eb51e9a3ada896d42f22594f569ea90d8a75b194c9d654479cba371a829d00f238a414ca22ce5b141939fe24f8e7ea887135c71a510fa21e4e7a954d2a9273d4e8e58493a2a83713a4322941aa88350e452053f7867e0aba895d12b27ed4d6e72e8d5726b6474a7f6ce5d1fda27a2a07c96312c2503c883543f9baa3be2810d2b5204141ce26a9072a87b1e543e9543b9aaa44f2a1ccf1514453fb64e08fed0f7d50c6a188eeaa86f355c96853b3946e28e410a93b2a86b08dc7a9542d94462904985942d1c3150ce87e8bb2a8635004829542f95aa1f1c3e48ae91e2e4f42a16d1191cb950ae4e087bf0f822754891940aa8532bc4a0854279e7a3cfaa12ce5b1481508e79e8f3ea84335546a24fed9cba4dfc7f689e69afb08c46be541f94b23742a0ecbbb261e2ef2a0dc5dd0c663f2a762d2e91d8950664f8939ea82f0b1c8e65415a4ee2d3490f92592709) (q (ReplayFast.packedGroup 6 0x1e3c75894e30f9e326409f9217087e3b847ac870d0e3a3e2c95b85e71c3e0564a4c87c3092251447b75421a9ba3ac43e7813f07fe1f34226844f28421f3422694dd1d621f3c09f83ff1fee1f1c3e9878f0d4a344437a86f70de21bcc77192b70bce17cc3e190e900a208dc055835326a6326c17e8da11dca0bc4177808d01f2533c10350e995a61f3452694dd0fa61a943c78eb1089a0ffc86787c70eca344437a86f70de21bcc77185e70f86396c2f98a23126e370c80e903f141e286c5178a45283e470c6db90231b924adc5e5844f16b61f3c09f8f13166e2fd44a590e91bfa44343bb8c991ada35f48ff872b077a0edc6c3926328be1f747fd902d1dba0d3486894cd1f9a4d7417e93f315d22c8c56e9348a1d32b4c3e68a4d29ba1f4c352878f1d6211343e387651a221bd437b86f10de63b8c2f387c31cb617cc51189371b86407481f8a0f143628bc522941f238636dc8118dc90bf217dc95b8bcb1eb61c3483792b51a9212445748af5205643a43428d6921ba127c4ea89dd299a4d749f98add22e62bc49ce928d253208a48ba8d190a2e146c87c528d96b62e6c7898b3720663ffc3e187cd089a0ffc7588ff70f8e1d945fa928d27de35dc197941118c252f4a2450e995a61f3452694dd0fa61a943c78eb1089a1f1c3b28d110dea1bdc37886f31dc6179c3e18e5b0be6288c49b8dc3203a40fc5078a1b145e2914a0f91c31b6e408c6e485f91eb641bc5748af5205612446a492b717962d6c5d68b9b1e262cdc5fa8aff21d22c2c67b939d20663ffc87a87cd149a53743e985e70f86396c2f98a230dea24dc6e1901d207e283c50d8a2f148a507c8e18db7204637242fc86a50f1e3d6c8378ae915ea40ac585939d0bee1c3495a908909224adc37b844f089a2d6c75887cf027e0ffc7fb87651e262cdc5fa90cf1ffa0d341978f4322ea3614326864713aa2774a66935d27e62b74578941128922c8c73d8305060e467436a94e3243238fc65f820729ce08446ae83b71f9e3b4287ad3ef253208a44df8f6f1dae1c5c9ae8bbd27e6410456e90f4a8431ef4028823701560d4c72094a702025344a71921719325082a49d4931b41508621d944b27c606c40d153499c7a4c54a56caf1295943d68248af11c42504480c945721e94fbe3e18eb10f9e04fc1ff8ff70f8e1d943e9878f0d4a433c9468d5100924fbc70693490aa6488464c872900ea42b468e53ef9bd2395c99c8edf29c63d9c0248e892156348a68ecd1d1eed4a363e18eb1175a2e6c7898b3717ea3a24946808100f62c8ca0e93a1167e4fba946c7cf027e1f4c3c790cf1f0a3e049098305251a406c21c9293077a10ec90b4d23a3261ca27a1d11f0f864adc7898b372532185c7a18d230c2e3d0c3e18e5b126e370c80e903f141e286c5178a45283e470c6db90231b922bd48158b0b273a252c6738541284225840408edd16465334a24935d2685348e6918ced1aaa154ca10872900f634746a290c31eed348e6f48d471cae4ce46918c611d12464a771c7cf027e0ffc7fb87c70eca1f4c867948d1eae3d6494c86310c5e1c343878dfd221a38543e192b5193235b46ae8757210a36843948ee30b220fb41f58f8b02ca058ca4c8eb321a201d48db8c611d1134461ff90cf29ba1f343e387651796113c2268b5b1d623fdc3e787d30f1e1a9494a92b70bce17e42f987c31a221ddc83784911ee23db40289389256638a48a68e371dbe0b7c6aa8e5729da35127b6c7c70eca433ca6e87d307fe2d6c3e68bcb252a17e4226844f256e179c75885f31a2241bc2488f7115d217dc38692b52112293456987c31cb6283c6dc8a2320463724352878f23023fdc5d68b9b1e262cdc5fa894b1eda370431c946d237a5384732901d289a462c32689d5207e277450d94cd234a4d74a0f93f323862b7457a931515e240ac9ce90331ffe41048248e2120323b9c5e18bb3243e49dc5a88b3f2742515c5919411060a49149238cfd1abe539a7b6d4dd0fa61a94867878f07fe2d6c3e687c70eca2f2c94a85e70f8646042f985f90bee4adc227844d0f9e04fc68887770e1a41bc95a84911eda3dc467b8ff71a6e53bc1ff8ff70f8e1d948678f7129ba1f4c84487cf027e1a943c785e70f86460495b844f089a4a6431d861729d61b8436e91531a8e154c3948d1d0ebe34e47bb94e3242e3bcc0ac90a9193210ec37f8f8b21a205fc1eb933b01b553bea2690591c6d53b637191129d631f4c3528eb0a89b35446838e890b46469c11491929c6f0ffc7fb90cf1ee21f3c09f87c323021f346f48f191ca2395ca7582fd1dbe38dc7e694e324323da46a380bd197e0b64a2651538f8e35fc34e8f430dfe3bcaa75c7c3219e394472b83051dbe3e04a4e8f669a6f17dc95a85e70f8617cc95b878f0d4a3ff4192832f1a62447ca1091751b0a34146a390598aa61ca468e85a29a0b35446828e8920b1508694c861701ae3184a108f429fef32b465094e29a231f3c09f87d30d4a433c3c787c323021f343e3876507fe47fc3958f5b1dc2361c6fe8ca71afa35b47fd8c991b420edc1de90d120361f7421c834d066e3f3417e8d112526480c1068fb8a52b29343e387650fa61e3c5cd8ad30d4a3c4c59b8bf5252a52347ab8f590f9e2eb431c86310c7618bc386870f0f4637f4886879d0f3e04fc49b87c3141e4ad45118edf19fa) (ReplayFast.packedGroup 6 0x1f4c3c786a51e262cdc5fa843f072e3d645dd8bcb22fa17cc4df8a23238e408c81f8dc9143628bc522941f238640b471e90331ffe41048248e2120323b9c5e18bb3243e49dc5a88b3f27422c2c5748af4a1bb0ffca108fd721ba0b247b450dda9ba1f4c352878f07fe50848be87cf027e486421d94e32262113484687c3294e3f5c7fb844f067e3f343e187d30d4a0bf46cf826d1dca406c82682f108720bbc9498c4700ea43741da8d9d29be08347405131a8423f5c19f8c9b1f994eae11893aa9faf0cbc3e18a4d293a2b545078db906a6252c6e0901d207e286c8128dc906a20d347fe83ff29ba1f4c3529421211a1e3ca538e5b17360cfc5d687cf1e2e3c4c59b8bf5089a0cac5ad8fd71dbe44c45748a23205e28bc5228bcb22fa507c4df91c31dae2bd49ae8b0b27e64e7456e903322aa3ffca2b9449167e2c8c5a88305060e49dc90f8bb3208e412471090191dce34445e14fd787fe5374a108f17293a2b545cd8ffd129637047eb8a0f1b72407481f8a1b204a37243e187d30f1e2eb43e786a51e262cdc5fa8c99049e37f4a718b231eb23d6c88f8bcb22fa17cc4df8a231dae4d748d28dd127e6470c56e902d262a38f49d09033167e3ffc5a89277243e2ecc82390491c4240647738bc3177a489c38b87150eba480c926807b020a3a927ebca0f1b72407481f8a1b204a37243e187d30f1e1f3c09f8bad0d4a3c4c59b8bf51bfa538c90c8f591eb6447c21d8bcb22fa17dc2fc85f30e1a26fc95a906f14463b5c9ae91a51ba24fcc8e18add205a4c549ce90331ffe3f5c7c594991fea02249018bbd2082412471090191dce2f0c5d9921f24ee2d4459f947928ad34465dd8bbd1d9a0ef4a734fd7a19e0f2c983829b07aa3ab4976908b040e4c6471f8d271e963d2430b811129363ad48bf50f98f860f7c1ea8ead21be4bb46618d810e51437694994e6a93b5084148949d28420a7c14c8291053a1f3c09f94dd0fa61a9486783ff0f9a4234226844f29221f0c86e9003193a0f3c1b18371232e3acc3b28d4121a2383c3c780751b0e154c8ff8f5b1dc252e43ce879f1afa43e46b08e791c5e3f349f78c6f0d0e07f46c2917521823f5a86ed4dd0fa652443e183ff21ba1d94688549d8f7a4f943e68c8f8f7a08dc02887cf027e0ffc05583531eaa52ac162808d193252646a081a306e23254647921703e63fea860cedf1ed138be3e78ffd069a0cac86f8ff11f3e38fc76f86d69ac31bcc6b054d78f9e35b46be90ee9ae307a474050dda9ba1f4c3c787cd089e1134a10908d053e0a64148829d0d4a0ffca5390dd07fe53743e986a528421f34846878f294e1d947fb844f089a0a7c14c829d0f9e433c7fe8353069a0cac1978d710bee17e42f994d729ba1f4c2f985f707fe1a943e6908d0f1e529c3b2829f05320a4414e90cf1a9e326412792b51c5e45f47c58f090092064c8608e891bbe1a1c71f91811ca23d2ca5c86df0c9a526c6b08e78a9af34bc03a8ff1297238fc68387770e1a41bc88f8d27256a12448be928ea1bb43742f994d7015e34bc64c8f68a9af53743e9878f07fe3fdc14f829905220a743e7813f219e3f3464d8d2f00ea31bca5c94d70e1a45d46c28e5f293a377aa6bcee11a0e432c0fe8e891b0a0434a6b50dd8fa61e3c3528f591ae237f47c580af296d535ea7094d6a51f526c6a38ebf0936340c7a44d078f9e04fc8ff8ee11ada35f486fc3bd076e1f72697d4991f1535c63e9878f0d4a52347ac94b91bfa3e2c03a94b6a94f1f4c95b8eb31eb232646fe5421a9ba3ac43e683ff29ba1f4c3529421079e0f24801927f0f8e1f3c3b283630f1e383c6c385531dc2433c8ff8f57256e529c3e390cf0c721bd424b8d7128da3dc469790f921bd529e1b887c31796465c64e844d089e4344a5387d30f8e1f3c3b28e0f0d4a1e3c7ab8b5b232e288c93f8a0f1b721f0c72d902315a629346e487cd256e04fc7708d7d1eb61e7c3ce90cf23fe361c5cd8f13166e2fd449b8dc3203a40fc50d8a2f148a507c8e18d070dee35dc7e682fd16464a3c77282f105de01d463790f9219626fc106820b1dae44f49ae902d27e638f456e9315289250445748af09a0f1f1c3e685531b0e1d943e190cf2302341c56987c31cb6283c49b8dc3203a40fc50d8a2f148a507c8e18db9204637243e7813f06a60d34192894b244e2d6c86e93f326ba3b5ca6689bf1dba164c8d889631a5e4b42683d0f927de1b6c6f484951ee234e46838d1ea94f1ef4028823706a64ba4a5350dfa1be351a6bbc7c31cb6283c6e1901d207e286c5178a45283e470c6dc90231b92154c6c387cf027e433c1a9834d1296489c86e93f326ba3b5ca6689bf1dba43e44b1896126721b749684e798db637a424a8e78a7df433c78c8e5105fa3f3287cc7cf027e1f0c114917b1d4e48c46a28d19a61e4a366508f9ea1bb2eb43e787c31e262cdc56e931515ee40ac9ce90331ffe41048248e2120323b9c5e18bb3243e49dc5a88b3f2742515c5919155060a3e7c6c083b725d94a1e3e985e7250d50863e3876528414d260d894cf835e1f729fdd25927f62d32a10c7c729ba50841ff8d109b43503c8c45497a92e1f0a80bd457202d479e9ae93f321b32b7498a8af7274240ac59f939d207243626d4cda91a894b1696291e6a1d3056498f4ee3a1a23f32688c7d30d4a0e241bf838d071e))))) (q (q (q (ReplayFast.packedGroup 6 0x258c2a189609cf31b7c3328e78a9272ef49f487171a0139e6a4d8e78a8b33a2463790caa8f716fc7bb4e438f2a390a7a6c43b1f3544b611b944aa82b3b7c95954dfa39237161398d449fd313a449b4d1b8f8615447b98d1b1fd143068c28ead1ef94fbe3b285571c1d34664ea8e65126d4a0695b8f56a51b1f4c2f38795291d497e744925f1a89331e3d08ec2a697071c9a54fbf8a823efaa6dcd411d664d2aa6ed08d1a8152ae31c94aaa8431d942a6870f1c1d41a683487bd00a250842ba8ebb29ba536aa74c2371ce1536e75894db0f9d4a163e985f3250941a683483770f9a0ffca108ebb29ba1f4c5fa857b179615d44ea94e9256e179c30e861b0be6293470f8d4f198e41a475886a520061e3c7ad87cf0f86443409f928d294208dc11c83c9141e252c6e0901d207e286c4ee94cd234a288c6dc8e5b2046507c8138f1726ba4fcc94d902d1afa0dc45d690cf23fe2e6c7898b37067e4234868844d2502346403a910d219e1e3c8ff86a505221d9491793371c5e4fbc34390c11b89346656a8d1915ba432c98a8c6f01124e74a6f903307262eeca0a858b0b0e26fc4f490151cba372c9b48ee92822515c59f8b51207a41048248e2120323b9c5e18bb3243e36948968b4ca82b1f0c03a910d219e1e3c8ff86a5245e4cdc7178fcc9fef3a2408692eca0d3331c78b94dd0fa653a42f98a230bce283c6dc87c31cb6408ca10857b1c3e353c526861b0bf2187495b857513aa2f2c2bc8ebb0d4a3c4c59b8bf5219e0ffc8f59069247e4c1c14e83df051e0a5c14d8b9b137e459c56a878f1d6241bc8e38d870aa616146e48f5b23fe1f3c7fb903f13ba3fec4f4910d027e528450d94191afa485c11b8239234a4d741de875d21be252c99b941f27e637048e18add202a40b498a8e5d273a372c81993691dd25044a2b8b3f16a240f4a0a87cd1e9a0d34a3d541597360f541ef89372672517c8c88d8d01b22cb48688b3b16b25052663d4dd0fa653a42f985e72842293495b857517962cdc5ad8cc720060ddc5118a0f1b721f0c72d902315a637243e389d51d761f4c3528f1317ea433c1ff8b9b0f1e3ac43b28f5b0e561f3c8868d870b0a162409f89e9137e4a346bd91c72942286c4ee8237145e50644a58a4526ba3704a0f93f3202a470c56e8e5d262a2bdc6e5902b26d24e74a2c903328ae51247ff8b3f16462d4418292771d02487c105820d270a44f492c8b4d16762cb49c18ae920a9331ea6e87d30f9a50842bd94e91c3e353c2f985e70f8617e495b85791d760ffc8f594d9198e113ca4983d3070e0e0c740820b041a4bb4907834d1cbe3da4024949ea9271f4c35290cf22ce1e3c758906f0b12341c7fb8cd3292553a6a6e87d30d4a53a4a6e94210aea15e42bd8ebb10b63282a74d00329d144ee3e7813f242d32863e986a507fe1e3c7588f591eae1f3c3d18dfd087e1c348378c9919424f7495a8d4b0f86424ca5081c7296d4dee3de823700a20ffc1a98f312896363c8ec937b0345529e76f92aca96f52646a0804f1c0152ae8df8fc89bf306cc6a24d77869a3eb27bcc3cf29414a36656928ca93b3614a705421a9ba3ac4a1050dd841643727ebcf1b040e4a646c29174a84350843e64c8f9d12377a8c8d191021a4c3aa10c7cf284253743e986a507fe42342278c8f29ba1f4c3528fd7200649fc3e78fd706c6400c86794dd0fa61e3c8ff8c9d06e24344a10908d1a82113c19f949d027e1a945fa83ff0f863acc52691971eb63b84511879d0f3e35f45e5844d079e0f2468c91b721963614637808929c224dca6f8fcd0f8601d486791ff17360cfc56a87cf027e38bc1588b5b0db63de46bb8d79006a1cac3b187611de64bfc6fc4c8f8f7a323c028823701560d4c14782cb059252ac7208f5501fe023494094b70fa61e3c10582370d4a529c8db8f590be6113489d92e8a96f1f0c9438dfd296e3e2a940cc9d250137e66fc8fdaa9bf1f3c7cf8cad0782437c1a694de9a3308341058e8f006234647444fd7a9ba1f4ca4894211fae09441ff8ff7211a0cfca4e87c31d661f0c1c6838f292e3a0486ec20d24453f5ea6e87d3292253743e9878f0f9e113ca10908d067e527456a813f1e2e1a9486783ff0f863f5ca538a4d089a437479e80af066239b45ad8f21144644c4a4c909f1b0e3b9486e80af0f86508484683ff29ba3c5ca4e8ad50f9e113c526844d16b60cc479087d31e7a39b45119131213e361c352878f294e526486891c9027e42b47eb8b9b1fee0cfc5d690cf087610fc7c59307051e0f54984901b1dbe344472b8b230dc21b743718305060e4934a7392991f5a0434955501b87fe3da2772d2ef1ada35f476f8f8b260e4c2487c872b077a1d6c3ab8d5b1b3e395c3cf877725fe52326cfc3d50dc21b8c9019191236544c63e18e5b141e36e48118dc9203a40fc50d8a2f148a507c8e1902d1e262cdc5fa824f164638f45e5917d137e3b5c9ae93f315ba4c54a3c9448a1bb4374898844d07fe53743e986a5284242343c787c3294e3f5c5cd8ff70f9e113c19f949d15aa04fc5d68f1716b63f3417e8b231b3e09b4772901b209a0bc421c82ef188e01d46378d1122fa36743d193ab219607f41078e891b0a00c4a709187021a45fa6cec7c30fa63d647ad85f70be61c3486581fd256a082c1078d851b3a4a4c9b84d11949a283c6dc87c31cb6) (ReplayFast.packedGroup 6 0x38fc0ca8ddea9a31ef40288353015608dc720810129a609d4139944b1bc6068ca6881b11f3645ce21d91caa9a71ef40288e4102021f3ca7182c529a648aaa56cadd161652b2669d4b115a61f34526924d0fa61e3c35292851446396c3e38d390dea24dc6e1901d207e36dc8118dc90de21bdc227844d16b63ac43e7813f175a3c4c59b87651ac250845fa8b9b07fe334c3868bcb256a3d9c71c91731dbe09d4139894b235a08dc3bb85e71cae283c37086e31cf6286c8898a2f203629144df941f1dae470c9ae93f3206243628b9c7c7249a1f4ca10870d256a2f2c56987cd149a1e3c35292851446396c37a89371b86407481f8db720463724378844f089a2d6c7588bad0f9e3c4c59b87651ac22fd45cd83ff15d23d9c71c8edf04ea09cc8d687770bce395c50786e10dba39ec50d8a2f148a507c8e18af5205638f4a078edd299a4d749f98add21b245cc578912528924b8ca084cd38f9a1f4c3c786a5250a3ac43e787650cca0ffc93f872b1eb63d5c6c38dfd256e3fec13a90d11f9a383475887cf07fe1f4c3c786a51eb637f413a86652502333c669813f1dc2329c7ab92b70eca1cac16b904d2216360462082ff05de4a4c6d382f0a35b39c48d6905905ae3a22738c7d3256e3acc7ac90bb02ca36143238e70a9631f1c69c86f70dea1f34227844d16b649343e9878f0d4a4a1475887cf17ea1d94332906907fe3ff41a9834d065e0cac940927917961c3457494b11e12012402782b5056e3acc57e92ef29c637f4a5e843b250e3d64a5a8f4307663cec1df92ed044a484c7c28075213d3d0e3e384910af61a9488f9421256a293409f8a230f1e1d943328ad31d123d0c6ef91751c7e191c693928f02b23672a58c3ff0f8e49343e9878f0d4a199475892850f9a1134227834d25021c34a1092b5179641a43e7832b24f20cbc1a98ffd15a629345118e5b1a721bd449b8dc3203a40fc6db90231b921bc45ad813f175a3c4c59b87651ac22fd45cd94b11dbe46b495b87770bce387c8ce92ad141e352473d8e3f14364eac7fa8a2f244e42b452289bf283e3b5c8e191e6a9631f1c37b86f51d621f3c3e9878f0d4a4a1409f94210eca199497794e31bfa38cca5e843b1eb2447c65e8cb10af612443ee92b7211608949d58e3f22be4ab436a8d272406406ca58928f0c2e3d1a6ced2b11de952d60c9908b19723c928d6c7d31eb242ec3ce879f1b0a190432387df235a3574a5b92ed0392416269cc7cd089e11345ad924d1a7201441a994b49a7349343e986a50f1e1f1c33291810f9a113c2268b5b250a3ac43b283ff1a7249343e986a50f1e1f1c33291810f9a113c2268b5b1d621f3c942813f14462fd43b2906907fe3ff41a68325065e0cac93c8bcb25021c345748d9d1e12013c15a82b71d662bf4a718dfd1eb2387c2488f711a6208c479d927a9a6334c41d98f3b077e4bb468f4d319ffa1a946988e1f092215ec88f9421256a1e3c3b286651a6e341431c93709b3b49345ad87cd20d23ac43e7832b24f21f1c33287d30d4a11343c79285089e0d345e5942125021c3495a8d9d065e0c947fe9181027e288c5fa83ff15d23a5476f82b104e62bf493d8ff11c7e4ab43bb843f236e4a5490b92ed197247aa7f8c13f1bbe3fc474492ed2932461a74ad24d0fa61f1c332878f1d621a94942844d089e0d34940870d1ffa46043e7876507fe4bbca718dfd1c6610ec65e8cb11eb2447c3ee904d1c3e089424891931ee21ca43af8e949a7352d4024804f221634e48c087cf0fa61f1c3b283ff25de538c7b48dfd297a10ec65e8cb11eb2124482692b71ee20b6435087dd2156347a69cc7c70fa6508438692b5009e01243c786a5250a3ac43e787651ac2199476f827504e63acc74490590eee17e42f38e1f1cae42cc24886df0db642247b88d390f8e1d943328f711e1236140c98f4122a63c9494c8de923263e14394817d1a3934e66ef8e3f255a1bfc3ef8d390d3a52ba82cc7d31eb242ec6c291b6a2171f343e7813f0fa60ffc3958f5b1eae3b849408d871bfa4adc65383371ff609d474490d11a82432c708cc6f1f9952d63e9878f0d4a4a1475887cf0f8e50843b2866507fe3d9c71c8edf04ea09cca5a870d17964ad46ce8e110f8e508438692b50f9e04fc352878f0eca19946c2823121761ddc70f8e57092245747b8855305b2442c39490df1e9a422a708ce110eee17e470f8e572166124436f86db22ba3dc482c82df0d3e3a2497f8ddf0dfe4ef2708c7d30f1e1a9475887cf0f8e19941ff8f59252a46dc75d8e111d1152d63e7813f0fa61f1c3b291ff1dc24a0490b82d905ae52d485554bd8f9e1f4c9778dfd1dc23d642fc906e9a3f08946915371a0b2351a8c3c1b9034549ee3e394210e1a4ad452686a50f1e1d943328ad31b0a42ec70f87770bce15ec248949d1e8249ec67b8f429b3b3ac43e787c70cca0ffc95b8eb3252a42ec0b285751b0a3802940c7d32502341a826ce8905ae4bb2926c4510f9934469f98b2321b1406e0ac907f03453b9695d8d40a2bb1f1c370915c9ac318ec6b051318dc6395a99ed127261a351aa6ad4d526793c8676f8e969fb736146b2512d846e3cb2650c1651d765264759949d1941327e3de8dfd193e44b2650cc6f03f934668e38ed72832370c68c89dca93f37046e1894b126e014473294e8a58b1f0c94c92c4a41f)) (q (ReplayFast.packedGroup 6 0x3b7c5ad87d30f1e1a949428a4d249a396c49b8dc3203a40fc6db8a23204604fc5d68f13166e2fd478b8b9b07fe50849408f2f197e4a048aa8eb10f9e09d413983ff0fa61e3c3529285249a42349b1844d089e0cfc83483971a5e45543e9878f0d4a4a141ff8eb10f9e49348469363027e32fc1cb8d7d0eca1994226844f21ce4934151829507aa45543e9878f0d4a4a141ff8eb10f9e42349b1813f197e0e5c6be92810eca199413a82731dbe1134227833f2672333c1ea908d067e1b8c6cf8fad24263fdc7fd909f2196434470853399cae4ce47078ccf1e7a13c4277917f20de46448ff4e0f9c1e0ffc3e793630fa604347fb92a12215383e8bf80d1015e427c6c381cf2542383a873d0df21ce43e2697cd2f015e3f3463790cb1d1253549b24f2f97763e6c21f8ee1250e3d6472b870d179645f450785f90dba3cbc95a89bf143642cc574940f1a3233bc8d28dd127e6409c94d902f15ea2c2c9ce90331ffe41048248e2120323b9c5e18bb3243e49dc5a88b3f2742515c591916326d2372c8c4894b26f238a417382951a5d4a068aa87d32842199475887cf04ea09cc76f83ff0f1e1a94942924d211a4d8c226844f067e04fc8348ffd06a60d34197832b05624a0438692b526321d943328edf1d621f3c09f87d30d4a1e3c1cb8d7d21be1ca49098557213e43e47fa82af1c7e00c49568e8925414c667cd843f08763d643678e1f1c7e4c647fa8d2ea5431ddc82c4cbf96b60ffc8aa87d30f1e1a9475887cf250a49348469363149a1134227833f1cb624dc6e1901d207e36dc5119023027e2eb47898b3717ea3c5c83494e322b237f465f9287179645f450789bf14363b5c8d2935d283e4fcc813929b205a4a8456a949f15ba4c549ce915f1f4a0ffc8aa87d30f1e3ac43529069249a2fd49428bad0f9e04fc227908d26c62d6ca718dfd22b232fc9438bcb149a288c49b8dc322fa26fc76b935d27e6407481f8a0f1436469472d8db72046507c813929b2542457c78b902d15aa2b7498a939d067e11347898b37245d3e967d28f251aea4a7c112823102c62d6ca3c934d2892063c5918d5901763c3a917d4791ed25124a6a918505262c8c11280811f0a48bc068515f867e466ca4f8ad5089a3c4c59b8b9b1ffa0d3419790c125da08949d58e3f22be1b54a0e930f21b22c8c04086bb23263e149848c93287d4a8692683ff22aa1f4c3528dfd22fa4a1c3c792851d621f3c09f915929c632fca5e84f10af642349b1844d089e41a4332849125664a8424887650cca32fc226844f067e04fc352878f07fe3ff41a6832f0656447c93c93191a5e01d47fa90ff1c7e07a49018d272426502494752a19ed24d3495082c9052a53548c294b51ad23c941128687031e46046ac8f85245f0414917531987aa0f2c1518ead211645fc9d58111263238fc7a453638fa64adc7598f5904ea37f2755ce3d20653f6e84d8fdaa2ab11443e64fdb9fb642ea924c763249148be6498dd4a93f0f541658ef8a9630d4c3e654d5858e0b34a6a5017a7e6410456e904928f2405a677ca23268a4d7472e93d919dd53460998d44a49b493475887cf0fa61e3c3529285027e1f1c33283ff0f9a5344801837106de47fc7ab8ee121a24adca58924d1d621f3c3e9878f0d4a4a1409f94d120063d5c95b8ee11afa1f1c3b286650e56361c5e591ff1eb649fc1e483cf06de0dc43e68a4d089e11345ad8a23175a3c4c59b8bf515a62e6c1ff949f245e396c507901d207e286c5178a45283e470c6dc90231b921f3c09f8bad069a489c86f8f9f056209cc5748afd205e2bd4585939d20663ffc82090491c4240647738bc31766487c93b8b51167e4e84a2b8b2322aa2b749f9935d1dae26fc1148eab26c548be9178049009e350465e839304e63a248db90cb0322022487b4cbd8f9e04fc7cf8f69197a4c3c90a904d1a7148be5698e5b1446283c80e903f143628bc522941f238636e48118dc90f8e1d94332878f20061cac6c387cd21a21a94770922f16b63c4c5cd8f67072609cc5dd915d0dee3f3496e8b2321b24fcc9ae8ed7137e08a4843923128b235028aec7cd0d4a1e3c3e387650cca45747fc8e5125ba3f32a58c7bd06a6495c8fa9207261e3a241398f9e9a7302248654d2992c651ac286850b1a514b7678782ff22ae4b729b1d23126c553463e6844f089a493475887cf027e0ffca6887cd149a113c2268b5b249a1f4c3c786a5250a396c5118eb10f9e3c4c59b87c728422fd43b2866515a634e437a89371b86407481f8db720463724a588cd300920144027894b22161c345e592b515d2411c76f82b304ea09cc57e8eb31d1240bc82c87770bce395c50786dd1cf6286ca078e3d145e3b7452294cd283e4d748e193f315ea52b2823c3ff0f8e49343e994211a7219943b2878f1d621a9494287cd089a113ca588cd30092013c885870d15d24ad45e5805112963c245698a4d1446396c37a89371b86407481f8db7204637243788b5b175a1f3c7898b371ac22fd45cd92ef29c637f4a5e8f69087632f49438f590af612446b48cb128be413450792b721121a1476e8a1b15fe533481791a526ba507c9f991c315ba4c54578939d282240cca2b8fff167e2d4493b921f17664e14823925920922d347108b3b20322cb47739383178641545de925526d21d6c3ef8dcb0c9a1bfc9c994bb13aa) (ReplayFast.packedGroup 6 0x1e642ab929d22ce3a2e3b287c6a2cf1f4c2f38f570d664de294ed29d1ead4d8e6c281591f1605dc09f81a29ce311443e65155a49a1f0c3cc85570c6245549808e7126c615ec2bc90b3235e4a5a9b1d24d0f86455431885e7291939c692687c30c621e642ab915526020ffc738857b0af24d8c8b34e71a49a1f0ca489154a6c74c1c41c91eaa2ab1f3422887d2a49b49348aa93631ce21f329b1d3630f99495e3e98f571eb64adc8db53638f7a0d4c02887d30f1e0ffc75886a5250a1f3c09f823726c6400c1b8836f1eae3b8495b92571d164dec6ea8273058939c68aa87d30f1e39c480192f11b7e3d5c95b8f5b221a3ac43e7813f1afa113c1b783710bf250842748639249249341ff908d21a235047bc8d85046e5274859865d23fe4f942268d10a7cb3e7c76f93e51ffa1b2c7879148a7cb1e7c3ce878f27ca1b3499b914b1ea14f968a493e51c253de68aa87d328421e3c738900325e236fc7328eb10f9e49347ab92b71eb6443409f906907fe46dc745820d1baa3de41398f9f077e47fc33283c91df1452e3aa914aa7cb38fc76a52f1a2aa1a943e94e718f9a39c497891550fa61e3c9f28eb10f9e113c09f924d067e50842748639249241a41ff8209041a0844107820b1d1237546ab8ca704e64fdc21f94bd29c615ec1df8cb329c242243268d77091a469c33287650dea526c73c946d1d2e351c7e78fbc9aef3be47bd8ead019235da738d2f122aa1f4c3c793e5284213a475887cf1ce24934846863924923c5c1ff90590bf240b476f90f90e1a1ddc837917d2166395c24691a729c2422437086dd0dbe1b6c32693c50fbd43e68aa87d30f1e4f94a1084e91d621f3c738928520b217e42f392f1089e04fc926908d07fe3d6c77091b71afa485ca4e91eb21664c1c1ef865d21f20d34885502d8fa61e3c9428e5b144613a482c85e7141e36e48118b5b149a3ac43e7813f175a3c4c59b863924922fd45cd94bd1bfa15ec2468f5b293a53848448bcb22fa081c32689bf234e38fc8e3903f143628bc522941f204e40b433287650dea46047b78e791b0e464c8a486d5214e02fc7fe8f0ea05b2b548e1902d223e2ba4a49851d15ea252c5858dc1273a3b5c819935d1ffe405aa49cbbd0e2a524a88fd11f0daa349c36f86db278a3bca978d42109d245543e9878f27ca4a147328eb10f9e113c738813f249a0cfc31c906907fe35446268c4f00920b34018919b1fb64fdc15786650eca17e41ef92f11c723ff41a68d070e1a1ddc859919d293637a29f2d1550d4a1f4aa10d24d28421ef49f291550fa61e3c75886a5250a1f3c09f8237253e400c1b8836f1dc23acca698d40a53f4554a10924d26c61f32a69c08d03f94d8e1ff87d30f1e1a943de93e51d621f3c9b1823700a202ac1a9844f25d6481c7a9808d29a61ef41a9823700a209cc13a8d4528964a7aa69c44d29a54a7e8e48d40a84350843e64e7187fe4d8c622804f1ce150868aa87d30f1e1a949428a4d2842400c93f8a23126e370c9268eb10f9e0dbc1b890d1211a350403a8cbf137e3b5c9ae93f31d6604fc7708d7d141e2f2c1e4844d089e0cfc5fa906907fe4a7c5ad8e5b126e370c80e903f143628bc522941f253601d465f89bf1b6e408c81387cf0f1e1a948018ee1175a3c4c59b8f17173619948ff8ae9205e34445dd8f9f04e62bd4585939d20663ffc82090491c4240647738bc31766487c93b8b51167e4e84a2b8b2322c63c3c9b483531c5e372c4a586dd1b414a7ea4f8ef9253e5174865808918de37547e683bb05623e7a65fc22928c534461c983bd21be46141a68f68a8430ffc8aa87d30f1e1a9475887cf250a49345268e5b126e370c80e903f1b6e288c811813f175a3c4c59b8bf51e2e2e6c8348b5b28422b549ca8dc9137e3b5c50e91a5283e470c8168d1122aa3ac43e78cbf04e61f4c3c786a5250a493419f90692842466c744949f04ea0ffc8469363089a113c09f83971afa432c94091550fa61e3c35292851d621f3c09f8cbf04e6493419f90692842466c74483ff211a4d8c1cb91f51296432c71f8d7d15aa293449b8dc3203a40fc9ca89bf1dae28748d2941f2386396c6db8a232046372476f8b5b089a113c5d68bf517364c1c5e58cc3268a41642f391550fa61e3c35283ff1d621f3c942924d211a4d8c65f8273067e41a4a10919b1d12113c226930717362fd45d68a23149a2d6c76f8e5b126e370c80e903f1b6e408c56a8dc9272a26fc76b8a1d234a507c8e1813f072e35f48658e3f23ea252c5e58cc3268a41642fc82051b0a3c5c816949f1e262cdc507935d27e62b7498a939d1a2a1ddc885865d0cc642cca078f412112462494c863b1b964da4774941128922c8c0408ea10d76464c3ee86d71d96356c3ab8d3e9a2b1f4c3528f13166e1e3c5fa8f5b1eb2395c9568d150e1a17e436f86db0dfe4ad485994791e82512494c92ff16461d5c04086bb1a454a0677c929f0776375404494991e4934465dd8f9b087e4a1c5e5935d27e62b7498a939d20663ffc82090491c4240647738bc31766487c93b8b51167e51e4a2b5345a2aa1f4c3c786a5250a3ac427884ef20de3d5c885865d1c3d330e49b8dc3272a26fc76b833f23362b542268f13166e3ff41a6832b1c26430491386dd0dc6330c1dd940f1a8a462403d934506263442a10d1551d621f3c65f827504e6))) (q (q (ReplayFast.packedGroup 6 0x3c0e1a4802d1e053b6e76d87c29ee34a647c053738f8e0f8c6268c4f26e53bce16892ec9c1b1f0c04091f31dc936a60278e629fcf3f9c6a24fd7834a41fc6f18d6180fa46c27aec0811eb952861ff917ca9c71e4483787869db7179c3188edaa983056485e87c0a6c71d9c7c554a38f8205641ff94a2994308a40178f02a63b0ffc98e4fdb87fa45f2a6bc2291d12497c0918e80a25b1f041ff805122593f9603e8347020e03427c4c5df1f11533680e87c113aa2774a665117942e4694518911698d3170c0d987c0a8834a6495b8fc8a63b4c0498e87be9b331bdc6cc53479a8a3a249a350059b8640744ee941914324014a2094249d630dc41b790d0a2731efc2ba91389b2b125c3b285a2a9b31f0477a8ca720fd51b637a946c9a733acc7448d38a8734024a1c501b94464712a1ac7bd011a50d2991d3231a81363e3de894d22a240426fcc4ef2175536e79494da998f331c3e1512f85b63e528e9c9e713d2474c3df8f2b0f8244bc6fc51d18f8e0ce48e851d983763afa8f6d1ed0f8d528e0d4910d8092398a803c2e525b5404e50787c31446396c809516b975a45ac3e754259b8640744ee9419202a3974a128a0f0f86402472d9006a7133cf47f1524d892a469a64fc2731efd4c0698087d3193e493480186a524fd493698087d3193e4934352928ca49b1f3c98087d3193e49341ff93892602327c3e9910d0d4a49fc2f393db240241ba9c4c7bd00a208dc9c486a5250e10fca5191d901561f328ecc7bd0f9e47646c780fd1bc6391e74d82731f39485e8599490a21b3cf43e78c9f0c624c043e9924d07fe04fc3529287221a37f4a518ca7242e3b7c13a8e4726021f4c64f86a50bce13bc278929c9c8f1ef402882371bc64bac7208e471d36406c7fe8e3f011a354470994991bd25364a7485751b29327e64f87cca53b1f4c3c7929c993f4c0464f87c31d621ef41a9924d0f9e0d8c634934b1e6209d49704c9fa6023ac464f50699b0e4b12663d49724bd431632390c4993f49343e7836307fe327c7c587c30f9e04fc227924d198e4c043e98e6d06c6113483492b71fca4434a6b833726960ffc6fe827521a23f6c64f8fcd23d65264650807518de4d8c0fe92992981327e92687cf06c60ffc98087d31fca04fc83487770d4a327a7f2d24d0f9e0d8c1ff8fe51f164c043e99069249a1f0c3e7836326960ffc98383db07ba1f1c2fc92b70d4a1f3c09f87c3070a0e2c1bd8c9f29c641bc38e82751a9215ec2488f6f28a235027f2c3ff249a1f3c1b18cc726021f4c3e18ebb211205640b290690bf24adc7ed844d1cda1a94227934b1fca3d6c38c871b20de1c3438e94a11dbe09d41398d4100ea35843e18075256e113409f844f18de3f5c74480491b5238326b0d0d10d4a395c7d38e3f0d9e1bfc7e6833f068a1f1c6b084911de63dc469d8f76a9434adc3e787c329c60ea41d6837d07023a048268f689b530b6c8265069998e4c043e987c31cda49343e78363027e4d2c83483ff217636143238da9221a37f4653827521a252dc0e481fd294231bc75d909b1d0a3bda6d4d3010fa61a943c78f589fb749343e1844d198e4c043e98e6d0f9e0d8c09f844f07fe3ff41a68fdb256e535c21f843b1b52538c76f82b104e64ab471f93ab0fba44dc7ca81b91d12377c0c68f8a9fb70d3492687c3089a1f3c1b1844f20d20ffc7ed8049009e0adca7190ef1d36089488d8eb3065649e27edd0690f9e49341b187c326963f6c196927921a13f6e09f8cc707fe42ec6c286471fb638043e18cc726021f4c7368ebb1d0a49343e7836320d20cac77b4da98f860ea41d683af21de4bb48458225223636a2663d301249a331c1b18eb10f9d512e0928f86998f3cf49808cc71d6231a63de835300a208dc8ec8e41249a0ffc3e7844f027e31a413a944b1e9a3c92634c7cf29c60b146348e9a9e9b0f4c1ec87cf0f7a481c8e58e9b1e99331e9808eb109e24c043e98cc70bee46bc8e084ef249a0ffc3e7813f1f1641bc64fc7cf1fca0dec7708f9a998f13bc2789301198e13bc27893010fa61f3c3528c9ea38313a427784f11e7a4c048e08ff51d624c043e98e1f1a9e526463787c300ea4adc92683ff089e0cac9b1822b0be61f3c09f85f7235e4adc7f2906f1dc2329c87190cb03fa413468d4ff589d24c043e991c10be641a43e184f11c3e353ca4c85f7235e4adc2778f3d249a3fd471f8eb10f860ffc3e78ef7089e04fc112822b19e21f3c09f8ffd069a535c877843f294e3e62678cfcd1fca41bc19b8ee129ad346e0c98e5ea6c71f3c09f83ff064e1f3c3e18f1b18c208347448e9b04e63e628e0c4ef09e24c043e986a5198e1f3c64fc7d31fca4a768378f569def1f3c09f844f02ca1f0c1ff927929323acc03a8ff51e36078c0f48ef718c20cdc1a194d6998f1f4c6f88cc6a2cf11443e64df382423a02890c3c3078a472a96fcdf125bd36566ca91211be54c0622887cc9ce3397c6518f66a2ab09cc1d3524da49a1f0c31885570f3245543de8e710fa64774980916720061c34859924d0f8639c43e985e722aa1ef402883ff253a4c1c3b28f8b0f8e1f349bc83530d66327c9c5529da49a1f0c73887d30bce18c48ee84c70f32155c98091550f7a01441ff929d0e0e41bc3e791c11ebe36149b18d011ede3dcc68d8d4719e216a46ab94b11dfa322a8b3c7d30bce) (ReplayFast.packedGroup 6 0x3cf411491f92671394e3e286471ca534765178a44a2a71d543ac87dea7fb4ebc9fe518793ce27a42e385cb0fbd49869869260a01b1f0c5078e5b2019397680a8e5ca52b17cc7b14ff19d7245847ec4e959b0e484c439872ea6e304cc0d28e1a9a0b05c477a4d37809206a40d152a1a5421f4a970c7c904ea4b829c1d3830f7d347e6c3811f1edd49ee08780d09a63376c73c50a5827242927e1c24d1f8533c667887be9e8f06b42e887bea3cf2d1c18c8b489b2b154c6ca5459858e51627a1c7c915d244f48174e198e66215439750dba1b61ef27dac37506f23ed27c1c1251f054b3679792cca6bf4d7ca1b4f0ba6be3c2c70c4eed8c623bb49c64da7836a1f72949c6b121a946b6084807d01a141ee3e38349006a41ea646c7cb084e0c7c7d94c95992a323470d5383892e3dba9cbc11d272d46e609091b8a95b1d9439451458f7e18c48a24e9784e63a5a915d22b076a0eec8e54f0d93d2279c51b8a392792185478653758f8e0f8c9ba4e7b8aae3fda751d2990c623a8c0694fdb9fb61f3aa15ca0d0f8628ac6e38a2329135224a155217a42e1f12823d23f0f7d334e1b18f24a8b309547bd4e0587b63812918c9d51af6533450e8f07234a2864736942a9eeb216c7ba4e6ba0061c1c73552dd88a21f328aecc551ac1493e321924e9987330c3df4e179b0e049c70b50f7a19e4e5265ec7d30e0e4e3aa5ad48d0f794a3e3e0849d0b7e379273ace750f91386e3e08ef50ff2386a63acc75190207fa930d12724c2474aa04cf391aa243c2901c7bf02b251f29a6d34d0fa550fe837938ea6131f4c355929ca1b31f4c352929ca69b41bc3c88f569aeb0cec6b0522fa5ee35127d2c4ed09d641ba8afc7c707c600d478853199d7210447b14e2984b233be6c48fb2a6cb3f148a48e0301a5460e8c18d449e933d246a354d598ea432aa03d40703f9383e95b8e0ea5431e8494488611ec1464692c9465a8ca2d3a707c41d1ec1445695b85e72229384685987be9fef1efc8598f6e9b3f179c3199092999f4c043df5339a5323f8a7ddc23700a2068a6b0cde31ac235128bbc7c107fa45da7b5c7c71ed63eea88ac7c304524452873c7d3235e49fa9bfc4bb09a23d3a9d7cdc3275d34462188d10a31346249bf87be9a5f3cdc7e48fcb0f8236140288d651d76056c3df4f2f887e1ea43e74d2399d633a48a8946b0f7936c62108db10fa535ee6bd89e7207e471c4e089bf104627a2802c7bf1d7605a2a12c7c70ece0faaa68d4d10f8134e66248d38a87350e4a12525fa4be1f0aa3bc7cb0dea51daa5bd4b70f813f1e7e387ca9b6736cc80252df8f9e04dc8fa8c971ad9336666c92dea64752649914ef79b663bda98ed31d0fa15146a2887c2a95752ac3e254e9a9d21f026eecddd0f7951d6a3a87c4a8f34bc43e651dd9dda47727edcfdb0fa13a163188e84a8c351843e150e987fa43a2a48d4910f89431627490c4a9c353843e24dd39ba61f129e7d3cf0f953d5e3e98f6310de3d5aa10d4210f8934fe3c287d29bcf15fc6f354a1a9421f429a5c36b26955236a4687c49fe707247f952af8d4e4aba9edc6a727b543c68788b469e9b3d34a664ed79dae4aa2944d2890fa5356e22887cc9cc3336c67087d30f423982765c4510fa151266288c4d23a5345662b8c5323a54c563e285e70c6652329a2ceb32075330e01a9076a503475483f545d9af2034a6d0d2990c663182717c60b2175458e75c879122c247ca7b3c0fb00e646c2972d2e50f89317e7b48c5f1ecd3a4e867824f1d261f2a6d2cda5169a2d3c7898b2520b533c631c8cf09cf339e43e554d38e0e4a22a05cd551e714ebe9d7940aa53f1f2470587f91ed146766c3811f1c2d523ea4787d29a0f1f2c3e180811fb23ec46488cab24bd4dde9bb87c4a02f3184663535d8f8a179ca3a511f9e1244da9dacbbf17ea4ed27cec7cf1f3a20747cc510b968e496a9e2d2ed1d3231ce9588f9498fb31f463981fea7634ec406b50f9841606947cb53e58f8608349f250f19692492c878502d889e1f3272ec93712961ef472e918913ce27a48938c69286d3d262a9918e9d6b1ef475a8d4709a63d22760c7bd093e13c4760505982b21efa7dec5e70f223d8a7e7c7cb04b641f273cc24f1fb1526e6c38f86a5674acc3e44d779af245fa959c3ff25654cde3e5833b00ee4cdc8d88fb1190646a2a5ec0fb20c9452e96092c31f314cde3e5833b00ee3f62688c07f1f714f9603f8f86a57f093495f4f6b90863daa8edc7cb08560c7c8ed51d9835247627bcc24f24f149261f18f04a9a3398c77a804929a1317677a8c5d1ac950867a0885f1e7d36fe40f8f92a5e30cec9a95197a32e1f4a9bdd2b70bce3a9a645cf4b020614aaa58d0d123423502a53d19308623bc2a66d4cd25513b4e3df86390aea3b4a678c7bf0aea39f28cbd28510e6465a68dd06f0fa53d962f387911ec94776701808123b94d9e3e383db26cd3b9e5a090391ffe41048248e2120323b9c5e18bb3243e49dc871cdcf16a53fd675c84231ec547063e284e926613d36a0c8f2b25513f7e2c187c4a817274c3e087bf137e3caca0552f7a5ee3f7a790c6d51e421b4a88dc4510f9943be8288d40a26f1f241fd82751ecd4eae7898b249c8f1f3c7238d449bcf17dc6f352ad8f8a179c8364ef7a00a4fca742d2991dda3ed27aece031dda3d7269dc255055d)) (q (ReplayFast.packedGroup 6 0x37066e08dcca18343043e35183a3061f22714ce290f95493e92787c49a73313469c4db39b6650e2a3fd47f0f894d7e9af87d0a48f491c3e14cd399a61f42a69d4d30fa532a665487bc9ddb4a647764ea38c663a8a7decfbd0fa53fc63c78ff0a373071c8dc5417a82e1f1a984ccdf2611344668887c299b317d466c54518c62514274fc0b51d3d4cae99587d2a14b071c8525399816e4e62707d0031c1d4ce679e9338a1d343a43e8549fa93e1f1a8dacce52369499e4f3926713d13d16a8b87d30fa211443e64fc7892a1a2c3448fc6aa2f545c52687c50f9a3d144ea8d7b0f82522472e8f452912545c52687c50bce1f344ea8d7b0f824544a668f452912545c3e285e70fa252442bc92310bce13a485d851921c2485c88d8feea46324dc6e19231256a4b747f754cd929a3704a6695191b16507ca92951f272624dc9a792012a5213ac71790e09cbb1ef44a594911b8215eca6692312a32287479e84ef09d239746c589bf283e3f6c88b8a0d22f21f2c9a7927ea40313b490055298c62179ca948f5f0c1a538aa94cfef216539764ea8d7b0f7a252c2748dc11cba5334a9455179e8a1f1452685e713aa35eca4486312a2e342c3579217216625347af8dc1299a54646c5941f2a4a547c304952d126e13b42ab9102aa2f522473992011c3939ee3df86311cf548c64ea8d7b299a546452692312a4d54b64ea87c10f7a25348a893929cbb24dc6e18e5ca91327546bd910f2a3229346c5941f2a4a5224a8f4f458fa23d143e2952d0bce47a427684eb22364d328efd34b1f9d3d163e285e72a5a15d47a2901d207e293449b949123be545ca8d8f4d2a5554b63e285e7149a27048e3903f1b6e54b43e285e71fda4aa46e08dc3129a470449b4fed8fa227048e3903f149a54646c5941f2a4a547c7f687c51e7a356c32187bf07c600d42f39421217a3f2c83b85ff0f9a3cf42f390d11a9e4a4c85b4fed9ab61f143df82290bce3fb43e285e723813fb68bc87cb209e3fb435290730f9a0cfca4280e92a164a727f6c7bf045224dc6e189c11fda40544e9920303a2518c3e6552d941a286c8128d8b283e445c9548dc11b8625348e089369ab71f1432189c10f7a25348a89189126e1f1431985e71f9613b42758d5b269938de8128e36aa57362ca92941eaa53547ca8c95269fb7400c6f88fdaaa4f507c6c54e379c6e362aa92ca1d2349548e5118e5b204554866e0901c9f9f1f2c6ed8fceaa3f287450c8f06aa3b288c72d8d1c9e174f24a24930d1e154c1626d87a726093be612b8ef8aa37288c6db90252046511450d55199b6e287481255178f7a25348a88edc9eeb3dd43df55158f9e0d8c76855139d72108469f5059a6024162a88d299291951fe2bf8efea0134024a3f507192c615144b04e9f85ce3a7a981d3030f7d360e6c1907101ad50d63de83532869543e88d87d0aa1b1584727501b809a3902a3fd47f2035542e20d8fcca86b1ef40289434aa13325c74052a5a0ba4a92a83d11b251954166c290ba9b7f1f04201813f267608dc0288dbeaa07433c3329394aa031f4c35287a31a7d53fe22787cca9fb3cf47f151cf8f7e09541f191cea9f735e401a8f6ea6bf0f740ac8f24a46704947449232a38b4da48e2910926bd5196592905d28c953e63de849f0c8e436aa7bc7d30f8a13a473654f59d7615d4700521597762ef43ae921513ce27a4a24926127d21efc2e494f3a2461f026dacdb50f85334e1fe8cd2a6271f0c0409312a9e3160c7924e798f920b4c7b450558d661f4a934c633099249a29d1d3a315d241527e7c7cb06923f3a992d3251cf14cee3e0805108064782854c7d30d62465aa75c7c51cca4c043e04f658f423d927bacf751eed316e6318c5b234553be18d831525613a9e3e182291d4d510ea2187bc9abf37c43e9524781023a82922c7bf19b6335c3b2944d89223fda71ccf3d1e7d46d667691b4a6231f4c3529286a05f2ba43e4902b205e4f5c8e14e9381fa011c07c4ed785a63bca651cca3138218e43e2516781fa00bc06e4ca399461f4c8b387d09947328c35287cb0d663b5c6e0894b25e21f22651ced70f9a328c3e88e930f8a1efc6e0894b0a0e140494c86330f8643dc3e4808101560d4c95d92f11dd63c3c7599311274a534c3e750f78f964ea43c790f69d2718e43e24ca38f923b5c3e68dc1129602ac65187c718963114283850106a63c3c9d452e18f920d4c9704ca39dae141c28087cd067e37044a580ab0f8a18cc31c87c319461f443df8e9327524e52651cc4b188a020478780e91d493a3617187caa5f703ec97d50f7a1ee3a32959c7c925660d4c0288ca31c7146f63e3803507c60cfc78854ed8f82274c79593289c6f445ca0f514d9e5e104c7b04f4f8a023d3a7b6ccf319f23dda861c3f107f21f729d7d3af1b954dc69b887c0a687400c79784151a7d502ea0590f09da31f3c13983ad1f393e0e7c187c2a05740ac5748af4a1eb370c80a4ca980a20d4c7aa53658f9601f418b83471f5536663e883e31f1547863e0813f23c150b6a1693f2a6532774a0c4ee18d4a3b82988c7910f1e4c443e187cb023e376aa30c7c301023e04a309328a5e34bc43e654978f8610c4a4b4e518f9639446cc9364a7173cbc3598417271548de91b8de319523eca645cc8b01ad4ef62ba8583263e1efaa57d1131a8951561199454a3f3) (q (ReplayFast.packedGroup 6 0x394c77e95051a5e1ac47188a2323d653d44ea8c5d12963d64ab28937009e51a48158f2f276650e4a9391a52276547c574941f192a55bc1bd902f1a8a532c71e8c772a823acc506934f26d245b45ad9574aac71f2498087cb0f9a11443e985e70f223d5c76587cf200611343de80ab06a601449789563271644eaa37d3031a0251ba8b9c1590f9e0ff479283e107ae113c8b99570aaff02346388ddea9533cbca548f9c991b1f4c3d193109a770b1c69d556faade0ed488351859baa461403e8c8ca6174c2c596557d8fa6179c9a64fab995e3eaaabdc7691f1555e6044903aaaef3394a05557596562cdc81c5573a44e0414818556fa20e0eeca2f5209a4aa50849048bbb177a3b341de956eaae3113c0ac83fd22763c941f0922aaadf056484592b122ed548e6db90252a4628346bd4d9fa16e3bfaaadd2552842364caad52fd926e363a930d26126d1550e5dd8bbd224a0f04a1b5537aa6e443aaa2d02b1b9a500c49b946926622752a65d01d13ba532c80895452a85449e893930d25f93e3616b8f8c9aeb31546298c4d015635d2967c237259e367aab6d4591a894f3601a83e704a24f32864d2b1219155ae5158dcd2ab2500aab4cc5718aa44f2672cce319ca4b8a675cceb19da4b8aab3cc4d189e44f27b2c7d30e0e3d92ab2c7cf0fa63d6484c8f2f194d558e3de8e41089e48aaab0c7d30d624d32aafd06f2a0155763e985e721524d329afc7d107fa0d8c9af54cba996370a97ed2fd23a53ba65698f1f1dd2515aaadcbbb177a49548c5875b227d556668a9436aaaf434487f5555aa0a1efaaa9d545145554ae3df89bf224e54aa98bc7d30f424c5aaa8c2131ab1553e3e987071c3a3d92a23d44729c555369d18b2aaa97277490055499cc242caaa3c5e70fa554c65119530aa8b37348b29402a1471f1c16690a2a5bb500c96e554394563c2a798c7bd1e6250d46a04dd1964a519a6d1d41128ad390e3e586a51c854b765118a2b25ba368c6e85541a8e24e82a9fcb4706422d22785d32d1e16538a881cadd2205369e5a38b4928160c8418c8da6aa63500ca98553da806511aa9dc31d23a5440e9189102a35f1f4c8d7928c9b472834a004fbd8fa61c1c7de4f239e462f2c6d151b79d1246da914c3e3067248a2924d2490f8d3b3e76784c10d9a1b22a9cc7c120b24cea945c6ab0f1e4a2aa9bd1c10c8e24dc83689c11b853706a908dc113ba27044ea864720d950c65118e5b286154d6a3495338c8e25329d0d46722e24e8291ace5b246954c651594e3a9c6496672d932ca2f31f0c5079178a54b4a9492c552f9e5e48e2926c7bf0eca39f4899924d1a8d54563e783fb2a2950ae52687c10f7e448c88794032856538a721ce430f95518e31892c4a87f50fc3e954d598aa314c62692990c62497a640cc8129a9480e8c691d2a02b2b74a6652f39b0a190c9798e449b07380c2818d829c5f38bc3e551398f7e18c489c550ba6d23c2c829546595be3ba2869c7c50bce434a952d2a528c941ce22887cca8b351643e354e5992e539283bd3d10dde50ea85ecdcb28024634a095097a12e1f4a9e1d3c320753f7e0b38fdf0f814ea637a93a8a1231efc0ac83e3212150865dd875b177943163e98e1d232d4b8e97187c71e2e1f2289ed13d0f9154b6a96939ca13713a484d87c10c8e4314a6087be9ab71f1c6a28dd521454aa66e194ed1381428e19f90a2a45b096c9164fed9e5654aea349400a32b46543e14f4d8f862d1c87882f9232b082c8ca4e3793a638daa8dcbad1dcd49869309400a2074e84a96cae915e1342e6e5936898f308e463c908b069a46ca7edc7bd06a6481a8b5c3f31f293be63e382c71df1438e3de80b71ca94b5e3df8765270547862ba8ebb23c1337e66e8cdf0bf252aa743c33b1d0d4e7e6c28f40a7db10a49f65109996644226e1cdc328324e7c96b90f49f1b41fc7c68d44a0732e6c59f90391ffe2eb459d90e31dce49dc5dd8bbd224a45ac8b48fdaa9c728343e1932d27e63c5451194009d971c1c76587d2a14700c48514f6b8d664a229b0c66126c1490e9218f6aa2f3511c72d932c9fb74964a048b4c9c5f0cec83e55299c3a4a22900d41922ca40aa950ce1d25414d3ea0091651b953b8e77187cca7271f0c21892c8aa3f0dbc13a9158aa4b1f3c1fd8f9c9a3340ac68c894c9f8b1f2c3cc8fc49b17362c3df4ccf8fa252846674e7f8f82160473f4e7b8f7e1d9473d4ef39de60b6c744504da83e40ba779cef32099362e9d287c2a2133cec65894c89d7b1f2475e8d40a70b548481f8b9b164a288c8158dcd1b96469451593f3283e51c456e946715e22cfca08903916563ffc8718b3b24ee487c9c2925928ca2d349e88f3922124da2a8cc7c50b024f627d4d0f5280139ee2488e7aa36b46d47d452dd9446396c515948aa1c3179c88d934ca0573704a0c939f25ae51a271bd52113ba4e7ca7689c128d13b2676487caa1af3734a0194f393823caca7989be9d9319943cc8ec921ad36e66dc8e36aa4f371ca1c9025234a549a76ed5211db94e8658693a0a8af2c34a2b539d961a4e7294dd29b205548c694d8af6a387470c81554cda3862bda6e8ca431ba14fce52193f29af735ec50d4e5d9af628726dbcd7b1b6d40fe81f8a1aa87340fc50e4dc7a07e36da8c4d1891b8d372e8c48dca9b9b462450c4dc39b86373280ecdc32039) (ReplayFast.packedGroup 6 0x480c9b45347a31a4622abcd5791a8944be0dc912e98d3315c6349346a2ab3a6c8aa8d449dd3283c4df91890f86396c9965577aace55da904d1d328613dfe6528f7ea63f4c7c3e85093a07e40927bec7c707b6095c1638f7c98f731ec6a24d119a221f0a967c5f30c8648ea98fc3fb263d4e86a3393a12ad2559c9c0932caa5b274ca9687c09c37396ca45555f8f1e557aa96c7bf137e3cac7d454779bd251da688c20d1a21533609b9406a6bf2e849af5259a4b2511c8ad9188a18f487c8228e83175949967129264a553407495454898fa61e8ca4451a59cba46929dacbc3173e2ec49da54898d4a3d629dad21f27694cae3e987a31c3a4caa916d22d0f8d4db6166936c9e6309d47cc525193ce27a492891d3036e4aca970c7c90f7a4b84798533ba3124cb26c9cd931a8d45968b28dc2a4075004901934eaa6f2d2488054a1863a5282646d41d021a489a959c31506361f728c2c7cb04b60d248c25173a1e206e46d3504381fa47ba9ddcd792775533e3e9879d26213f6e3de80ab1fb54576629915ca2cb45949944da79b4e3544a674edda056459476e4cd9973e336275dcebb2919533e5a38b4921e20c8418c94ce9c772d3471d5063a0c62f0287ed0fd20854d7e87e8bb4a43f487c8214cd9a43e2ed2779cb4116a540de59f9036a0472cfc5a94dc79b8e408a812cdc7204936de6db9024a0932fd48244e4b97ea392a80ccbf520315596a479564aa931874aa452f38c8e4bca919cc4f2465367e6cf87c4aa5354a43e952a1a5421f4a7b5cf6b0fa54ea69d487ca9cf7335c73d4ed79dae3bca66fccdf0f8934e66208d38aa3f547c3e751899b9a46228dcc36723714c2666d930899bb337466c5541aa821f226e6cdc31b9952a6a548f9aa24f449c77b5551834e089c11881052aa15066151917e9d973b2c3e84edd9dba5062a50c6eb281d558e71e90349d971f34228844f089a1f4c5fa8a4d0bce1e445e58f5720063b2c387870d0f9e0ff409f87c92ac6448c0ac94a126be3c943e38ad317364c1c8b992b521064acc9ed93dd191a4c4435293012a06367c5118f2f0f3a1e7cab289c12a6e275499d948916b644ec8e39439234a252cab790c7283e51a48e1953115ba5334a968e1b0f9e056499d894b13aa4c044e08ad30f8e448c2f392cf212624dc31a905319fa48247748f1f2616546a70dce1b29b2506c0ba817318fa31d419480d1262a1bd42478cf91e3a49a2a0dc7cd08a24acc9888f2f0fa6179c3c88f570e1e1c348018ecb0f92558c8b992b527b6367c3528c8d29421f1c3e783fd02b23c9409f941b1c365364764817502e631d483552b38f9a11443e985e70f223d5c387870d20063b2c3e4956322e64ad43e783fd02b23c941eb94a115a64d7c8439123166e2f2c5268bf5089a113c3e58b252566252ca908dc11b8e4804a1c90251b924214057832f06622d6c70087cd16b61f2422887d30bce1e447ab90032ac652845698a4d0f964acc4a595211b8e3b2c8b98dc1240250e48128dc9164a1c3c38692b521061f3c1fe81591e4a4c1c3e3935f166e04fc5e58bf5089a113c77f91e91b3e51d499785a50b5616b44e086b1252642a449b86351bba3d64ab285ff234a1bfc37e8f2f0f3a2834a0f8ae91c2a44ec67e91c30eae3f54ab78e3d0d3a4e12700c9d51c024b3ca828937138243d4a018f07283e470c71e90ad087607eca2f8a232a62414c8818add207142b65699123166e1f3c09f83fd2276329ca8f956f215a3bdc506910315ba402481c4e01815e2b4c52695211b8e50e48128dc90f960cec5929307210e056489187cf027e0ff43e987911eae1c3c8018bf513aa386c0d3817502e605dc4e0946928063c1ca0f91c31c7a3804797843b1eb24ac470e94ef0f963f940839365062e4c548678fad19f2490aa77d07f229653bc168900a9c031f3c0ac8e01027e4bbca8f82b315d242b457e93412856519c56e94292ae940e681c8f1f165542163e487cd08a21f4c2f387911eae400cab194a115a629343e592b3129654846e38ecb22e637049009439204a372419d8b250e1e1c3495a87cf07fa056479283d726be2e6c3e3908722462cdc09f8bcb17ea1134227941b1b0a4b3ca829085210224dc4e0954508764e2ca29908aaa8b44ec653951f2ade5514783941f238638f49408d9f0b56352c35884d7252242a486d90ad264e419c50691b116b62ba4a1d854127094a06a5189d5126e252c0ac91230f9e04fc1fe8bad17ea4bbc89d8ca72ade3bdc8818add2502398c78482b315d2436c57e8af120ce5044a0e8b2b16b63b9a940c1752501506e95987cd067611443e985e70f223d5c387870d20063b2c3e4956322e64ad43e783fd02b23c941eb813f089a113c69b941b0c8e3bfc6cf9475210216ac35884d721b63d64ab2932720ce3cbc8d88d451fae44eaa0dc7cd067611443e985e70f223d5c8018ecb0f92558c8b987cf07fa0564792813f089a113c70d817502e6506c21d938b28a64ac2a0dd4d900fa475406e941b18e93f5e1dd90bea5671f3419d84510fa6179c3c88f571d961f24ab181590f9e04fc1fe870d0e1e02ac6df8fbb256651d47eb51738f7a02ac11b917306a6482aab1c7cd08a21f4c2f387911eae3b2c80187c90f9e04fc1fe870d0e1e2f2c5268bf5089a113c3df89bf0c624c048e38b252ac64ad490b8e6d2922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b2c3e0907323ae1f4c35987bf0f9a3cac4df8d190f96477431885751eca1f3c3e383490f92179c3e88ad513a6293451191a5283e0cac227844d06623e949c59097255a4264a489207126e36143de894d201e4bac8a892692a163714a32922b1eba4eec06c4f5da2a224dc3e28ecb0f8241cc8eb87d30d661efc5ad85570c6215d44df8f65175a1e445cd8b370bce2b543e389d3149a1f2c5928f5d220640a47798fff24ee4dbc86390491c4240646cd904329254a8e4e987c125524ca49518936a6f30bf48f85073a3ae20d43e651d78fa21f1c8eb87c51d961f0483987d30f924de43de8647257a1efc1f190e70fa61f149bc87bd09de13c4352943ea1cf1f1432387d30bce51fca8c94c11cd6439a839c4510f9950b63e28ecb13a627044a594691c6e1efc3e08a4d28593de66c292eaa3af475c3e8542d944650b28ebd1d70f8a3b2c3e087c90f964bc43de8f790bce38b4383911b209e4a828ebd1d70fa54af63e28ecb255a1f027bcc7c90f9e0fec3e587c71ef21f3497887bd257a41cc3e952bd8f8a3b2c3e08647257a1f1c8e092ad209e1efc63a803523e248fc1f18f050f7e00d43e28ecb0f82191c1a4948d284e54446ec91d5266642d48e753d5a7fe360eaa693d727f13f063e58de91a8e3f046ab8de31b05461e3e5918727a942ae8559524a30f1bc48c34ef3a2023bcc8934cb5996a1f72785c6310aae4e3c38c94faa38b48ac6e24d93a2224f5289fd13f1b253c363708e50a61f4c3c6e2c7cf1ada549409b8dc4a82724dc6d951e380fa419406c929923c53dde3df87610b823dda67cccf90fa137ee3878dfaa1db1c348764fed8f7e26fc7f65347a65a4d1ca09932ca17b288c85e89d30f823c348e252699446274c3df89bf24d251a47855413a9c6504c8c4500f8f7a25348a8900ea98f366ca638e83175a44726ded46929c53c8e91c8e4698cb319472f547ba8f61efa800d12727a249dca23936f1676366c9d59000a0bb4aa44e987c120224172a12ccb9284950b6ab5942ca2b704f46a054139a46504a861d0c31f39417682e915b27e142f64e99469275e348c85e556baad644449f85001a23a40045df8f231c413f8603e83171fc143b63b2906f21da12449f3547b892a51ea7f0c1071fc1532616894c8a7ab44649ea8dbca4d338dc4e987c10f7e26fc795946927e1381670287d0a803252c4df94692a565002929d25324d155ae4a5902b2ad61ef2a00c94b0f7a5004aac934ea7a755346e78b3b24ee35bc831925b275654fc9e95261836235129c0cf29216a4e5a67cc3fb19f133ae8e98d8ca6631f143e985e7266155a6ab48ceb27024982725d2772a9a4fd48315037a06e41147258eef1c41418ea1990452092418c71053b597564ed2831d0192323366ca639191223947063e285e723814ed6a198b9b1d064ed2777d0191dde2efc8c89062a40349dca3bd36f1b3536de7d48db69d8f35ec6db50dd9cba36da7d4d1651cb9424eaa58e5c98d304946298c4f1d3631a2a71d53d29c54e06ab495672701511659b8da4a24f44046e78f13224d3696a088dcf167636926fbc5190a3a37da6e3ca231b8e51148495457860a2c92737ce6f0f8154ee71e8eab22062d1c5a4924b2a7654c2aa6d4652a993c1e57493fea06b3c4c81a501f95d244a2804d43127fd449e59293f8aaa73b74aa94e1baa7a386a814d01d1dba50e48128dcd2052507c8e18eab1c7a2d1c5a4924b22061bbc8935259941e4962929c6e524a536ce6d9900915be407a634cc4f18a631a28b2d01d22ca4aa2aa5ce372a42552a725cbc51c95531e5e294c69ddf2f147774d9b9786531a825d04b1b3536ae6d58d9aa06f2e845d8523195be48c2824cbcb209140065e59000a903520481b4e3d9c7a40da819d48120654e769ce9032a06b4e7481a4dcd9b9a3c1aa01d4031e0d4e8e9d19456a88f4e8c5965411a8222cb27e4d2991f91415e82b87c8a35f16048d750d7a1ae511a92cd0d724b141ae83587ca9f4b11447d250bda17a3ea27becf7d21b945e686b917898eb0db463a555faabe1f4a919cc572465488e7be92229e3f3c7c3e9515d989a45729a7d34f275d3dae1728f6aa79b4f343e34e7b99b639ea69ccc551a71435e76e90d6a7fb42d46cc4d37827e100c69b519f941e1f0c8c6919f27f94a8e9518dbca8b7279c4f4945b1d8d36563e587bf1da618e42ba8d9528ed37063e987890f3a3d6a7bdc4971ef541ae3e1807903925012764c7d30d5e1c3469f5269a4a61b9c99e54898fa61e542f09488aa6f1b2c59b95369e3b093c93c4edd9dba4aa267cd2831b314c568488d4498eb1f4cab090989f531f044ea8fa898fb274c6c65179a2f2448c7744fa9a2463ea2767c7d30dea1a943c7866521b24cec2758ecea6771f4c99d8f60a35f15fc9de91af0f9d4ef61fd93bca6634c249ae50f9826643e2957c7d3255e557aa80c7d30f1e5402aa7ce2d2a9d3e963e987910bce3d5c7d29330a8371f4c3d087070f1e1a9469f54bf8f8208dc74f912d296d4cee4398f58a4f30b8c93c505d9b9a28aa9d5d25b27564172786cf0d26d1511ea238f2b1e1a270499d4ef399ca3ce28c8d2651735417682e91909b9f373c77950f9824643e2a02c7c3280a3ec4a5f8fd8a9b33c2486d551ba60227026cac5bb1b294c2e6dd94309e3f17e43588f60a407283c3e18a231cb6) (ReplayFast.packedGroup 6 0x32cc9c850f38f8244b411b94b6aa931f142f986431e7d3bae7758e40a75b1e843b593ac9be31f1c19f922299df3b2436c8eb919dd4e0e3df863927053b0e70f87d29be71f0c0e38df2a3ef03f48fb50f99bb6454aa6bd4d70f855156114812326f6423c964547f8bee51fa668c15f22ad335666a8cd128a9543ea349011138253ac49b51a9a56e17cc9745315a15e3acc9195415a91e3d5c7ac87cf20063cbc8e253938f86049c9c9514f82be02c48a74fe781ba14d406951478162451a754cecb0f8608a40ac8ea91fcd521e19d80b1005608a40409487215d526ea4d94149e67547c75951bd9d961f0c11481590f8e46f40918f32a37b3b2c3e187c7237a4c5278cc7cb19061b8c78c91a8a237547c6a04deb815e43fc1738deb28361f2a92fcc4d18a6315492f53b5a76a1f3a7c4c7bd129a454476e549b87fe1f22837cf1b1f0e3ae495b8f589a5b4b4c6558ff09a6b34d469687289b2316146c84c978f121f4a67ac7d31eb6534c6fe82730f9d39de4f489e70dfa1bfc73b4eeb9ce2378a9dfcf2b0f8146d650791b50f8549063e5807f06463ec28d4d14901ad31fe7d88c6118fe46a28dad3f92ad24f5284ed09d2266351c2ae91b4a2133cec1a79108a52b4a543e951638fa6458ca6952958f464a52661c7bf07c6330a995c7d126561f0c2f987a32482048c9df87bd1dd633d498c92c89dd73bac64b87a30be64efc3de87c1209e51fc70e4eeb9dd617cc3d1933aa77f1f3422892f10d664cea920c7cd0be61e8c9208c970f821efc2ba86430be63cfc64b87c10f7e4cac2ba87c3010217cc3d184f11dd64efc27884ef20dd4efe9df8f60a4831ef422892f10d664cea9dfc7c30f46387498c93bf2482082ca4d532ba6563e2467a87bd25e21acc3e8911b0be61e8c99d4cf589de13c4837532b8fa2446c2f987a32656325c3e085f319ea413ca3f8e1c99eb1f4488d85f30f464cea995c7bd25e21acc99d4f899f12446c3e84f898f9a325c3e085f30f46401c7c4904f25e21ef27c4cc970f823e242bf932a9f131e8c2f98f630c863d7c2fd8f892655490694c82292481325e3e88c970f7a1f342f987a308a251e4359933aa0d31c1c7fa4c97992e1c1c76587c30102325c32285f30f463fd48348ecb0f86020464b86450be61e8c7fa8cf52a1e13bc87c82291d861efc27884ef1be2552287cd54929ca43e43df5069aa1e523479f8e61256a41a466e4cf59d961f0c0408ec32176539487c87be992f19142f98ecb0f86325c94c82290f7e1f44761948d09e215e477590c4992f3b2c3e18081192e33d43e784030be61e8c8798d731fea348438787d1256a40847368fdf0f7e1ac46cf81fb1db135ce76587c30102325c0fa8c9099eb103c20c8c90a1e71e8c99d4ec3a5323f2a64bc7cf192e04d420187d11d863e6c3e783bb19260ed43e687d11d860cec3d182751d961f0c2f98451089a113c99d90a90d661abc87987c3010219142f987a3069a1f7411294e51fea1c3c83792b5204233d46b950f39f9a02c4057909e9d871f3419d87a31dbe1f3c76587c3010204d420185f320060e4c758836d1fea401ca7f8fcd1d863ec41a682b1056e43cc22683cf07920c849a48f95034608c43ee4c979d961f3c09a840325ee3e7c64b8c9320061f0c04085f30f463fd4a728fb9253208a4707948d0f7e15ec2bc8e1c9b7b40ac3e089d31e5636f2920d2410f7d454e3e582531c5d55ce6a981072ae5386e5079521207e38dc88b89d30f821f0c3df89bf1e5651a470d507189f649ea8a3c165228d3d1677494e31a2a441a9f8cdc321d64fc45078f4521e9460698089d2a4f700bc93d51bb81fa00bc11491bb22fe0d148c0520fa41e41c49aa91530ea651aa65ad2a9196a38daa83c0ab0676035a9a8c7bd22a24d444a692591dee3d1676589d2a12f43d4a348cb5926e53844a6534793824d1c3df550999265422664c7c3010208ac2178f80a4c306e49304ecb9d961f12660ccc1199232d285cc7bf045200d485c507395a651929ced3ff27ad472e7f591caa7472ba4aa053d79b464f5c9d15171a06645c49ce4fed93a63fb43e051d7a3ae41cc3e986b30f8a179c3e887c71d961f043e490971e8a0f6c77c9507250e49fc8d787cf1e5e400c1fd92390f9a0cfc1988d5b1ef21efc9e693fd18de31c463692f31d463d7a7bcc7c51d961f0495694911ef13d1684b8f130f8e1f443e48b3723ae41cc3e986b30f8a179c7a28ad51d96274c3e08a4d17363d943e78bad07f652246fd8fef27164264998893725524694a0f91c31c962b543e287c71e8a2934839909729123b2c4e987c123ae1f4c3598dfb266224dc95491a5283e470c51187d11eca49fc3e48bad17363c4c78b8b3706924de417e87bf137e466c79585750c6243d4a49949116b654c43de894d201e40548a8950b206651947ff93a320822ba48004e4b96463aac725803507c648fc9ef87bd0f9a0cfc9ca833119364ff46388f6725be3a3a725ca4d0f8a3b2c4e992a9234a507c51187d30f821efc4df8f2b0aea43d4a488b5b2a621ef44a6900f1ffe440c8a8950b2202392a84bc7c70fa2475c83987d30d661f1476587c10f96425c83d91ed0f7e15d478550978f96425c8eb87c70fa21f248f88c9b20e61f4c35987c51eca1f3c1fd85e721324ff417387cca12f41cc3e9879123ae1acc3e292850f8a)) (q (ReplayFast.packedGroup 6 0x396ca5a4c85990a0e42673d1251bd1338e67187bf0eca15d4673947b249a361c7425447a4ee35bc690919098fb2b4c63c8c7d288d370e6e1951b2551493e85b924e9b1f1ef48a8894d1b76363c8c089c0a24f449cabb9100a68f511c9a35191a86641148c890189a7b3aac71e90f1220634f49964dd1a5fe49329d0d3a11c793aa63df907f1d5135ce71b951b2055531e9528cd999b2431ca639018a6bf4d7c6cd4e55815239528d1d2610092468a63ccad32a9a2c9498087c8a40f481c7444fc788a21f426f0d4312a99425e84b89d29d2702ac1a98e92a27334846d98d82a8af515c59153cb8f7a0d4c9e54dbd9b7a1efa73dc7cb0f7e39ec8a291391bc23f1a865cc5518a2113c05583531e7701346e2922b1c81442688483371e7532d66bc849701b1494679592510f813d563de804d1ea954ce3e0857513a6552ca998cb49df31f1c1ed8ef89efb3df46f94f9b8f9e3cbc09f8f9aaac73c4cab15257a4ae3204865823118f14efe9df8d72a8df551c9ac4cbf9e7a13a465f544f9e26513a689d1032ac534d65749170a0672cdc819544d8f8601eca264fc5a4ee4e74880536d8f86020412d936d26f9524e7899562a8330a84a0c50cd96464332651cdc3194624da9f7cb9b24ee40f49f753f19e56288c5268a0f0f864cb491a93f1205624dc732894ca7df2eac3e78b9b1d0651daa8bca4d1b92545c569543d8f9650f43e295470f7e18c476587c10aea475c9f78e7b0cca524c3b285571a36130c7e286071a6a344ca375481a03244946cd51879d961f0488891869b271f1476589d30f8243d46c789c10aea4f7a8c3c7cb1d961f048eb91870de6364a9a3cb3b27553c566d19126a85b252c76589d3138243d452687c1285a3c549a35033a06652047898dd09c432c9459b8e3ca0bb1efc4df85752a6948d65119234a96b43ac7bf51678f9e04fc0f48d6c9e9f13dc7a753fb8f960b8c8a94e95871e3a52698c1c71a613bc63e180810416324491991931de1502690d940927f53a5e3e48e891dae3a5a6d0c7c51b42459ca5a4f519e8213ec7a84f7f949a4cb2a52d4a51f6632bc7bf4d319a623aca64fc7c91bc648dc64f54b181560cfc94c86391d4a52c474e8de2a2f31f0402490a11f25412694c901698ff3acc63f4fcfa11a3f3a90ec7bf0452047c90e544d841a3e1a861c7cf089a0d8c8614cd5a20a13f40684ccb9382471a699cecb0f86082469952019ffe4802a3bd04128ed48068209200a8ef51dc80c5201a402406263fcc7f1fb142f676590bca37702ac8dd4d939b261f2a7e4c0a91f9133366668ccb19a9406680c944d20913bae77587bca1af435c8bc501187f61f427a4cf490fa53aa675487bea7fb4ff43e852bda57a1f4aab5cdc32ad5480e7659202a59f114496787d29f8f3f1c8eb4d2da2c234b43e9547f8f8a51fc3e95069884641a43e95171a2e21f228bcd1792021390e72191d69dc310f477087d2a6bb4d743e95275887a49d29f7d1d727de1f4a8e0d1c10fa5554eaa9905ca28b45148eb4e61a1323982956d2ad0fa55246a4887d2a79f4f3c8eb532fa65e1f4a8f4d1e90fa5360e6c187c8a73b4e743e453d5a7aa1f2289cd13923ad39ee73d91d6aa2f545c3e94ffb9d961f0c08d8ffb23f63ae49a14cef8f960954677504da22e36e48265259a53253ea6dec9bf1b7940463e189d30f82404492c5019a03238829cac2e31d6541d60279074a60b38241089304a00327543e08ecb141e35ea80cd44d203137d66fa87d2a8ab51543e94e1f9c3e1f4a8d4d1a90fa54cae99587d2aa9355243e953ada75a1f4aa85c7a30fa537ee6fd87d2a01f1a943e94e439c861f4a8dbd1b70fa54ea69d487d2a1a7434c3e94cdf99be1f4aa86d50d0fa5445688a87d2a1c343843e9514da29a1f4a74ace950fa54d0e9a187d2a7174e2c3e94ff19fe21f4a949d2930fa54c6698c87d29c1f383c3e954938d4a1f4a9bbd3770fa547768ee87d2a6f74dec3e94de79bce1f4a66eccdd0fa53b6e76d87d2a3371a943e953c7a78e1f4a8b0d1610fa548f691e87d2a5a74b4c3e95327a64e1f4a966d2cd0fa54bd697a87d2a54f4a9c3e9526fa4de1f4a7e9cfd30fa5484690887d29cdb39b43e95175a2ea1f4a8c7d18f0fa53cd679a87d29ff33fe43e94f019e021f4a72cce590fa539ce73987d29c9f393c3e94dfd9bfa1f4a6ffcdff0fa5387670e87d29c27384c3e94e159c2a1f4a9bcc79d0fa5392e35787d2a6631c343e950998e221f4aa44c86f0fa53a8e35887d2a5e71e7c3e94c6d8eea1f4a638c7730fa531be3bc87d2a79b1ddc3e94f798bf21f4a6adc7070fa546be3c587d2a4ff1c3c3e9546b90e61f4a76cc7910fa539be38987d2a17317dc3e950cda7f2348284bcecb141d54d63e29535212d428e85187c707b63be419f91d70f861efc11490cd217201d40e4937c9beb1f042ba93771dfe4ad46fa85610b1a39ba9cbc1c7272d5136a2687d0aaaf555c6a04d21966e3c4c9fa54558f860204a2a4f039e064e346a0544d88a21f32705ccaf194a382a7e4cde31a8a00a406c50a59d9642943e14c7f992231fa902c7c30f9602043e28e69216648147e48c7ea40b1f0c7538c91240a1efa70fc7bf0bf2387c30b944ca37b46f43df4d739a32274c3e08a4d0f8a36f4a71894d0c8e425a8f1c7c3222603ec10682f31b02478a9c8cdc51a8a) (ReplayFast.packedGroup 6 0x48eca7092b7292e4f2a7e4d4bd25323d7c95b8ec3292e19b49e58fc91cae3d8619191129ec71f34a0d87cb06761f143e88e092a16356c3e494790f7a4aac79e8331205a3d8c7b08fbd1f9642ec75c91611fe234b496987c3258a1efc08f90d11a9e326475187cd0f8a1f442268e0919ba367c65b834d253e1f029b0cd5b0eca4d847a452ab8f9639363e687c50fa20ceca7f950b1c12356ca3c87bd1ec64b6c78f8fbd1cc23ae48b08fcd1a5a4b4c226834d19ba1efc72690b3204133763e287d11c124b246c38cdd0f8608a49958fdf216e1f04a5183ff1a8a4aac18f81ed03e2367266eccdd204151e63e6900728f13cc673694f71e7a03627a2ca0f1e894e6ea538d44a89b4404a3954c79ab65182a22cb2527f25114a635013870a2e6a8a1cb23164a515c17f9142a397472c6f1524f8f9e2eb498f9480a0ef492c83b4ea9989a314475450a98f8a190c7048f3f215216049274d0ba062550c9e48d0aa8e749dc59d94729ecf1f14704950b1ece4cea645cfcd1ffa322a71dd50b0f8a38248cd933aa4bf44a49744f6f975a4ba27b8c7c329ae3a247b88f6ea94f1f0c040820d294e497a7a0d2991e814ba659b90331e2a480283bd25b254a2d1c83b8b489e671f3c09b8f3325d151ce92d8cd8a08f15d48234f119d5a3c4282fd24b15d21f1c78b8ad50c8e1efc2ba8f2b137e1f0c72d8a23141e293487e94e1285e24dca088dcf20be40f4a398cd91c762cdc809548197362cdc954927719b24dbca049045290140de6b79036a6b31f0c093822926b2513495b939aa7030fec1b187c3270204dc1d78f309c231efc2ba954921f952f63e18431010252f46308e111a8941866958e9f1a8143f63df8f2b141e1f0c526905d2861416e6c192a520b643f4830935f2031439e9eb87c898f7415c8f64c91992231ea821d2b721755556aaa933a9de7353c64c8c9d1d8637f499d50299f02360494c92449f331f3c3e58259075a46646528f989c233a24a254f878f86020474092c91f0e3844a204f5d8f923d749d153bb9d561f247aed3011649347e57495409de3196c7784fcf9d961f0c9808fceaaf315ec09f83fd1d961f0ca4e848d0c7255e468f52698236429a699cecb0f8608940da810b1a65477e76591df0f853fee09f82371c124adc76587c3278640ec8d4808d1ff63502aaacecb0f86535caaa91b6a7033acc7538075270235028f8ce6129553c2e3e286390aea3f8a9e8d3d123db2c949ea93ff1b9e4a94a22951aa06f416c8309036a0f7368c81a4d1fa50652646a08d1f213d3a3e6a0906b8f960b9c83552df9b9e4fba92bcfc724ad51be7e3946ea8ab3f1ca2a4ded9f8e37b28cdcfc72335545e7e395169ff73f1c7fd53059f8e4c1274acfc71d2933be7e38cee9cdf3f1c7374df59f8e37d2a1ecfc7287946a67e391a8a6573f1c99552959f8e4a52696cfc71a5933d67e38cf4a76b3f1c9da54159f8e5052a3fcfc728fd55267e39548a75b3f1c9d651639f8e458a837cfc720dd542e7e3950aa57b3f1c95e50ed9f8e1efc87687d2a3833f1c8e050379f8e40da831cfc720c54f4e7e393d29e933f1c7a44dc19f8e3702764cfc71d914cee7e3933a9d9f3f1c76755019f8e5402957cfc7255d553e7e3954ea8373f1ca0d4f1f9f8e3c7aa7bcfc729ed403e7e3900eaabf3f1caaf54cf9f8e533aabecfc72af955867e395609ecb3f1c7b24e439f8e390a98bcfc7262d4a2e7e3928b0fa546de7e391b69f7b3f1c7de53a99f8e4ea2869cfc721a543167e390c4aa533f1ca944cdf9f8e337aa86cfc72a1944567e39114a1c33f1c87053119f8e4c42854cfc7215145367e3914ca1ef3f1c87b87d2a6873f1c9a1538b9f8e4e2aa69cfc729a53fc67e38ff0a5273f1c94953199f8e4c62707cfc71c1d32f67e38cbca69b3f1c9a650d99f8e4362984cfc7261139ae7e38e6b0fa5465e7e391969cc33f1c73053779f8e4dda9aecfc726b947767e391dca6f73f1c9bd4f579f8e3d5a69fcfc71a7d4a267e392889ecf3f1c35287d29bcf3f1c6f34cdd9f8e3372956cfc725594a767e3929ca50f3f1c94354919f8e5242942cfc725094a367e3928ca9d33f1ca7487d2a91f3f1ca4753c79f8e4f1a8b0cfc722c148f67e3923ca71f3f1c9c7532f9f8e4cba969cfc725a54b367e392cca5b73f1c96d52f59f8e4bd2953cfc7254d49be7e3926ea3d33f1c8f44fd39f8e3f4a908cfc7242141567e390549cdb3f1c73651759f8e45d28c7cfc7231d3cd67e38f349a373f1c68d4ff99f8e3fe2780cfc71e0139667e38e589ce73f1c7394e4f9f8e393a6fecfc71bf937fe7e38dfe9c3b3f1c70e4e139f8e384a761cfc71d8538567e38e14a6f33f1c9bc4e4b9f8e392a998cfc7266142667e390989abf3f1c6af54899f8e5222751cfc71d454bce7e392f298db3f1c6364c719f8e31c2637cfc718dd4f367e393cc9c133f1c7044f799f8e3de2935cfc724d5325e7e38c969ab73f1c6ad51af9f8e46ba93fcfc724fd3fbe7e38feea8d73f1ca35527d9f8e49f276ccfc71db13d8e7e38f629ec33f1c7b04f5b9f8e3d6a7accfc71eb142e67e390b8aa8f551c7e3cfc70f99347eabd8d1e99374f449a34fb3a7aa373a642cc851f6555de8e19015206546063e58b232206513a866d0cd0f954aa659b91269efb3df43e15035a06a3882a8dcd6f23213a1650787c31446))) (q (q (ReplayFast.packedGroup 6 0x4b5a75ed3a522c61f3a82cc7cd0f7a0d4c055804d1c8203247d1556d8f9a0fec3de92f105ce0b8c19d835301563f6c3e390511e1e3acc94192cb2af647246c394fb2ad93fb65ad9499216a1f044e98ed321fa502c75593a31ffe440493b8cd924b62cec57493d49a4b1f347ed87bd01564bac760941d129a5484a0d87d11ae650e46928fed0f9a1ef405583531d82506c3e7900f25d61f44a9c8d25129a54846b99439204a548c507911720b2386c81389d30f7e18e476985830f862eb493e8fdb283a2e6c9428e8525363af419d808125e20bf417f90fd079648c493691a70b7637a47ce86650dea51b496b86c9249a361c2798d57258e51049038e809d7b2c8c6ff4f9d96b61f1c56a8f1728ca4ba27f6c7cd01560d4ca918a0f222e1f0c8078bad24fa2e6c95d815d1e1e2934591941f1b724a1491a929b1bfd34963e687bd28361f3c05587d12a720d4ca9187c3089e0fec807927d250a34947f682731f3a1f341a98c411886311475e4f9d9f3a4a0c9a181c91d3e02346ca8ccd1c8a080c3e380c9019a04041078f109f3b1f343e782732a721efc2ba86391da60d4ca9187c3089e0fec807957b1f3a33c41d98cb3077232b46588de91ff2532422687dd25da48ac1128d590b863afc6bc8f7a9fdb1f343de80ab06a64bac760941b0fa2548c3e18e5b129a35cca909439141e445c3e7900f24fa4a1451190eb2916409481390591a4a3fb475b929b2a721efc2ba8ed31fb650745cd92071a8a35546f48ff926a655fc66f92e11a92436468d8ee123514b863e687cf175a0d4c0558f3325064e2c95b8dff23923c3c5914d258f9a2534a9087bd01564bac760941b0fa235cca1c902506a6548c50791170f86396c3e7900f24fa4a1451190eb2916409c7ed92bb274a3c3c526923525362e6c5918bad283a37fa82cc7cd0f7a506c3e787d12a461f0c98090590f7e34949d292e09d833b043e187cd1d961f047d287d09d831f343de80ab25d63f6c1a98ec10f7e3d4c3e787d1089a50d42ba91f10f9a3d4c3e787bd01563b04975941b23a147c672091ab009a38fc0468f291bda506c3e5833b010210c497882e31e1e53fc82a8eb31a9a04848f89547242237cc6a281e51dae38a412c93c11e420f1c6424f079e0e4ba26ffd3a3240147463e687d10f7a0334a7f80ff0196030c06487bf286a15d422686390f9610c48e884971bfe512c9638c57224209646c38e17246e466498193072566170c8b554358f9a1ef41a980ab0f8244b4a1a8051260239043e580c925e20b8c9914f538f9a3b043df87bd01564bac1a98f53011a3a343e687bd0f7e18e41a980ab1fb615d463487d12a2a4c6c040941b0f954c6e3e687bd2a2a37fc6f6844f07f611341398c570f7e15d47ed863906a602ac98d8225019e3f3477c8e791cde42e496d531b86c60fec98d915503d207cc78d4c699a8a355463487d127721d943e683631fb63a6c3de835301561f1c91e87250e324a2493a8dc4a7734ee475f8d790a0a125c27f91d10f8e1f2c91e8de91d213a363e080511c8203343e887cd0f820d4c05590f326023a347e64f538f9a3b043df86390f7a02ac1a98ca9199a3d4c72287c11e12033406180cb020215d48a68f550fa211342278fcd2a2a415484c873d1cde1cec39f8ef926ba3f74963906f0b864fb476b8e229cf315d48f892b71ed239e41688ed727da3ee26ffc7bf2a8e37fc73094749eab1f443e687bd01564bac7ed8d45026e04941a99207229a400c76087bf19521f042ba8e450196030c0668f551d360fec7e69055259e4d141718f010f964c44837514d8f9a3b043df8ca90f8215d43de80ab1c8a032c06180cd06a64bac7ed914d0f9a1ef40558e4502020d4c66692eb1fb63a6c21884290f96403ca898f2f2a16501c09b8d4504e637b486187d0a29b45341b187d0a29b1f447e69055259e45343df85750c72404477c8cbd258d45366a2944b026e551c8a694069df33be46c392d6a8971f343de835301563f6c903944b1a8940468088ed09d831f443e68ec11d963e943e055238f9a3b2c7d287c09d831f349c987cb1fb61ef405592eb2576506c6234fa7a2064802623c7cf2a2a4e046a2520196b6524ca2792009a8f1f343e080811a8e310462381c91d3e0b9c7d38f0f0f7a252c71f8ffd0f8a3b0470e95229a8f1f349c987bf0f821f4419d84310f8a15d46a387c51bda352470e8e0b0f7a252ca9192b72675351e7598d411efa3bb46f98fe31c923f6c7448d57249939263e684f1256a3874336952312964bc428a85111bdd548e3e68b5b1cb63d8c4e98a0f1af654745119393137e471c3e087bf1e564ca4875948b2a46409c7f68eb72536506c59290fd274638847328937149a15d49478e491bda2cdc19d94971a8e33b43358f39286e395c8808db30dd649dc8cc8d6f04b62b4c6c6905a9a8f1f345ad94971cb63d8c4e98a0f1af654745119393137e471c3e087bf1e564ca4875948b2a46409c7f68eb725361f44a0d8b252746388449b8575251e392459b843101020cec8998d4715d237946cb93ff1e124aa493b8d6f2966441c80b90572532416c925924d244552ce3e68ded0862020419d82591c52466472b8caf2965382e3e693930f821efc3e28353009a15d47e4941b0f9a0cec12c8e0b23313f263e6804d06761f146a48ded01023f243e693930f7e) (ReplayFast.packedGroup 6 0x1f2c6f692f120aa0b8c9728e9f06a6458c6b287cd16b61f445268ec1126e3e244a695212872283c88b941f1b721ef4a0d87cb1bda113459b92f120aa53fc17192e51d3e2c947ed8f2b1d06465ca69933b246a3ae495b929b1c1a26fca41943124624e8c71092fd13a608dc65483ff29365264a1e8e3f17361b4c7c58fef0f9a1ef41a980ab00a23904080813f24563eec65d93e325da10ec7034fef97564fbc7ce910119c6502a97ec7cd16b61f445268ec1126e3e244a695212872283c88b941f0f7a4bc482a9197246a3cac74f82e329a63ae46f6933b256e38344df948328624e8c5118575166e020472d91511fb636cc97e8d8324ee2cec6b78fef0f9a2d6c507893722a24bc41718eb91c1a26fc7958db31d0602ac59b833b0e4e1c94a4b8f4d23c6351482d8d8d15a60f6c78192591a753fbe5cd8fef19b135963e0912d00a208dc65483ff29323c3c6b292d903ca07bca6351638f9a4bc482a82e31d3e1efc95d8ee51d66458a7f7cb5b137e496c952940b1b1a338c56a543d8f9a1f2c21887bd015637b4978905505c6020474f833b046e32a4a4d94db29324b6471f94bd1c521b4a97ec7cd0f7a2cdc760893722a23f6c4a692a9220236cc878932b14453e9e94d8fa6a5cb4b9476087c31d96274c97e8a4d0f82551c50687d1126e1ef48a8894d287a1f0c76587c12a8e1ef497890551fde4e3c93f91450f9a2d6c76089371f122534a909439141a445c3e18a4d283e4094a8b87bd0fa24bc482a8ed901564a1451190eb22a23b2c9d793f32536551ca4787cf07f62eb41a9844d166e4e2c17382e3067653fc4e98fdb257635d477290b519f2505409e8ad31c8246c46539159202a477418082f92766474c57482b313822c945a38d8d26d255048b88afd23d945163df914523d234247e38edaa87b1f2c591943d21ae403c3e68f89129a5484a1c9117149a507c812951725361ef48eb86651db23b2c4e991511fb6523c99d8bad1e5e542c51194ad138245a65ad8b9b2746524c7ff8dff17762ef490a941d22d24f246d99480a95b1f3476c8ecb0f82475c3de80ab1fb64ab42ab8d85295a4bac98752e58f861ef497287cf23364bc482a8cbca3371f0c3e5919b25194b963e195470f7a4b94a9787cb25e241547b2938b24714b963e68b5b0f863b2c3e087d1277a551c97283fb1d8224dc7c4894d2a4250e45069117149a507c4e990252a2e475c3de8353015645447ed8f230f9a1f4476087c30f7a0d4c7ed92f120aa35847b295149e471f2c591900f250e4a34797950b175a54547918a23166e378c9d98d5324963c9ca5a94cf25e6461c6c2929b255a3d7c6e98eab0f7e270494c8cfd274652146d9944f15a6433493b8d8d286640daa97d00f250e4a34a974d618f9a0cec76587c10f7a02ac6a28d611e4e1efc6c292ac9d833b043e84e378afe42e491d4ec18f9a1ef476082370f82200c1a980ab1fb6548c3e18e371d0650749f487cf00f6444c07d8ed31caa08a49d28f0f0f9649f493595031e3138de3e68b5b0f7a3b04526894d046e38dc4e9909301560d4ca918a0f222e507c6dc87c30f8208cc11d8d851fb64e7c82c93b706764bc417182e71e1e41547598b37089a35348cb92351d7a1efc76990fd0c7215d466f8f0b281648c4a5784ed09f246fc68d928b0f9a1efc24b876525ae467496587cf1ed637b433687211fa14a2e27a87c715aa469c78b957728ca16ec9eb92a9251649dc5928d6f2a9a2cec92d92fb1e524e5c8c29366a76f4e7c3de8ec1149a253411b8e3713a6424ca918a0f222e507c6dc87c30f8236143e58b2324d6506c3e78bad276e4ea4a5793bd0b022e6c957923515d240bc8af52fb973633628afd54124014ede3e687bd1d8208dc3e08d851fb651f42ba8f0b247642e49db547d8f9a1f1c19f80ab0f7e51f4114915f006a048c97d8d44a73f1f343de8ec1149a253411b8e3713a6424ca918a0f222e507c6dc87c30f8236147ef939f1d3e3fcc3e58b2320aa506c5d694af27522b548e1923b259e42e491a93b722063c2c90090a317354e7e3e68fdf0f7a3b0411b87c11b0a48ec85c939f0f9a1ef47608a4d129a08dc71b89d3212602ac1a99523141e445ca0f8db90f861f047ef92cf246a4a6c6c2923b21723de495b88031fb64bc417190b5166e1efc76986391e1613b427a84f309f246fc68d91a70b764a2c5928fed1736525c2188df11aa6083407d8d471be6395483087ce9be31f346a28df12a2a4b5c3938f6aa73f1f2c93593b7273e3c2c283850121ee1efaa57c50109e63f8a9dbc7cb24fa13cc27c93b69ccf1f3421880810676399c71494aea51737a49454ec18f9a2534a9087bd1fb63b045cd8d250f962c943e892f105c60b9c82a8a4d166e465ca918dc70f86283c81f951d283e409cab69499216a36f494d8fecaadb1f343de80ab06a634943e887cb2a461f0c978905505c641647878eb31d7a1f3469287d10f7a02ac3e5835320b23c3c89695230f864bac3df956d0f9a1efc69287d1286a15d431c87bd01560d4c3e5952325e2415419d92eb1fb6356c7b58ded1d724cec95b90510f9a3ae43de80ab1bda356c3e18081089a53fc1a98d870e4236049638ed701964b648d58f0f03ca4b2c7db8fd1079a3b7c9735051a5ae1f1c8288f0f24223514a0b9459260e53eaab6c6390aea1f3cab692cb1b0e)) (q (ReplayFast.packedGroup 6 0x3e244a6952128724c5c50791170f86396c8078b9b06a602ac8a887cb164a4bc474f8f0f297e4154526844d079e3b940268fa327c2465c6dc941f0f7e26fc7748e4123c235e43e38ad314463caca41929b01fe040407d87652a76440ca1893e71ffe5194aa692a9167649dc66c92a52812496c6c68c57026e54fc4e987dd24c23eeaa3cc7cd16b62cdc76089371f122534a909439262e283c88b87c31cb6403c6b090030fa21ef405591511fb61f3ca0d8ded149a1f2c5928db9283e4bc474f82e328f239347b583cf256e288c91a8eb9253638344df8dcb26d24e8c71e93ef25524404a3290f115a647ec87753179ac23b64aa390031ead403e80795470fa235841b187cf20061ef46f6931728f21f2a807c7cd0fa235841b187cf0f7a0d4c05583cf201e01347d18e41018e03040628fcd20aa37b47078fb4a01f1f343e88d6106c61f3c3de836b06a602ac787941b0f9535866b087cb201e363c511950b1c124cea6c7cec1126e1f446b087cb1b1e4b9472d87bd22a22534aa98f7f16b61f344a695211d8224dc7c49439204a4b9472d8d1d0f7a45443e88d610f96363caa9948b204e3ccc8b187cf201e2c8c22783fb175a02ac94d8dfb137e2704a798229149a3c4c59b8eab22224714797843b2272283ca18844d2746513c93b8d6f23223484aa68ad3290a0f8c6cc816f239547163e691110f7a1f448b187cf1ac21f2c97295031e6654e476089371b1e1f345ad87bd149a2c8c3e587cf07f62eb40558fdb089a4714569918124ee35bc8c88d212a9a50c450792ad295a36149758e469bf735843e5900f1bf62d6c3e692e51cb62534a908ec1126e3e24a1c8d1d0f7a45443e88d610f96363caa9948b204a409c94d91630f9e403c59183fb175a02ac7ed8f2f166e3c4c89c8eab141e4d3c9d1944f24ee35bc8c88d211cf64aec1148a4d26d2553456a8ad322fa49744e98c4722d139ee5ad8d610f96458c9728e5b129a548476089371f1250e468e87bd22a21f446c7955329162c8c9d1944f1e264094813929b166e3aac93b8d6f175a46446908a4d1cf537ee6fd950b1c124cea888cd610f96403c8cb4dfb8f9a2d6c6b08b23166e4b9472d894d2a423b0449b8f89287234743de91510fa21f2c6c7955329164094813929b1e263aac799927d22c61f3c8079539175a02ac7ed8dfb0452293422691c50f8e2b4c8c092771ade4644690954d26d2425c9a791112232283c72193cf1f81425ea18909720a547163e682290f9e113c055948524ba47126fdcb5b1ac22c8c59b92e51cb62534a908ec1126e3e24a1c8d1d0f7a45443e887cb1b1e554ca459025204e4a6c7898eab22c62eb49d1944f24ee35bc8c88d21149a39ee6b087cb0fa21efc98089d30f7a458c3e795391e56403c59192e51cb63b0449b9151129a414caa68d8315a636cc5078e7b1f8e37ea799c7cd22c61f3c3de8d610f961f44a9c8ec1126e363c5918bad25ca2534a908f89287240947ed8c531a2a5074a018f33257626fc526941f26a2409c94d93cb240e288c3de91630f9e1f446b087cb2a723b0449b92e51a2a3ccc95d89bf149a4d444a695211f1250e46c79403283e403c797928720194f2e91c8b9b1bfd481e6b087cb201e542c704933a9e6735843e5900f1e66542c704933a9e671f446b087cb22c61ef480792e51e663cbc89c87cd22c61f3c6b087cb0fa22534a908ec1126e3e24a1c90251b1e3454a0192dd204e288c7ed8c53283a2c8c5d68e85253637fc5cd9381137e403289cd2870f9540363e68b5b1d8224dc3de9151129a34543e891631ac21f2c7ed8c53283a2c8c5d695211f1250e48128d8f2806409c94d92e51cb6283c6ff8b9b263a274c80693a3289e2cdc7898eab24ee35bc8318a4d227135863e6916325ca1f4476087bd06a602ac7ed92f120aa35849159207232e4f2c8658b251e5e4e2c17d82ff24fa4adc7bc91131eb63a046a28d1b0236352478753cb8f9a2d6c97287bd01560d4c76087d122c648ac9038a4d126e3e244a69521287235845079117283e36e422692f120aa1f3c17180811d3e113c5d68e5b22a23f6c8cb8a23246a4a6c8658f2f08764e2c95b8f792796314c68a94971d4e50745cd89bf290650c491893c30f9a2d6c50787bd06a602ac2268a4d25e241541719151129a3524621804d1a363904a3080ff018a498c99189d322114f0e6a08ffb1d3a274c1128db324c64ba29e5c7cd0f7a3b043e892e522c648ac05593cb009a1f345ad8fdb0f7a458c3e790f10fa202ac59b8353149a3b0449b8f89129a5484a1c8d61141e445ca0f92e525e241548cb923505c652fc74f8d41274a1efc79589bf274644046dc929b1d5649dc6b790cb27164adc40e843b1446113419d844f175a396c8a89207278635147fd823322260c5c4e982f705ea36cc6f99481218144266d992e8a4571f3422680810f9e113c1399525245644241129506a1971f343de83530156113497882e31d3e1f3c1fd90cb0f9a1ef43e7844f06a602ac7ed8c531e763cca865d0cb1a823acc09e8ca7240e47d2865c7cd0f9e1ef4055804d21964f2a6b0c7cd0fa21ef41a980ab089a4bc482a916305c64b9474f844f1d823f6caa391971db24e2c6b087cd0f9e0fec3de90cb22b63f1cab24d619ac2314c79994152035458e3de941b0f964bc482a8cbd0f9a1f443de80ab2836) (q (ReplayFast.packedGroup 6 0x376c8a9907d270e35047598377071e47aca28948ca3bf2d6c3e68bab0fa229347658a0f0f862c948ee833b166e4adc70492352536347c71e920927de4d2c8ef844d1bb62b4c8a9907d1a822ba49068b5b1d96283c3e18b37289234cca1893d2a41b43fc2189195241948267048b372202373c5a38b49249643cc18e9208a94b1f345ad87d10f9e37b419d8fcd20aa4cec95b94d31d720b8c17394991d961f0c1ff91dd166e41d48a39273009e1f1c5698d790eca2ba4a5291291d12449c6c08fb927de3dc41bc838b23d541b63e68d6106a61f4483694e90f9a41b49d48b9b0fa23584a918a0f29da1efc4e08ee5238e29343e58b23207e49ac93e941b2a0640948cb87cf175a54741fd941f204e4a4c3e694ed1382471ca918a0f207e409483687d10f7e3b943e5926b232e5474526941f204e506c5d6950324fa2c8c9d48b9b23761f347bc92b70f96506c3e783fb0f7e540c93e926b1382471c6b0864706a6370c651893709d245247f186e11fbe42dc9518ec900a208dc69b8e71236d46ee91a929b23761f3494d87cb28362eb43e8950324fa49ac59191490dc21b8c88990311bfd46ee8dd8ff91bfd4a4e7ab90d9200613bc9498eff1e6e380c91f8ca31e1a2b4c91a8fa6a9d31f04028823729d21f34896835301564aec6df8f0f0f9e506c3e554e98f7e4c043e592f105ce0b8c82a949929d2526c72b8f611ce93fe6786807b28393c6694d941b175a37fa786c7cd0f9649f4935822901563c343e687cb24fa49ac11480ab0dc63c647fc914919425072786d113283a40c40178f0ca9db1f34a918a0f1ac241b49d48b9b0fa202aca768229149a399449b901d207e3b943e58b2324d649f4a0d95031b86465c8dd8bad222e36e491a941f2536347c900941d00f63c6488954ed8f9a2d6c79585752a46283c6b0906d27521f4459b89bf238e40fca7692f1010241545268d19089a465c6dc9235222e507c94d93570f9a358483694ed067602ac3e8808125e241548cb89bf1e563464a918a0f149a48d48e3903f1b72445ca0f929b1cca0b8c17385750c8e4ea45cd83fb23ee1f345ad87650fa20fec6b0864701560d4ca768df920da26fc7958d1925e241548cb9523141e293491a91c7207e36e488b941f2536288c732893701020cec2ba8e5b27522e6c59b8ae928e23d7c95b9479191e541c8bf8cb525323d0463293e726ee3afc28a8511283a16fc79c8def22e22eb47ff90412032366c9b792772202347c9ce8b2526d24c04a964f5f8f9a4154040833b01563d7c827938b25324a7468d80d7211e038c07280e7299a327a8fbc7c715aa47dc80a92710f9a0d4c0558d6129623a9413982c701ca0b12938cf5f26ee3f8c95b85150a2237bc5d692710f9a1f1c227844d067603fc071810101ce377c1078ed71d123ab48e65271a2fe49c46bc9283234e48ac2df8ffb27d2274c87e8f9ca6af53fc3e7941b1bda534c6ad93ad164a4cec75c8c9726ae347c95b8e3d27de44045a38b4923ce54fc17a86ef0dd2539c6ae8dd1293d436682790d89dcb1f3495d92f105ce0b8c82a8eb31dc937be3e6866d1bdd323e07180e501ce03f47388c8e9bf33de46fc4d35966e34d2a76cb5b137e471ca918a0f207e40948368e5b27522e6c3e88b370f962c8c9358f132602465c4e994ed14464694875948b204e4fc487e929b1d564e8c7ff944f24ee33648798d20a0db1f0ca91c7cd1ac23b2c3e0864701561f44a918ed92a8e413c8369561269a1efc9ed84ef2526420422787cb1c064c8419d915d01ae1134a0a53a98fa235849d487cd1efa1f2c3e8941b0f9e54e465e93bd1ac2191ca8a927d24d64c2495b94af16b61f343e88f7d0f96506c3e78363263a274ca9c8cbd141e3b1c6bd926b232e54746b093bd26122934a0f9027256e54545d6927d1e262c8c59b953329d648d494d8d1f1d56513c93b8d6f20c6348487990fd2576540c9c0946f23763512a57c7bf21464aeca81938128de3514a5791baa7531f0c76595470f82191c827906d21c2553c3df84ef0f9e530498f54afa95e4ea2879cae927a94c2693e93091eae49fc95a8efe997b1f2c6b0954727b6413c9a64f7d8fa2358497890551efa3b2c65e938f21e63f1c94b50f38f821f3c93f93bd27bd3df63e684310fa24bc417182e701560cec6b093931efa1efc3b290f30f9a4e4c3df87d125e2415404082e305ce02ac1a98d611bda4cec95b90b9271a1f343e892f120aa02ac6f6933b256e525ca6987230e4e356ca0d84311efa4e4c3df876501020cec6b08d49009a3b0c6fb8e590cda38a47e98de31f9232d47ef85751eea4e643e08e630bb23d1c733538d9e1e536c8968eed271a191c2ba93771e82351c33685151a1d43ce3e7951507f643cc9de86471cca52f494c8f5f256e525c8f18de31d8235127bec7c707b61f3419d835301563df49168f0e9d8331948bf54798f9a1f0c055911305ee478a632c7cd06a6011c6324ee59d7a3b926b0c7cd0fa23584a3c836f06e20fec76089371f122534a909439262e283c88b87c31cb6403c5cd9003204a1ef41a980ab22a249f4a0d926b2a023a149a18bad144643aca459027253646a43e687bd06a63f6c5dd941d072a083407d808b23ea438c75951a99bfe2c8c7878f57009a46a477551518f9a2d6c3e88d6128f20dbc1b887bd089e0fec59b8ec1126e) (ReplayFast.packedGroup 6 0x3de4772844d07fe020419d8647216e53e424f937709f6322c08f90a51d7a4dac6da905524d640b496192c11dae4394197929ea1cb1f3476587c3089a020419d8229236243941e48c73217d322e3e680810676376c6a090d120f238fc6454dd58f9a4adc77280810676358411494a3005e37546a78e4b1d7a376c6a090d11bae3b8c83c8fe709d23ff49f54dd5a1723de495a8ec3216e53e48389376a43b1f34765833b210e1f0c90e92b7038e3acc6ed824f1fe21f440ac83e31cd63d5a90ececb0f860204753921d0fa21f3476587c30452491c2268dd505920b2caa8902d0fb948763e68035210e3b2c3e18229243a1f4476587c301023a9c01a87c51ac249243e6833b006a0f8c69d81591d9639ac84387c3045248a49fb90cf294e351483f94a3244a39946eb521d8fa2056491493f7243a42448e78ddb2aad476e3e687c30f96020419d91db272a3a82695c7c51cda13c4862501f8f9a3c74569901ea8731f345ad8bad0fa21f04526906d129626fc815952128723b2c5079117283e36e494d91dd221a34ac5cd813f089e1f0c4ea946907fe2c9419d8b371b4e071c1b890a702c6452cabd8d87023611347d0924b23b64eec7ff904524ee347c8804da78f9a2d6c5d687d10f822934836894b137e40aca9094391d96283c88b941f1b724a6c8ee910d1a562e6c22783ff164a0cec59b90d11dc611341a68da70f9a2d6c1a687d1089a2eb43e08a4d20da252c4df902b2a4250e47658a0f222e507c6dc929b23ba44346958b9b089e1f0c72d89d528d22c9419d8b371ac2352c83c81c9011232ac75c8d331f5e2d6c3e88b25166e0c0c5a393bb1ffe410480c8d9b26de49dc68f91009f5f3ebc9288e3d1eba1f4271ece3d1ffe410480c8d9b26de49dc88092a924122d247ab86eb063a4cc493f940f21664084a558a23282532ae3e68e3f069a3ff43e8844d23ba44346958b9b0f8204fc2278ecb0f8641b44a589bf13aa51a41ff833b1fb23ec48678cab24a2384c3e08ecb0f864bb474481e32345384e7c08d81044a384c3e6844f089a3b2c3e191dd1f02089491392991f72433c5d68a4d20da252c4df902b2a4250e45079117283e36e494d813f07fe35841e78ebb1c1242e4a1892311f3a1d948148e951c3a437ca544e139c261f0466081f724c25342709ce1324323e7c80183c92a12437c6628d450e5e1f743b291e49b4f52dc6a09499046241d4027922715a6398c8818e3d1ffe410480c8d9b26de49dc8808b471692492c6d3831d24c141163e68b5b249631343e0813f0fa2113c5268ecb141e1f0c1ff8b2523ba0cec6b0936f19b2411492d90191676366c90a8ecd27d255cc77a87cd1d961f0c1068a4d141e0cec118908b069a0c5c7f091b303f250c463c4ef59dea17647ba8d79092a3cc456a8de09f431f345ad87d10f822934836894b20565484a1c8ecb141e445ca0f8db925361f0c4ea946907fe2c948ee833b166e35848e98d4500923e84731917318ce4eec7988d1f1ffe50c4880927719b2496c8798b3a9a67507469992269c271f341a68ffd0f820ffc76f82b71c26398c1909261212934ae3e687c11d961f0c3e8833b08624d2c1b18d2b21a252cc83e87cd2a2a34ac1b187c11d961f0c9a5843105ce376ca5b9499228e334c744838b06f63ee40f5913aa0fb3f3483e9451071e0dfca4c913b20f207246b854b38f9a34ac76587c30fa24d2c218844f07fe35846f68d5b270e41541738ddb2932451c0278cd32966401c1c58e89256e3ee29c3c7cd1d961f0c3e8934b21a2113421883ff06763f3483e9387069a514412c838f06fe52640b281c91bd646547408d45225e4bb2886c7cd0f823b2c3e187d120da252c88680af01623d8c79e8a4d141e1f0c4df902b1ac239b491a4f639ec64d2c87c94da9ec71f3c6b08f630fa21f04526906d129626fc815952128723b2c5079117283e3d745ad87c1149a41b44a589bf20565484a1c8ecb141e445ca0f8db925361f0c4ea9469164a2cdc71e93ef2202373c5a38b4924960c748e9943115d24f528efc7c11d961f0c4a589bf20561f445268a0f246a5484a1c9117283e3d727b1c6451ec544363e68b5b0f9e1f443e08a4d20da252c4df902b2a4250e47658a0f222e507c6dc87c313aa51a459291dd06762cdc88691df20ea451c0b28ad32386393491a953b220651449f791011b9e43c463c8d152861477e3e787c1149a41b44a589bf20563b2c50787c323be4aac91a51dfa0da252c4df902b0f821f44526952128723b2c5079117283e3d745ad87d10f822934836894b20565484a1c8ecb141e445ca0f8db9253635841ff89d528d253fc8ef91eb0f9e356c6f68b25166e38f49f791011b9e4aa498c87cd16922d1c18e924b23a61f443e08a4d1d96283c3e1906d12962754a3491dd067648146988c791c9a50c2902cd6116922d1c18e86eb281e492c8e987cd1ab637b43e08ecb0f86396c5268a0f13aa477419d906d1296358478f8e4d200e39845118fd9240a3fa46d9510d8f9a2d6c19d87d129fe1f3c6f687c1149a41b44a5952128723b2c5079117283e36e43e183ff164a2cdc7e6905505ce0b8c226919729a64ceca4c92351d724a6c68f8e3d294a3c3ca6d921127de44048789173221951463e68ecb0f861f441ff832b20fa4e1c1bb8f8aa3d71f3476587c30fa2477419d84312696))))) (q (q (q (ReplayFast.packedGroup 6 0x40ac52694491d96283c73e89d528d2538c98087cb221a313c62891072ace2e6c8e3903f222e507c6dc8b251e3a49e43e38ad3219e4e0cabb9103126e3ffc9ad946529022eb46ad94c29cfb1f343e88b9b1d961f0c81287bf0f8a4c043e58081067641b44a58b251ac22cdc7328e7d18c248843e687d100920ffc1978e5ea78f1f345ad8b9b0fa229347658a0f204a26fc8e3903f0f8a41b44a5902b222e507c6dc929b0f7e2cdc9dd8fff26022c943e58d1f220249dc9f78cd91e3a407ca0487c69cfb2d6c5268ecb141e26fc8e3903f2056445ca0f8db9189e314488387bf1cca24dc6dd8f4525361f146a892991cfa3ce49dd93c71ffe480c7ae90f3289933ce32390b90f86020476192b519e633dc7a08c8b27ce3a74a1b4f67a1e64fd2843c937240540963e887cd204a2c8c3e58ecb0f861f148438e5b141e4c0452689c11ece471c511903f1b8e3474a0f90272aa241b4a0d894b1ae648d462387cd149a3b2c3e18e5b141e1f1481287cb260227048e3903f1ece288c68e941f1b8e409c836894b1ae648d494d941b0f9e113c5d6955102b22c8c1148c4f18a201240178f911d522e6c1f08dff1f1a34ca623d41d188e2e6c78c55518f9a554476587c300f631546298c4d204a1f2c3e293011ece27048e38dc71cb6283c81f8a231a3a2934a0f90272a0649f40ac912316463584843822920da49aca0d894b0f9e2eb46b9844f274a48d469c929b1e5e10ec9a18d3f1d9249fc73590e9199e4ad49838e991736422c19b92b71d8637fc8bd94f927d205e466a8d7ea2471f345ad902516461f2c89190871d961f0c3e28a0f13aa40043e881592602528c52689c1221e36e488b941f24fa3d9c91a929b214a1f1c56a947d237a428c78b83e31986440c4a58b9b1cd6524ca348fff28625194aa68dcf24ee4334a0d93b51dc234e2852c7cd16b642949258c5326b22e6c3e88a4d1d96283c80087c30f8a40943e59301221e445ca0f8db91ece48d494d927d138205641ff89d51646448c8438b3720da49aca0d8eab12961f3c7ff9469274a50c49d18d39268645f4839924e9a731f3c09f8ecb0f8634e488d50a5a6b22e6c3e88a4d1d96283c80087c30f8a40943e59301221e445ca0f8db91ece48d494d94a316465074a0d8bad1bfd4d663e687d129463b2c81287cb02b2421c1ee8e6b26b2506c6235359a4d64d62812c7d10f9a1f146b09087204a400c998927f214a4ad486490e50f9a432476587c30f8a421c8128d5b20da400c8528ddb1ac24cc493f92b50f9e056473583ff01020cec11482751f8637f484592b71ef24dec6ea8ec326d642dc6a294f902f24ddc27d91aca1cb35048728d4b1b3d422e99d8ea31b3d43263e68ecb204a356c3e7813f210e400c8528ddb089e056473587c3089a0ffc04094a321923f0ca8f8e890876422c7f087c3045207cc0fb8d0526d53f867f08d451d4e07ac9b8508b87ae05641ff8e992aa21f0484587dd292a5342864c7cd1d9640946ad87cf027e421c80190a51bb6056473583d7089e1f0c22683ff067608a47598ee3248e0d3486450258f9a3b2c3e1815907fe020419d9087045240947ab8eb924fa4b2408f81231bb640b469692d31fe232643e690251eae3b2c3e18ee501020cec3e28d61045213a490e87cd1d961f0c3e28d6109d20cec8128f57210e3ae4964811f1bb63fc404092d31a5a40b4091927d02b20ffc1148ded1cc23c7c6cf94a3280a351475991db2aa20c5c64e8e991e49487690e94a30c8e3bfc79b85ab20e2436a64ccc990f9a3b2c3e18ee501020cec3e28d610452528c93d8c610c8e3cf4a1385ab21b53266a028d451d66476caa88317193a3a64792521d8f9a1f3c19d8ecb210e1f0c75c92c9023e376c7f890cf01024b4c696902d024649f4226815907fe48743e38229280a41ac6a28eb32506476caa8831719324d8ca9287dd076e3a52812c7cd16b6293490e8ad31d964e4c3e18ee512965484507903f204a37240ac83ff0f8e020419d87c51ac2421c11492b71c123de485c937b2a3a507c8e18dd521e252ec6a782e31d8631243e7941b164a501475c8ebd16b61f3c76587c30f8a4e4ca0d8b251a9e4ad48788a4d141e252ca90903f2a3a507c32390b729f245d427d89371dba3b2c3e1941b164a43c45269521141e40fc8128dc92a3a507c8e18b371d553b769f78edd246a440c59b91009d7b2754aa592351d7a440c9f78b3722013b768158edd13822584691854126c131263e682e318921f0c114928324f24afc9b190cf29ae4dac75c93349d7b405469a54bb8f9a2d6c76587c3010208a43e2937b210e4e4c6ea90f1243a2b4c5268ee512965484507903f204a3724704951d283e470c95b9247217211340ac83ff06763584a5d87cd1d961f0c3e290871baa08a495b924701024dec704844d07fe0cec7258ebd1bb63504868902d1dc643fc1a68d45256234b4a698ec919ea1f3c79783c9027e3fac6be87dca9774ad487289d52a9648d480a94bb0f9a3b2c3e187c5210e375411492b7248e11341ff80810676047c75e936b1b6a4154935902d25864b0476b93c5069a4a7a9e2cecb0f8608249e254bb9bb635048688b371a6a40b4771907921fe3ff41a68e3f227a4ac473194bb15d2361489491771b46449c9f750e58f9a3b2c3e187c51d86358485c92b5210e375411492b7248e) (ReplayFast.packedGroup 6 0x2e6c5268ecb141e26fc8e3903f20da252c8159117283e4c043e5833b164a2cdc3e18ffd0dfe1bf47e68ae9209a41548cb8a23246a43aca38954127423ffca9b87cd16b63b2c5079025137e471c81f87d10f8a41b44a5902b149a35848268ae90f7e4c043e5833b1a7a3ff47e69055232e288c8758b370f862c9488b941f246a51c49d0954105ce0b8ca4c844d0dfa1bfc73289370aea53fc8fe808107fe37b46ad94d32676370475c91af256e3cd471393ef1d2e3e046c08fb92532359c7b99273250655eaa9bc7cf175a54dc5ad8a2315d21efc2ba8f2b137e2eec5de942124aa550ca0e93e90eba4bfc6dd90971aa63394926942f23d954de82090191b364dbc93b95371e6a4cea901c7cd16b629347658a0f238e40fc8159117283e36e456991c3164a440c7108fff28d21f0c3e5808106761f1472d8a232406499c63c94651f62373c59d927719b2496c9a38b4924965284675526796b629343e28ecb141e1f0c217842b06062d1c880927719b2496c59d8c7924ce50c269ec7cd16b63cf405880af23fa2e6c3e88a4d1d96283c81289bf238e40fc3e2906d129640ac88b941f1b721f0c3df93010f96020419d8b251ac20ffc59b8e5b066239b45119235253634f432385751cca47e477f9043126e347c6838e211d723ffc79a927727de336409f8eb1213e2d6c3e687d1149a3b2c5079025137e471c81f87c520da252c8159117283e36e43e18d611e7a1efc736923525364c045928d3d1a3e38843e585751dfe399449b8f3527de3c7474587cd1d9647f43e887c50f86358469e864723f240943df93010f960cec1988f3d2086341c75c857501023ac478e827524f23f0c3e390cf1d123e148c9921328f64b54855509fa13e3504a4c8d87239255ec878925b167643cc9b48dcb12c6258469191070a82463c8a54f35966e48248808dbb168e52845a44d3d8f9a2d6c3e88a4d1d96283c81289bf238e40fc3e2906d129640ac88b941f1b721f0c6b08f3d0f7e39b491a929b14460cc45cd9301164a1f2c59b8e5b13aa4434a348eb11a7a353493f8e4f217215e42a68f351ce6477c8688f572846422449b863b1c423f0c78e9279192e19347ff92030f8e2b4c63c90cf19fa1d94a328dcf0e5e511493b8d17241e363466c8d15281134f63e687d10f8a40943df93010f96443475889bf20da252c4ea946906623cf405783ff1a7a1f345ad87d10f8a40943df93010f9644344ea8a4d1d96283c4df91c7207e41b44a5902b222e507c6dc87c31ac23cf473692352536288c5cd8b25166e396c31c893728024da47ae8e211ffe51cc78e87c715a631e46e78b3b15d249dc66c907724b551ce3e68b5b17361f445268ecb141e40944df91c7207e1f14836894b2056445ca0f8db90f86358479e87bf1cda48d494d93011cb6288c4ea8639126e50049b48f5d1c423ffc94c83311de61f2c8868eb128d202c405791fd06762c9459b8eb31a825264a1c8d07239241a4878920921e651ca69ecd3d27765264abd53bb8f9a2d6c3e887c5204a1efc98087cb221a3ac409f89bf20da252c4ea9469149a3b2c50791c7207e40ac88b941f1b721f0c6b08f3d1cda48d494d8331089a113c05880af23fa2e6c19d8b25166e34f4759909f1a825264a1c8d87239237b46ad90f11e3e4eec68f8fff220249dc66c925b167649043e68ecb0f8640944df87d10f8a41b44a5902b149a283c6b08f3d0f7e39b491a93010f960cec5928cdb248a3fdc6bc848d21e6516484352419a8654a472c8eb91a5a49047d04ef38fa21f1481287bf26021f2c886813f1e5e37b4a8f94389a7b1f345ad87d1149a3b2c5079025137e471c81f87c520da252c8159117283e36e43e18d610f7e39b491a929b144643ac8fe8b9b26022c943e583ff166e353c7e18f1d24f23a243e38ad3220634f47ff8ef319ae491480f8d8715d24aa48da8f8724ee2cec181910b19b13bce70e8ef2a3fb1f4481287bf0f8a4c043e5804923fa39f42ba857b10b64434a7a8d851cc63cf4a618d4f1cbd398e3e69025137e1f443e2906d129640ac52694491d96283c3df91fd1cfa15d44ea946929c64c043e5910d089e04fc1ff80491fbe398c6318c6718a2313c6268b9b0f86020419d80dd04563e8272fcec31f9547f63e68c4f189a1f4481287bf0f8a4c043e5833b260e1d948fe87c69cfb1f4402490250f7e1f1498087cb1ac20ffc73e910d027e397c31c949d18b631747c98c6b23b20f2c24b8f049cbf1f3472f87cd16b640944df87d10f8a41b44a5902b149a51247658a0f1cfa2754a3494e30f7e4c043e5910d189e314488395671aa22e6c8e3903f222e507c6dc8b251ac22cdc3e18f1d27061f1c5698f392aee440c8808fff24ee3364a049465286251349ad4e5f9cbe40944df87d10f8a41b44a5902b149a51247658a0f1cfa2754a3494e30f7e4c043e5910d027e451c02487c301020cec6b083ff214231848bc8e63253236140b194991bb63c3c83c94391ffa38fc6f692a722e95136a7b89369cbf1f148128e7d137e41b44a5902b149a51247658a0f13aa51a4a718c4f1aa2530c9c18f39278d4886a329480a9871f343e887c5204a1efc98087cb221a02bc4df906d129640ac52694491d96283c4ea946929c6113c09f8c51189e31345cd9499089a3e829c1c7cd16b640943df8553137e1f443e2906d1296)) (q (ReplayFast.packedGroup 6 0x445ca0f8db90f8653dc91a929b23ce2eb49fa89d528d247f45cd87bf26022c943e58d61193a4cc493f946b256a42cc3e687d10f8a3584998927f256a400c76587c3204a26fc836894b2056293450794f7246a479c3df93010f964fd488689d5067634f4a7f8b9b166e41547518c6f1f9a50e47e18e69069a3c7493c8937240542ce7ac8f791d8642cc68f95691c4248249258fff28ed32763e68ecb0f8640944df87d10f8a41b44a5902b149a283ca7b923523ce1efc98087cb27ea44348fe8d611e3e32745ad87d1149a3b2c5079025137e471c81f87c520da252c8159117283e36e43e194f7246a4a6c8f38bad27ea2754a3487bf26021f2c88691fd17362c9459b8eb929aa1f3475c8ecb0f8640944df87d10f8a41b44a5902b149a283ca7b923523ce4fd44ea87bf26021f2c19d8d3d29fe2e6c0408d61166e41547258c6d1f9a50e46968ff121660d34992948d240618e449b54d5a6764adc68f8e2124123ffc93b936f218e40646cd8bbb177a50749f4871f0e420ef4a6a90451fbe340264ecec91eae34fc8598ec3256e415427894392ad209d493c8c9d168e43c418195092a4951de93b941d28ed53de3e68d3d23fa3b2c3e187d1204a1efc3e293010f96020419d8d612a163824a7b91971a564cac82a927f0af24c6494a948d1f6234b494c93b098f32d6c5698a4d0f8a3b2c50787c3246a440c880927719b24dbc92d90c71676406463c8d9b242a50c28f3c7cd23ce39dc6ad8ded27ea27543e890250f7e1f1498087cb067634f4a7f91fd173626fc836894b20563b2c3e180811ac2293459b8a0f1e3e393496d90691eae42cc91a8fcd1fb234b4a46834d253218e449b8d072406423469851e78f9a2d6c73b87d10f8a40943df93010f964fd4886813f137e41b44a589d528d20cec69e94ff23fa2e6c5268ecb141e471c81f902b222e507c6dc87c301022c946b092b71c123de485c8ec3246a42cc95a8d492536347c71092091ffe49dc66c9569168e2d248f3953f281643c46c4930d0936082ca188cc921e64d2495292691e1e3ff476283991f2e361c81d8d85293a3d0489a90daa07740ec71f942f19f61d947e38e1ea4d33b2c93487c2aad32d6c5cd87d1149a3b2c5079025137e471c81f87c520da252c8159117283e36e43e18e09246a4a6c3df9301164a358468f8e211ffe1f2c9fa89d528d2482493b8cd91a92288c95b910d23fa02041ff8b371cb6496c59d90f326d250c4ab494012a56345498693f9126e4f1ca4e957918aa355c1398eb50f9a35243e5833b1e123cb47198daf1bb63eaa75aceb51ffa460c574916e9cef2d6c6ad8ded204a26fc3e887c520da252c9fa89d528d22e6c5268ecb141e471c81f902b222e507c6dc87bf26022c943e58d61166e1f0c72d8e4b1cb219b47648c97235e465c7308a23246a4a6c68f8e2124123ffc93b8cd91cee1f3473087d1089a1f146f68ec91d72353c9fa90250f7e4c043e58d3d29fe47f476587c323ce54fc8789211269236a462082e720f23c3c71f8ffd254d39de92d8b3b21e64da4a18940113d239dc92989371a1e1934a70933d2256161c6c84da98fa20ffca4c8da91a814fd65ad87d1149a3b2c5079025137e471c81f87c520da252c8159117283e36e43e187bf260235843238d3d27ea4aac91a929b144637b48758e65126e15d48fe8b9b164a1f2c59b8e5b1a3e38847ff940d26763cd493b8cd92a1a4a9c6e587cd1d961f0c69e87d1204a1efc3e293010f964fd46f6940d26764adc8758d6120da47f4a8692a71c7e3b546a78d5b1eb63ae4a0590f119c64844a6e87c69b97496c59d90f326d2372c4b189610a163f8c3e68ded0cda343c6ad8f5b235e3ae499d92b71b824eb43e187cb01020cec94c862f28c65174a308c911b0e355c6779133213a1f1c24e8d6b1f7d54363e68d5b1bda3d6c75c933b256e1f143238df92a1a39942ba87c301020cec6a192b522ea53e424f8d0d1e82518c06b94611922361c2a08d57213950363e690250f7e1f443e293f52a1a35849d68d5b21d639942ba864726021f2c19d8d3d29fe3b2c3e1808120da392c70e92b522ea1134a7c849f209e34347a090430c76503463680d7248e47fc2a090bf219e4d84a4f53f58fa21f146b090250f7e399449b8f2b23fa2e6c5268ecb141e26fc8e3903f20da252c8159117283e4c0459287cb166e1f0c9fa87cd1a7a1f4481287bf0f8a4c043e5833b1ac2399476587c30102342c72586470aea45d494c80d728ba18eca449055175a43ac49b8f2b23fa2e6c5268a0f137e471c81f906d129640ac88b941f1b7249fc72790b90a9a4bd47fa85af0b4e3d5c7bb8a23246a3ec46b18f75192e4a6c64193550eca50746dd909724623e729facd2b246a2ba48268d1f29424fd4710903c9a171f1481289bf20da252c8158a4d1d96283c3e18d0b232e48d2685cb5b1d96283c81289bf238e40fc3e887c520da252c8158a4d209a2ba46b087bf1cca24dc79591fd1736445ca0f9301164a1f2c59b87c32a8238847ff919727e955365ad8bad0f9e440493b8cd926de496c8638b3b203255346858d9aa7eb2d6c5d687cf1446528493b8cd926de431c80c8d9b2a8650746dd909724964f549fa54a1a38e40fc8159117283e55048808dcf168e2d249ea94a1261543ae3e68b5b0fa21f146b090250f7e399449b8d3d23fa) (q (ReplayFast.packedGroup 6 0x455ca8a87cf06c649f493587c51ac23b2c3e08647277a3f8c27784f11a3634fc7979239220e557c51184e9126e3cac836894b149a2eb44e98db327ae4aa493b8d6f2322348463e8f1728222ba482b4e259d96274c3e2906d1296424caa591570f9e1f049de8d61149a49ac1b18e25175a4df46aa820b246604941d79239026e3e5c59195251e5e3b7c13a931120de395c5078f8300ea1b8436e8de9222e36e475c8db12a264e9c24e941f250a3de485c9235253637fc8098e6b1d92346c38e8719216a4ad4a7c8f6d19fe35a29bececb0f8a1f046b0937d2a8e4f6c86c537d949a3b2c4e987c520da252caa58a0f1ac2455ca8a91072a1e4df48e994e3227a4c7c1e58e3b16b61f147658a4d13a641b44a5954b2126283c88b941f1b724a6c78991572a2a2eb49188d351b462b4c9b68b232746513c87994469b472d6c7898d35166e2eb4a328da3255249dc6b7919115d2326a71dd37d23a6283c5268e3b28614c7e5ad91572a2a441c76589d30f8a41b44a5954b21ba1f3c3e093bd1ac229341fd8363175a4c7c7928e050f7e26fc5698f2b1cca52446e4893726fa386c774935b227a4054abb94650716368c954931324ee4334a8d537d989a01ec9be51578f8a455c3df8d5f2726506c3e54d5faa8e358476587c10c8e39846af90b71d4613bc86a948f0bfa3f2a6afd5471ac23b2c3e086471e7e13c42778d5f291a3d5c95085fb1bcd4a867e392a0a2af455ca0d87caa2af1f346b08ecb0f82191c3e8833b22ae0da41718253257a43ec6f687c3010210c49fd831324d644c28abd41b16b6358476587c10c8e15d49478f2b0fa2274c5929157149a399449b8c7f2a6636dc7d48d4d02ba322464389bf20ba3bb4a0194fd1fc6507c8dc90251c92409c59b906d1cb610c45078df3292e34446748d23129636f49828f431e724d6c5748a2329423aac9ff905724ee35bc932905a98ff1f346b08ecb0f82455c732833b0aea191c86891b9010210c48128c7f1ac23b2c3e091b90862020432385751a8e33846f38d8728c645d26a3c7cd21a2409476587c10aea358427884ef1abe46e49d68ded0c8e4ad470e8d471cb219b469f86ed0dce343c2898de5235e389a63fcfe3253252e462c8ddb18fd46e681287c2a2af455c3e68ecb0f8246e48689301067615d46b08647010210c46638431010246e49808d611d961f048128e2b272e4ad4a318d871bcd4e5e6b08ecb0f8246e498085750c8e38ac8ba4cc79fc6434c2ba92990c72318466392b71e7d455e81287c29c571f340408ecb0f8243446b0864719c239646a386ef1aa638ac6ed91571cc2351495b9496a3731f345ad93011d961f042ba8f2b1ac21f444e9836b2372358476587c10c8e4af28dcc7c3141e4e4c72d84312372071c09093971af626fc6f98bab278234448839535277e293473295331d1207940f381e1227a500c96e8db9126e3a4c51190fd2536252c6d9923120f6368c5748c7aa6033b2c3e085751ac2191c9808efb0f9a353419d80810862071c7148eed1cb24ad47f14efba9221f0a980c7cd04b20cec76587c10aea35849808efb204a1f0c04084311c5e38a46ed8e591a923b0c6fa5301a6021f3412c833b1c5e46646528caf06563da2980d4910f85409676587c10aea52446b04ecb8f9a3b2c3e187d1204a1efc3e2930129ee4fec9a589bf20da252c81587cb01020cec5268a0f22a6514477191c720aa465c91a51c78f9a1f445268ecb141e40944df91c7207e1f14836894b2056445ca0f8db929ee1efc3e1934b1f9e2b4c8e19301164a440c71087cb067602048a9945107fe10c48688ee31e1e41548a394a5027e0d8ca598cd31f320dec1c58e891f363ee495b933aa7f74fec3e651538f9a1f4481287bf0f8a4c04a7b844f0f963b2c3e18431269602040b283cf1bb6454c71794db270e4344759837f071e41e48b38e80a9ef1f343e8844d16b61f343e88a4d1d96283c81289bf238e40fc3e2906d129640ac88b941f1b721f0ca7b92352536479c5d693f513aa51a43df93010f9644348fe8b9b06762c9459b8c9d1e5e52249e6951f256e31c468f8e2124123ffc93b936f218e40646cd8bbb177a3b34a0e83bd2496083492b8c78aa3f1f345ad8c9d279a1f443e290250f7e4c043e593f5221a04fc8f38f2f2a3e3b2c3e189bf20da252c8158a4d141e53dc91a8ef305ce5264a4491c7207e445ca0f8db92536288c5d689d528d234f48fe8b9b01020cec5928d6107fe2cdc847950509d224dc7ae8e211ffe50040e3837123923e2c9c890f11aa6320463c954d28322b52a00c7cd16b61f445268ecb141e40944df91c7207e1f14836894b2056445ca0f8db90f8653dc91a929b0f7e4c0472d8a2327ea27546b08c9d2a0a13a449b940126d23d7471087cb1de60b9c886813f23ce3cbca8f8bad1a7a53fc5928b371bb652dc83a823115a62ba49e955058f9a3b2c3e187d1204a1efc3e293010f964f34a44908f137e41b44a5902b149a283ca7b923527ea3bcc173910d027e479c797951f23fa0ffca8294b7038e0dc46539554a79b1f343e890250f7e1f1498087cb1d961f0c4df906d129640ac5268a0f29ee48d49fa8ef305ce443409f91e71e5e547c8fe8d6107fe400c998927f279a329c95a9505236e071ca5b4c9d96b61f445268ecb141e40944df91c7207e1f14836894b2056) (ReplayFast.packedGroup 6 0x434ca3587c50f86020411490a925f253949bd92cca1532d6c3e687d105c64bc44a58ecb13a638943e28d610f82191ca35836f1f863c743e39279219e3cf45698bad04ea549486983fb21521f0c11480810f8a42ec821937b273542a64e09469149a552c6a790a9234a507c50787c3246a4054114808121ba37248e1833b173635148a08d351ffe535c95b8e391eae367c79b94f11d724b4c75184d7258e320c7a7817901a1535e3e68b5b0fa20b8c1b78fc3149a3b2c4e992f11296552c8d2941f1e3a2b4c50787c3246a08a43e383fb188a51ac712936b29ae31240b6914313ce4e8ca189220a1a73cf4765946b0f8a35843e086471c4a1efc2ba90d323ba4ce4a5394e507825312a53c7c51ac23b2c3e086470aea434ca358d45294e4adc79f546b8f9a3b2c4e9946b0156252caa5952101621f447128d5b0f9e1f146b0933124fe4ad45d690030f82191c5268b9b1b161f146b0933124fe4ad476587c127b2160485b8ec31e6e387426b8f4f0f9a2d6c3e88e251ab61f3c78e8ad31d96274ca3580ab1296552c86e8a4d1b921f143e093d90aea2704227900306623f0c22682752a4a55bc84989371b9a507c8e18d61266249fc95a86470f7e1604761908128d20feca7887c724f20cbc5d6833b173642a48458a231e5e55ac97b8d4522824f2499690151a6a3ffc8d68b5b149a3b2c4e990931b9a507c80a87c51ac238940bc817513ce414ca3293d729022c94a2b93dd27c946b68d6911f21b5362e8688b372152288ca9391a5283e362c74287cd16b63b2c3e087c51ac21f448688d8b126e29344e980ab1296552c95a90a9234a507ca909527015e0fec32393fd274a1f1c56987c3141a470caa392ad210650b46c9932f2a3218d484589c127ba2ba49799379217a2c94aa08cfd2a764f42742c7bf0aea434c8ee8e851e823a74708929b21e248c469a8f9d16b638945cd8fff1d961f043e28d612662191c93f92b50f7e42ec761849f21a61f0c72d89d31c22283c6fc85751e5626fc49b8b371ab62eb452690b10eca43b46798ae92436415c6d9939d282247b46d28d2119b13e7656a8f9d28ca5074aa193d720bd362e8e08e651b154f663e68b5b1d96274ca3580ab1296552c86e8a4d0fa238946ad87cf1e3a2b4c6e487c7200609d4a9283311f861f146b0933124fe4ad45d687c10c8e2e6c7f18f3f27b23d04aa492b71d861f0c5078a23234a127c04092351d12507c94d8db51f02324c8a18d4522824e8c86d8d1309f63ffc49b9481233e5192a35c7cd0fa2356c3e783fb0f8a3584998927f256a51ac801833b1d961f04323906d22ae311462582e31f8609d478795251ffa3abc3e687c5256a0cec32385750b0242dc3df8e1d1d864354a2190811eb23cdc28090671e5e48ba757cfe31e7e4d347a092b71d861f0ca7c8e8909f6419c7578db4a2af1f345ad8a4d1d96274c3e287d120da252caa58e252662358493f92b50f8242a48d2941f2a42549c511844d166e0ceca7f8d5b0f9e0feca3590030c8e2e6c8ab8e6b29be15d42c09047216e1efc4e08e1d1d861f1c5698d4b09ae43546b68fc7264d35b6a3490811eb23cdc8e185011e5e4bcc9bc893701a600ac0ba8d4113ce4e9409e95310f8628346b68ca7202a4f6c84190bd0c6a4eccab78b2519fa51946c6953b28ce3ffca2254df8f9a455c735844d0f8a41b419d94ff1ac24cc493f92b51ab61f3c8018ecb0f82191c7f18f3f269a3d0495b8ec30f86491c6a4849f29f2020427d80d71916419c85f94df197254928abc7cd0f8a41b46b0933124fe4ad46ad87cf06763b2c3e086470b060f2c7f18f3f269a3d047bc8ec30f86352424f94f9010213ec06b8c8b20ce4e9474e8d451aae505c87692d09c4b38943e18ecb0f8a35843e087d122ae1f3c9de934d8f8a551c9ec904f09de4d32712c7d122ae1f3c76587c11c4a1f2c3e293bd1ac2191c9fd923b29c244543df53fb8f9a38943e5843101020cec9fd91570f9e3b2c3e087c5277a545411493a5222a4e4c857931521a236846a08ddb266d54568ab95150f8a41b44a58ecb0f82191c52689d3126e45943df89bf21ea4ab47a287cd0f7e38943e5843101020cec9fd91570f9e0fec1b195151cb63b2c3e087c50c8e4ef49568fa9256e3acca468e39253252e49628c6101ae31640928d4519063c941c391989f531f3476587c10f7e1f1432392ad141e41b44a589d3126e3ea44df90f522ca3caca01941f1b6e409c94d87cb06762c948ca910726b64e8c710904916b63b2c4e98fa9137e43d48b287c10f7e3caca01941f274641b44a58b3722ae2eb47048a231b664aa46c19277167635bc8c893ab15d2415a824d48d1c724122712ce25256e3b2c3e291570f9e1f049de8d611dfe13bc86c4e259d96274c3e2906d1296455c3e787c1277a35843238a4d24d65454712929904523f8c3df89bf20ba13a479589371dee3b2c3e2906d12961f0471282290f7e358432391570f9e4ef494c8fe32a2a346c956926e9a37346c7124ef7aa963bdca988963281e542c26d850d1a4d49be3e284e9126e1f043df8f2b137e29344e9935b21fa258ca0784db0a1a1b749374d1b949a3b2c4e987c520da252c84987c104521efc795954b20ba500ca0f90dd204e4a6c78992311a6a358432391570f9e4ef494c8fe309de13c44df8e5b1a3643845074d1b96b6)))) (q (q (ReplayFast.packedGroup 6 0x36e43e18e5b0f82417479594032a7a522c94d8ae92739436686c8b252746440493b8cd924b62cec57493d4a5eb1f146b08ecb0f824bd46954c538f8a51ac76c8a0f1dca26fca2a8ecb0f7e4efc52689d31af654cc6dc87c31cb61f0482e8f2b280654f4a45929b18a65074574939d96b62cdc3e28d611d961f043238e2517364e749ff92a9206a49dc81e8cd9243e40646cd936f175a506c9478b2528163d9a79fc7cd0f8a51ac76c8a0f1dca26fca2a8ecb0f7e4efc52689d31af654cc6dc87c31cb61f0482e8f2b280654f4a45929b1ac2399404086471e7e3d047089043246255246a480b123423b0ca2e8ef10f8d55263e2946b1db21f0c72d8ecb13a6283c6bd87c11dca41743df95331e56500ca9e948b137e51549df8e11246255245118d610c8e3d045268db9253602049238e9d28ba1f345ad80ab129643c43e28d611d961f043238fe30c76399449b93bf1e5651ac3e88a4d1c4a2e6c4e98b371a6a3ffcaa590db27ae2d6c8788b371c4a2e6c69a8fff2a961f146b08ecb0f82191c084853b220a507489e8d5722662ba46f293ff1edd4f5e4b08db327ae4aa493b8cd924b62cec8798c7d164a3c5c93e941b24d634fc5d692f32ab64ba2923c7cd16b638943e2946b1db251546b08ecb0f82191c7a08ee50f7e410c92387c31cb6274c5078d7b20ba54cc79594032a7a522c4df93bf1c2248c47f1863b211251fc5268db92536399404092f106761f445cd90d11916350478794ff01ae127c24e8ed51d3e11347fe8ae91c3a4fa471f93ff1b8238d40888545217e498c6ae92e91c2a4bfc99f8baca8bb1f345ad90f10f8a358476587c10f7e399419d87d10c8e38945cd80d728ba2cdc8368d351ffe552c86d91051aae4b449f393070eca505aaa5cb5b0f8a35847128b9b1d961f0424e8ae927d24e74880927719b2487c92d90191676366c9ea936f164a506c5d64ee58f9a515476589d31c4a1f14a358ed9141e35ec3e180810fa24eb41fd92f1067635843e08647149a4e942268ee5045243444a594ff2a96445c6dc941f229e1f345ad90d11db21f0c0408a0f06762e6c27884e9197e42bc5698d411d66376c8e190ff1d4e507489e8d451a5a4a547ab923521724054a948bad15d2497a8a7cf3f229e4adc9bd8d411bb63c3c9238ed521fe3ff471f8d451ea23d2c71a8273236236b416990bea8ab1f343e2946b1db21f0c9d692f106761f446b08ecb0f8215d42bf85810f7e38749d2945509de13a430e90d9215e423c74754558fa21f14a358ed90f863b2c3e085750f7e3b949788d610c8e453c75987cd16b61f4471287c528d63b643e193ad1d961f042ba87bf274a4bc48688d610c8e3b948a78f0f069a376c6a08a4d13a6283c6bd857f0b024314a8e941f1d8e409c4a5954b246a4a6c4e0946929fe3874a2a8229089a0fec5cd924728b61f343e28ed90f8608a470e833b1ac23b2c3e08647283637b4a9494611d723a2476b906b04e636b46a0948721b5516e5d690ff283a44f4a2d943124623c1a8a7c7cd229e521ca6c53ad8f9a4bc4a35833b0fa21f146b08ecb0f82191c3e7941b1bda4eb476c8f1f0f86020496f85750afe160485b87bf2a5239843368ee51d72325c8d792b70c3a3f4483591f30e8a1d2c3a48d41227e53648a752df9d96274c3e2946b1db2283c6bd87c31cb61f3c6f68d61149a1f0496f8f3d09d2393449b8a232a3a40748b2941f2a4e48d494d92b516b61f14836894b1ac213a449b84f10f9e3894a0d8b251bda293476587c121723b0c70e866d1fa21d2c69493af26d24e8c7108ae91f664fba96fcb5b1d96274c71287c528d63b645078ec71af61f0c04087cf28362c943e88d610f82191c5268f3f2a923d04a8e941f204e4b7c772937b129643c4aa58ae9205e48d4aa08e2127de2cdc88052b59cc24ad4a4652df96b63b2c4e98a0f1d8e1f0c6bd87c12a925474526941f204e1f143e78e2528362c943df89bf1c224efc68f90f32536388496f52f18f9a2d6c5268ecb13a60b8c978894b2a96424ca358f1d24f2283c88b941f1b721f0c3e78d4f0f8a35843e086471c4a506c6f68b251e3e42dc8ba92b528fe55246a1923515d240bc24f94f92a8237947108d0327de502c59b9100a4f33b643e24f1d8f9a353ca3587d10f8a35847128ecb0f820fec1b78f1d24f21f1c8678c4b1f8638b47de93df0e6e3f7c9b18e189f871f3462587d105c63c743e3836f1f86353ca3587c31d121f146b08ecb0f82191c7128ded1e3e42dc8ba9299256a51fc79f8d43256e51846da8c6d1b0e4ae439a87391cfd4ad694c87c30102186495a90691bce361c9634c4b8f9a1f4478e827506de0fec6258c451a9e51ac19d87c51ac23b2c3e086471c4a5494869844d1db21f0c04094b90f9a1f14a3587d121a63b643e18081089a09d41b795251e3a1f1c1718fc307f64bc46228d4f0676358476587c104524b4c95b8f7921723b0c9bd924726d6312495a816d205a358432390b729f245d427d91b1220a42fc1eb8feb05a63e543e7941b25814b4e3e68ed90f8608a4040833b0fa23d5c75c92d3258e53946a28c8320ca037484d81791e4952e63df857522ea52e46d5904b02d60fbc80294251e493b66aa38ed91ead434ea3587c51ac23b2c3e08f3d21a6551c9c795192ac1434e3e687d106de0b8c7e18f1d0f8e49e486782752a4a) (ReplayFast.packedGroup 5 0x53fc3e18081164a2934a998ecb13a639745079117283e36e4a358fdb0f82191ca2487bf138200bc114844d19a251a47438fe701ba3754a71953d09d238dca7c810b18ce530494d8e1d218a3e3c99d943107c62ba46f6923115a655049d08bad27a5415e5749056a50b1f343e187c50fa251ac7ed8ecb0f824a1419d808120da4dd43e68b5b1c4a2e6ca359567149a54cc76589d31cba283c88b941f1b721f0c3e287d1250a49ac8cb923525363f6c6278c51220e41b44a5950f289250c491890331ffe288ca0d87cf1e262cdc19d94ff0102396c3e08c4d1cca24dc6308229044a08ac4df8db322023c54646927723de336463e8d20a6eb1efc017822926ea33447438fe71baa13a4a7c8ecea50b4a149df87cd28d63b2c9428b231c4a49f4526953313a639745079117283e36e43e187d11aa22e6c01782292a0649ac97a8e51246a339c78c53bf96b62934a998ecb13a639745079117283e36e43e287c10aea26fc9df929b164638945cd8b3728363c4c97a8bad1d5643f47ff8d211676347c8c8902324ed4a163e687d10f8a51ac3df95030f8608a40178b2324fa283ca998a4d1aa249ac9428e51246a37a48928a4d2a663b2c4e98e5d141e445ca0f8db91c4a2e6c78c53738f9a1f44a3587c7067e4dcaa99c7c528d6512476589d32a66332c994546ba8d635ec3e58d610f8a551c93e8f569ac31f146bd954728d61f2c6b08ecb0f8249fc998904f27b943f659187c51d961f044e990fd21e535ee76589d3141e35eca3587cb0fa21f146b08a4d1c4a2ba47638e83242a50745d68d53231a35cc836894b2a1e445ca71941f209a513a763d46b0f96506c76589d3141e3b1c52687c31af651ac3e58b2325c65474a0f9027205e2ba471287d117362eb46b992352a8248026b9c7c51ae641b44a552e3a4fa1f149359284a89f2d6c5cd87cb1e262cdc5918eab1ffe49ac50787c324fa5504a27920124ee449490a8cd925c643349429008a2032d6c9188b371c4a2e6c8808b2528362eb482090191b362ba47e2936ea2032d6c7128b9b2746440493b8cd924b62cec57493d4a8d751ac3e28ecb13a61f0476c87c3141e396c6bd94551dca1efc4df905d1e5654cc9df953d2806522c97a90fd24622d6c3e28b371c4a51ac76c8a0f1dca26fca2a8ecb0f7e4efc52689d31af654cc6dc87c31cb61f0482e8f2b280654f4a45929b1ac2191c6fc8b9b18a643c469a8fff21b21f3419d87d10f8a3cfc79e94ff1ac23b2c3e08ee50f7e3994a2a946b1db21f0c9d692b70c324e74a0e93e9041a16fc66491a72ae635da9ced46b0f8a3b645078ee5137e515476587bf277e29344e98d7b2a66)) (q (ReplayFast.packedGroup 4 0x3f7c511953109de4dfc5d68e6b20a64a6c8c583e3246241cc9744f3d9e7a1f2ca0d87cd250a445c3df946b0f861f441fd93a521a20cbc13a8c5ea837506c3e74f3d8f9a445c3df8ecb0f8251ac7ed92851e7a51fc3e287c30c8e47e4055880901621f440408dd5209e3cdc70e90712676436c6f68f090f9e4e94868832f226d445e3e68ecb0f8251ac7ed92851e7a02ac4a587c50f86191c0588a4d2a66274c72e8a0f222e507c6dc8e5b0fa2313c62891070aea399485d8e6d271224dc5119235275e4a6c9b48db30b2216546ea87cd16b64dcca3587d1189e38945cd87cb164649f4a8193a325aa558c5d68ae91ffe4ffca404db396b61f34a3592851fb63b2c3e08e650f8638945cd8a4d2a66274c72e8a0f222e507c79e8e6d246a396c055894b1446313c6289107126e4ebc9b492312ace36e494d9449137e36cc83d8fff21ce51143e6946b1fb63b2c3e08e65126e29346278c51220e51244e99056a88b5114a088dcf24ee348466c52858f9a2d6c52695331d96274c72e8a0f222e507c6dc87c31cb651ac7ed87c10f8a313c62891072ace51247128b9b250a1f2c592833b010241b44a594ff1cca4bd449b8c61144648d49d7822925364da44df92311b6640cc9d18fff20ae5112a7fc7cd16b61f143e892850f9641b44a58b370676) (q (ReplayFast.packedGroup 1 0x3b2c4e987c10f8a293432395331cba437479e9547255a4704a8b904f0f7e270449b90f52806507c8368ed9269a55f47e3955caafb55f4aa795611296) (ReplayFast.packedGroup 0 0x7c90f9a2d6c3e8946b189e31448838fdb2ace51246a88e251736)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400042004804000000000000000000008000000004004000480000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400042004804000000000000000000008000000004004000480000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400042004804000000000000000000008000000004004000480000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 55, 58, 74, 86, 123, 206, 215, 218, 229, 234, 250] 0x400042004804000000000000000000008000000004004000480000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
