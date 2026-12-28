import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xcb58f240)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x134e6227c)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xffdf825e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x17e6f52a6)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x128820)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x15069928c)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x116e2626c)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x11518f) (leaf 0x1f63ac5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x12581a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14167b284)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10ae0e41a)) (leaf 0x1ca33462845)) (.fork (leaf 0x19224444809) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xf25dd256)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x164ec2298)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x125e44274)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1422644b889) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 7 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 29 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 51 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xd2d9e33a)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x13a66d4d8)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x105603262)) (leaf 0x1161bf)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x18ff1862e)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xeadce252)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15b6af292)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11e635270)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1aa2744a893) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xdfdb836e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1448d8)) (leaf 0x3d03e0780e91c832054068))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x110e1a432)) (leaf 0x1d232462889)) (.fork (leaf 0x19a2b44680d) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12e8ac)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x16fed829e)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12de54278)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x17627c4d88b) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 16 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 13 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 27 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xcf597242)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1376674cc)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x102dfe260)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x15687c)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xe75c738c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1488e0)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11a62d26e)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x16228448889) (leaf 0x1b235c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xdcdb2362)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x144e82286)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x10de14426)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x19a2444688b) (leaf 0xee1cc2b853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12d82a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1696cb29a)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x129e4c276)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1b22e44c889) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 38 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 15 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xd65a5348)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1418d2)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x108e0a264)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x63e)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xee5d53a8)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14b866)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12263d272)) (leaf 0x1a233448851)) (.fork (leaf 0x16e27c4c897) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xe2dbe24e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x14c69128a)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x113e2043e)) (leaf 0x19e3346584b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xfcdf23e2)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1776e72a2)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0x13e84c)) (leaf 0x1f23646a899)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(finish h)⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(prev h 17 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 50 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 28 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 56 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xcd593242)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13666527e)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1308b0)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x181efc2a8)) (leaf 0xde13c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xe65c5388)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x15369f28e)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11862926c)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1a224447889) (leaf 0x1de39c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xdbdb035e)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x14267d4f8)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10ce12422)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x11e23445883) (leaf 0xf61ac2d84b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xf45e1258)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x165ec4586)) (leaf 0x2023e470881))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x13b8c6)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1722644a889) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 8 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 15 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 29 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 51 7 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xd4da2246)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13b66f4dc)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x106e06262)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x2b9)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xecdd2254)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15e6b5294)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x139842)) (leaf 0x1c234466891)) (.fork (leaf 0x1aa2d44c895) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xe0dba372)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x14968b514)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x111e1c436)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xfbdf025c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1736df2a0)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12fe5827a)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(start h 4 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 43 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 27 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 55 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xd159b244)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1386694d0)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x103e00260)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x15787e)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1298a2)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x149862)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11c63126e)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xdedb624c)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x145e84506)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x10fe18268)) (leaf 0x19231c62889)) (.fork (leaf 0x19a2744888d) (leaf 0xea1cc32863)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf85e925a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x16c6d129c)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12be50278)) (leaf 0x1be35c698c7)) (.fork (leaf 0x1762744d893) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 30 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd85a9248)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13f677282)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x109e0c416)) (leaf 0x1ca334648c5)) (.fork (leaf 0x14624c41803) (leaf 0xea1cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xf05d9256)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1626bd296)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a8c4)) (leaf 0x1ae35469853)) (.fork (leaf 0x1ae27c4b893) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xe3dc024e)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x14d693524)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11562326a)) (leaf 0x1a23346588d)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xfedf625e)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x17aeee2a4)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x133e6027c)) (leaf 0x1c23746689d)) (.fork (leaf 0x14227c4d897) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 40 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x121812)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13f84e)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1005f93f0)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x1548f8)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xe5dc4250)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x14785e)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11762744c)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x14224447889) (leaf 0x1da394668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xdb5af24a)) (leaf 0x3483905a0ac15029442024)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x141e7c4f6)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10c611266)) (leaf 0x10f1c5)) (.fork (leaf 0x19226444809) (leaf 0xbe16c2784b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x12c8a8)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1656c3584)) (leaf 0x2023fc7d8bf))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x126e46274)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1b22644b889) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 29 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 12 3 (by decide))⟩,(low h 82 [84, 86, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 26 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 51 6 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x123896)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13ae6e4da)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x105e04406)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x2b5)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x12a824)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14a8e4)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x11f637270)) (leaf 0x1a233c66851)) (.fork (leaf 0x16a2744c895) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xe05b9370)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x148e8a512)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x11161b434)) (leaf 0x1d234464889)) (.fork (leaf 0x15e27c4888f) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x150870)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13d8ca)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x17a2744a88d) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 24 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(start h 2 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 27 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x122894)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x137e684ce)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1035ff260)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1887092ac)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xe7dc838e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1576a7290)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11b62f26e)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1a22c448889) (leaf 0x1de3ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xdd5b3364)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x145683504)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x134838)) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x19a2b44688b) (leaf 0x1b23542c855)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xf75e725a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14e86c)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x13c848)) (leaf 0x1b235c63897)) (.fork (leaf 0x13e2744d88b) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(prev h 15 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 47 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 20 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x124898)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13e675282)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10960b414)) (leaf 0x1ca354628c3)) (.fork (leaf 0x14622c41803) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x12b826)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x161ebc296)) (leaf 0x2023e4748b9))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12363f272)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xe35bf24e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x14ce92522)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x114e2226a)) (leaf 0x1d63346588b)) (.fork (leaf 0x19e27c4780f) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12f8ae)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1528f4)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0x13365f27c)) (leaf 0x1b23544c859)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 50 6 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xce595242)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x136e664ca)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1025fd260)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x184f022aa)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xe6dc638a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1546a128e)) (leaf 0x2023c4748b1))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13783e)) (leaf 0x19e32c6384f)) (.fork (leaf 0x16224446889) (leaf 0x1a233c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xdc5b1360)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x142e7e4fa)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10d613424)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x19626c45883) (leaf 0xba16c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xf55e3258)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x168eca29a)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x128e4a276)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1722844c889) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 8 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 46 7 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 12 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xd5da4246)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x13be704de)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10760740c)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x2bd)) (leaf 0xea1941a825)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xeddd4254)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x15eeb6294)) (leaf 0x10e1f5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x12163b272)) (leaf 0x1e234466891)) (.fork (leaf 0x1aa2744a815) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12789e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x149e8c516)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11361f26a)) (leaf 0x1d633c668cb)) (.fork (leaf 0x19e27c4788b) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xfc5f13e0)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1518f2)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x130e5a27a)) (leaf 0x1c23646a859)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 24 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(start h 6 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 49 7 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 43 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 28 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 56 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xd1d9c336)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1408d0)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x131832)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x18bf102ae)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xe9dcc252)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x15a6ad292)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1388c0)) (leaf 0x1a233c668c9)) (.fork (leaf 0x1aa2644a893) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdf5b736c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x146685508)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x110619430)) (leaf 0x1b232463889)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf61cc35863)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xf95eb25a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x14f86e)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12ce52278)) (leaf 0x1ae34c63897)) (.fork (leaf 0x1762744d81b) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 16 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 13 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 27 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xd95ab248)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x142854)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10a60d418)) (leaf 0x1ca354668c5)) (.fork (leaf 0x13224444809) (leaf 0x1722d41c835)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xf15db256)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x14c868)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x125643274)) (leaf 0x1e635469893)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xe45c124e)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1468dc)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13683c)) (leaf 0x19a32c6288d)) (.fork (leaf 0x10d18f) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xff5f725e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x1538f6)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13466127c)) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e26c4b88f) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xcbd9031e)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x134e624c2)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xffdf83ee)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x154878)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1288a0)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x150e9a28c)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11762726c)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x12223c46889) (leaf 0x1ba354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12589a)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x141e7c284)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1338b6)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x15226444809) (leaf 0xbe15c27847)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12c828)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1656c3298)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x126645274)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1722644b889) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 7 7 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 29 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 51 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x123816)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13ae6e280)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x105e04262)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x2b3)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xeb5cf252)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14a864)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x11ee36270)) (leaf 0x1a233c66891)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xe05b924c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x148e8a288)) (leaf 0x1101e9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11161b268)) (leaf 0x1b234464889)) (.fork (leaf 0x13e2444788b) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xfadee25c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1706d929e)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13d84a)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1422744d895) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 24 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(start h 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 13 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 43 5 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 27 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x122814)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x137e6827e)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x102dfe3fa)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1568fc)) (leaf 0xbe15c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xe7dc8250)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe619431823) (leaf 0x156ea6290)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11ae2e26e)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1a228448889) (leaf 0x1d239c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xdd5b324a)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x145683286)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x10e615428)) (leaf 0x1ce33c63847)) (.fork (leaf 0x19a2744688b) (leaf 0xf61cc2d853)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x12d8aa)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1696cb594)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12a64d276)) (leaf 0x1be3646b897)) (.fork (leaf 0x13e2744d893) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 38 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 15 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 47 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 30 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x124818)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13de74282)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10960b264)) (leaf 0x1ca334628c3)) (.fork (leaf 0x12622c41803) (leaf 0xde1ac1782b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xeedd63aa)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1616bb296)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x122e3e272)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xe2dbe37a)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14ce9228a)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x11462126a)) (leaf 0x1d6334658c3)) (.fork (leaf 0x15e27c4780f) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12f82e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x152874)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x132e5e27c)) (leaf 0x1f23646a859)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 50 5 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 14 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 28 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xcdd94242)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x136e6627e)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x101dfc260)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x15587a)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xe6dc6250)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x153ea028e)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x118e2a26c)) (leaf 0x1a233c6384f)) (.fork (leaf 0x14224446889) (leaf 0x1ee39c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xdc5b124a)) (leaf 0x1171a5)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x142e7e284)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10d613266)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x13623445883) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xf4de2258)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x14d86a)) (leaf 0x2023c470881))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x128649276)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1b22644a889) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 8 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xd55a3246)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x13be70280)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x107607262)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x102a03) (leaf 0x2bb)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xed5d3254)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15e6b5568)) (leaf 0x3e83f07c0f51e43905a074))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1398c2)) (leaf 0x1c234466851)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12781e)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x149e8c288)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x13583a)) (leaf 0x19e334658c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1be33c4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xfbdf03de)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x173ee02a0)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x13065927a)) (leaf 0x1c23646a899)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 39 7 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 24 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(start h 5 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 49 6 (by decide))⟩,(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 55 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xd1d9c244)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x140850)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x103e003fe)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1578fe)) (leaf 0xba16c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xe95cb252)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1498e2)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x138840)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x13a2644a893) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xdf5b724c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x146685286)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x110619268)) (leaf 0x1a232463889)) (.fork (leaf 0x19a2b44888d) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xf8dea25a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x16ced229c)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xde13c25847) (leaf 0x12c651278)) (leaf 0x1be35c69857)) (.fork (leaf 0x1762744d88b) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 16 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 13 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xd8daa248)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13f6774ec)) (leaf 0x1de3a4738c7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10a60d264)) (leaf 0x1ca354648c5)) (.fork (leaf 0x18624c41803) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xf0dda256)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1626bd578)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x124e42274)) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xe3dc037e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x14685c)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x115623444)) (leaf 0x1ba334658c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1ea3945a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xfedf63ea)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x153876)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x133e604be)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17e2844f88f) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 40 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 50 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x121892)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13f8ce)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x130830)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1816fb2a8)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xe65c5250)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1478de)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x117e2826c)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x16224447889) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xdbdb024a)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14267d284)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x10ce12266)) (leaf 0x1181c5)) (.fork (leaf 0x1922a444809) (leaf 0xde1ac2784b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xf3de0258)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x165ec4298)) (leaf 0x2023fc70881))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x13b846)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1422644a889) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 8 1 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 29 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 12 4 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 26 4 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 51 7 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xd45a1246)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13b66f280)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x106605262)) (leaf 0x2023045e8b9)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x2b7)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12a8a4)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x15deb4294)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x11fe38270)) (leaf 0x1a233464851)) (.fork (leaf 0x1aa2744c895) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xe0dba24c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14968b288)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x111e1c268)) (leaf 0x1d236464889)) (.fork (leaf 0x19e27c4888f) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xfb5ef3dc)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1508f0)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12f65727a)) (leaf 0x1b235c6a899)) (.fork (leaf 0x17a2744681d) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 24 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(start h 3 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 13 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 27 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xd0d9a244)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13866927e)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1035ff3fc)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x188f0a2ac)) (leaf 0xee15c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x129822)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x157ea8290)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11be3026e)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1a626c49883) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x12681c)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x145e84286)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1348b8)) (leaf 0x1111c7)) (.fork (leaf 0x15a2744888d) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xf7de825a)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14e8ec)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13c8c8)) (leaf 0x1ee3646b897)) (.fork (leaf 0x17627c4e89b) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 30 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 27 1 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd7da8248)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13ee76282)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x109e0c264)) (leaf 0x1aa334648c5)) (.fork (leaf 0x18622c41803) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x12b8a6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x161ebc576)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a844)) (leaf 0x1ae35469893)) (.fork (leaf 0x16e27c4b893) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xe35bf37c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x14d69328a)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x114e22442)) (leaf 0x1d63346584b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xfe5f525e)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x17a6ed2a4)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13365f4bc)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 40 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 14 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 28 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xced96242)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13766727e)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1025fd3f8)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1857032aa)) (leaf 0xea1541a815)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xe75c7250)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x148860)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1378be)) (leaf 0x19e32c4784f)) (.fork (leaf 0x1a224446889) (leaf 0x1da3ac668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xdcdb224a)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1438d6)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x10de14266)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xbe16c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xf5de4258)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x168eca592)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12964b276)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1b22844c889) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 8 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 38 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 15 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 52 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xd5da4346)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x141852)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1328b4)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2bf)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0xee5d5254)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x15eeb656a)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x121e3c272)) (leaf 0x1e234466851)) (.fork (leaf 0x1ae2644b893) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe25bd24e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x10215d) (leaf 0x1458da)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x113e2026a)) (leaf 0x19e3346588b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xfcdf225c)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x176ee62a2)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x13165b27a)) (leaf 0x1b235464859)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(inc h 17 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 28 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 56 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd259d338)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xea1742a815) (leaf 0x13a66d280)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1318b2)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x18c7112ae)) (leaf 0xbe16c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xea5cd252)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x15aeae292)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11de34270)) (leaf 0x1c2344678cd)) (.fork (leaf 0x16a2744a893) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xdfdb824c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x144858)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x110e1a268)) (leaf 0x1d232463889)) (.fork (leaf 0x19a2744680d) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x12e82c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x14f8ee)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12d653278)) (leaf 0x1be35c63897)) (.fork (leaf 0x17627c4d893) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 16 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 13 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 27 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xd9dac248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1428d4)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x10ae0e264)) (leaf 0x1aa33462845)) (.fork (leaf 0x15224444809) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xf1ddc256)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x14c8e8)) (leaf 0x1f63cc758bb))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x125643484)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13225c4a889) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xe45c1380)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x14fe9828c)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1368bc)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x11218f) (leaf 0x1ee39c5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xff5f73ec)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x17def42a6)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0x1346614c0)) (leaf 0x1ba3546685d)) (.fork (leaf 0x17e27c4b88f) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 14 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b940a18cd899bf17f430186e10402094a66ecbd117f6305a66dc6df0b261e342c84cd986020bb266bc1e70dbd335613e86de99a703a422186e2999f1b642818471199d334617486e4999f1b641ae8675090d333636d84530935332e11e823b1829332609386da998f16543c48598998b168c2ce8c1699870a54660c31905c932f62f18cbc997f085410b8c10997b179c60b4cbb8e7a135265cc31b05c932de2d985b7182532d6108820f182132ce2cb86de99632c845984c6198c226d2657cc61136532b663089b0995731844d74ca998c226b261ccc39119d329e61c88cc994b30e44654ca398722322650cc39118d311662288c0993f311445f4c9d988a22f264dcc451175326662288b8986f30dc4514c97986e228264acc37113d324e61b889c992330dc44d4c8f98b6224a646cc431079322e621883a9913310c41c4c87988620da642cc4f10353126624880a990731244044c4b98961ff261fcc4b0ff531563f68c55187e1f7a640cc550fb531fe36a855498fb1b442a14c7b8da2111a63cc6d1088931de36a837a98eb1b541bc4c738da606fa638c6d700d20a040594c6f84163042636c1bb03bd31ae20f84210de131a629c864f0ad1319e05b86d698cb271c4e48c638aa606f436f4c619352307c4d54c5f8b5216b43784c5d82461b6a5d3c6810cfe1b6c01c86de9877204c40a8c35875a016c3704c37912e307444c4c45916a22dc620c45901ea1b6a61ec8a50e56229a61cc8c3184a2312623c3dd0db9316644188810e46215a629c86b014e21b262dcc5b10fa21ac4368c4d18b63144621887d18a620b441e884f18b6310c627887d18a621fc431886510ae212c41d8c591055313642087211085314e436886b10461c544124c5b98b6314c621883f18a220c46268821189220446238c39187a31046228c37186a2cbc59687a0986b30d43d74c37986e1ef2622cc450f8d310662087d4987b30f43f24c3998721fd2623cc471005314e6218c51189e3124625885310aa2104421883d105a20bc4118825103a202c3fe8c53187e30ec3ee87df0fb21f345d387ca98a71fb43f387e90152314a62dcc4318a2313c433886910ae315c427883d105e316640d88130e1a205262bc85710821c744214c5598aa1f2460c87ca98ab30ec3e64c5387fa1b5a621c833184620d2628cc4f189a207a627cc4f18a2310c61f8c3b0fde1fc43f487dd0fbe1f643e68ba50f95314662587fe989f31244064c4d989a312c6238800989b31244074c4b8fee30843fc4c49900a306c4034c479872310c3f94c39987a30e43f14c3d988230f43e94c41988a31043e24c45988a311c5968b2b0f3d311e61a87ac988b30dc3dd4c43987230fc3f04c39987a30e43e84c3d988230f43e14c419882310c5958b290f39310e61a87aa988330dc3dc4c3f987230ec3e74c39987a30e43e04c3d987a30fc5948b270f3530fe61a87a8987b30dc3db4c3b98721efc61d8c3d164a2c8c3cb4c3d986a1e9261dcc370f6530e661c8c3b164e2c943cc4c3b986a1e9a61cc7b5186f1b4c3d84c358d9e1e8a619c0090eca002a618c0090ec6002a617c0090ec2002a616c0090ebe002a615c0090eae002a614c0090e82002a613c0050e02001a612c0050dfe001a611c0050dfa001a610c0050df6001a60fc0010df2000a60ec0010dee000a60dc0010dea000a60cc0010de6000a60bc6d50da21bb260ac6d30d9e1baa609c6d10daa1ba2608c6cf0da61b9a607c00b0d9a0022606c00b0d960022605c00b0d920022604c00b0d8e0022603c6c50015301635a800a98071acc0054c018d1a002a5ffc68b00152ff6308800a97f7159c0034bf98aca001a5fbc563000d2fd62b0800697e7157c0034bf18aba001a5f7c55b000d2fb62ac800697d714b40014be98a52002a5f3c52700152f96292800a97c7119c0034be188ca001a5efc463000d2f76230800697b7117c0034bd988ba001a5ebc45b000d2f56218800297a70f440034bd1879e001a5e7c3cd000d2f361e5800697970f240034bc9878e001a5e3c3c5000d2f161e1800697870f040034bc1877e001a5dfc39700052ef61ca800697770e4c0034bb98722001a5dbc38f000d2ed61c6800697670e2c0034bb18712001a5d7c387000d2eb61c2800697570e0c0034ba9869a000a5d3c34b00052e961a480029747001c1a380049743001c1a28004973f001c1a18004973b001c1a080049737001c19f80049733001c19e8004972f000c19d8000972b000c19c80009727000c19b80009723000c19a8000971f000c1998000971b0cb40044b8b85be00225c4c28900112e1e0e58004970b07240024b83838e00125c0c1c500092dfe0e1800496fb069c0004b7b834a00025bcc1a300012dde07e800496eb03ec0024b7381f200125b8c0f700092dbe06b800096db03540004b6b81a600025b4c07f00092d9e03e800496cb01ec0024b6380f200125b0c07700092d7e03a800496bb01cc0024b5b80e200125acc06f00092d5e036800496ab012c0004b53809200025a8c04500092d3e0218004969b01040024b4b804a00025a4c02300012d1e0028021000d2d16002801f000d2d0e002801d000d2d06002801b000d2cfe0028019000d2cf6000801700052cee000801500052ce6000801300052cde000801100052cd6000800f00052cce000800d0005) (ReplayFast.packedGroup 6 0x9a714c1290db5389e15586e29c4b0a843714e23854e1b8a710c2a50dc5387e15486e29c3b309407f4e1b824a1b6a70cc11b0db1385e08a86d89c2b30840234e1382221b62708c1170db1383e08c86d89c1b30742194e0b83c21b7a704c6330dc5381e31a86e29c0b121436c4e03891a1b62700c4870db137fe31b86e29bfb077c36f4dfb8c5a1b8a6fcc0b50dad37de05986d69beb0b9c3724df388161b5a6f8cc1b073137be20686d69bdb101436b4deb880e1b5a626c4fb0db9312620486d6986730cc1984db18db211ac33a848a9bb300b41b086d8992b32546ec888b18b22204441888d083221b4438885b1b62210462388429bb33764624886d10d63134624886b1bb237ac6d8885d108a321c6cf8c3b190630fc6d78c810fae1c143ec4c4d90ae216c6268db09bd7210404488429bd3044c36c4de78122023c6084de58a020eac1f84de384d2095267ec35d19f9378648384a71211377e05c86d69bbb17ac2f886f09b5f36bc3f54c49989221d2673cce715f1376e6738af69bb3312443b4c3b9876205a6cfcd9f104d375e034819b02ed3756370853d0bfe17026e9c15f0e5a058a6e8c6e104d214f42e44dcf95ba1a0c56f4dcd92aa139c4ab4dcb94be17a45304dc9896a04fc60b8c271829371e4c78c8f131937164b1896512aa255c4a5873f1285370e50d85a5143937062f686f09b7f094438d825a9b7b350c1ba86d69b2f33146cb8c169b7704ac36d4db983f6095a6dbc5e50bc21bc26dac5b50b72330666086e49b67097c139825a98ab0b5c08282cc991f1b7464781a10a2e1b6a647c51b0dad33fe67f86e498a71b6c22b8d4498af334c6a34c438db2334c0c8811298a32ecc5dd857e989f079436f4c5b88fe12046094c8b98320d3a646c47d08ea304a669c0e719a61b6261bc56d0ce21622622cb6f16fa304261cc6d718ce1c4c05e4c3d943607e450e4dad9b5a30f461c8c45192e22cc61b8c8d1916316c6278c511886224c44088951082315c629884311060f8c40a4c53903620bc62988431082220c4408823104a02941fc86d698a720f4415883b10a2218c62988789917322c4258c8f18b2217a646cc8f18b23234431887b18b6225261ecda111b936b647888ef1b5a237c61e88e09b5b325c4578c9f194e312e6d088da992f325c6258c4910f636b4646886498972244624887510d621b444788830e4a2202624cdad10c2217c62b8db19912211a6d6cc8919162132644cc891b5a36c46248c4b1b5e31526d8cc3b103136b66cf88289b5f36bc6d686d70fce0dd43f44daf8dbe36bc6d686d70fd20dcc3f34daf8db61fa401f87e69b5b1f9c6a187e89b57266c614899c9b53275461389d69b4f278c6d389e303a627926d3c6df0ae227926d2cda50dae2a1c1438a849b4b2a146818a869adf2b5433b8ad699cf339c57a8d6f15e5339e3718ce715ea35ec5794ce799ce1b92642cb1118622c4a6d1cb1918662c6a646cc8b10a232346cf8c511059322e6458da3187632126d1cd9f1055368646886dd0906234a6cfc82300d620926cec881110610b42138c169b3728545138a2914362874507874b14092dc636d812316e2049a6ccc357091d365e29b85889b2b17ec2fb86f09b272fe460b4d918b7a0e841cc4d8f87a60f546094d8d8ada362e338866c9b1333346094d878dc618cc3c38634978f1b5c5e38bd1080d36162df86e097b31b6c6a28bd90939360e5b98d8180c230526bfca5f14c234742f986e098df081c6374d7d983635f4027804c9afb2d5c5ad815c9af70c0c6bccd6f0dc535de17586e49aeb08bc5c082329ae7187430f8c129ae3122436c4d6f8d420c1c3724d6d8dae10245e18d6b8826305a6b4c70f02c1359e0c280e102c535960a0804c9ac7021c36b4d439a8600ec36d4d6185660ad460a4d5f853a0a6c6084d5d8b4e16c460b4d5b8dc217143c385c697871b5c2048bc3080935662e086e09aaf0bfc14782f09aab18bc3714b7382ee05ec5b98d53830e30526a8c42908561bc26a7c6510c9a192c3278c17084610943784d4d957a194c55f4d4b8bde17d460b4d49895e1bc26a3c15d0e1605826a2c49b0db533de0fe8cf69a8700f41bb86de9a830e841f64bf58db61b7c5fa82d719d6077c0918b7f16e2305269fc65b0cae1bc269ecafb06422bf2673caf315ea339c35186e09a771cbc0944d398caa19643784d378c4a188c6094d3583c61b7a699c90d124534c64aa818b12ad34be68a86e09a5b02ec36b4d2b8dba11a427d4d298b921b82693c5510d12336a692cbcf17960faa691c6430f12191a690c4390865347e5728c2d15cd347652f823f14c1346e55e8abf0cba197c60b4d1983fa0baa68bc6d70e2202da68ac2550e9a0942689c46b0cd9344651c8a4a9a1f2a3c6158a909a0f2bfc6834d0d8c2a0ba418086e29a1708241284d09851e0b9a5fac6df05ae078a5f6cbed17ea1912617cc2f1611341e6178b069a0b193432586f09a07183414186de9a030bfc1774cff85de1ce41724bf597ea2fe42bf4cfd8a060f5c1f74bed97da2fbc2bf4cfb836215043714cf984ee1b7a67bc2ff05d133d621e8c1699e70c14678c14305d533be25e843299db0c141754ceb8db60b5c6644ce9957a0adc55f4ce795e60c2c57a4ce58b021e342bf4c2f960630bc5824ce38e9e094a5dfcbbf1825338609686da99b3)) (q (ReplayFast.packedGroup 6 0x1612793c3a31be13c961b88d269e47331460b8539186d3c861d485ca9e3f0e7c6f84f1d9aaa2f746ff4c8b86a2322a78dcdef0ee2312278cc6710a7a2ede2c08bb70b113c5e1ac841307e53c5665e8c170a6e391a789c6e30ce218547834f118dae10441d98df29e1f0c146fa4c55859e3152786c6e10a7a1aa46ac4f0b86ba19e42c04f098bfa0d741d5850907d935e61868d789e0f1b8c76e8ee09e0b0c6c72d4f03811602346084f0182f21cbc0bd4eff811602347654efd829a052c75f4efb8db2385c3948e189df31b9418d8cfe9def1b9418d8cf29deb1a743728d7b028635da779c3b10822103a778c35319153b6e0c280eb1db53bbe23b847318253bb60838c109dd7143428c8d049dd32f0c6248bbb1db93b9e237846d182538de06d80f11c6d3596105808b1ac93b166f38ec49dcb11b46904ee3874e10441f84e3d982e33142a48e3c9dc31b8c6ff8e070a7210fc60b4edf8c32186c6094edd8c9e194460b4edb82fa1c5c0bf4d3b8db634ec6644ed9832e06743774ed7805202340818e2a99e733cc3724ed58dca0c6c72d8ed3829a052c6084ed18dca0c040a38df49d9f04bc0998cca9d9b03bc71b4ecb85320a5c6084ec99c261cc46f44ec7825e04cc60a4ec584f609726b2c06700a23592761c3df1be13b0613585ff0dc13afe0ea81d718213af65338a691a3a294c51e8a429d77290452a4eb99482294275bca1f14653ad64fa8a0a9b5327d45084e7d9cfa36a26d5cdab1b5136be4ad896e990332044a34e7f9266251a655c9331299324664889229b43368447f4ca991ca23fa652cda111f1319647288f89b8f369c6e38a209b4f369c6328a0c9b4f369c73e8ca5195226fa6d3cda713ed39f673e8cab1cfe261273ece7b1cfa25c273dce791cf6257273ccc811cf22522640cc811b5e24d2640cc9119022492648cc991922243a64ccda1193223ea6d0cca11b42239a6e4c4ad027a3722677c4730c363074229843b19dd3ace291844a9d63183c1c04eaf8d62155a673c6c30cc5321636086ac9adf1b042244c89865609ba64fcc9f1911367e64f88711b3e35bc4444ca1993e328464288729a3f347c6734e819d02339a756cabb15913aae55d8ac69d532ae45634ea795422aba752caa115593a8e53b8c829d4329745364e9f94b629b274eca5d14d53a6e52d8a6a9d3328e45264e979476292a74aca1714553a4e50c8a2a9d2328645164e8f99262802630c97918c13a364bd8c609d17254c4b34e8992a625a2743c92b127d325e49689409b5b36b448d4c959b5a2462644c8711941327e64f8c891091327e422885c99632c2c6584ca796162c3a742ce851205312e74289009b5b3a146d689049947328c4744e859d0a312c6538c9f192a325c4584e85994623b2741cca311d532c65868cb0985f2c046174ce795e2339a6edcaef1bb5347e5698d1e9d032b4468f4c3f959e30fa6d2cacd187d320e5418c8298772a0461d4d0f94fe343c6d28a889a1f343c5494dc7941231966d389f2992727146494c9b9386326a64ec9c1193936a64de8ca49b4f32a46d38da9137631944e54da99b5227626d3cda713cd31864c58c60995f26246574cad930e32b26d5c983195532a673f8ca91b5626046e389909b5736ac4cf4e7f92da39f64ac8e7b928a39e64988daf924232064858c9191ee32666d088e29943221c6cf4da19ade36846508c99115222146484da19b4223526b7c86f190b211442c4c878fb2321a6d1c7d7190d32c66588da3190a2c5a6d1cda3163d32c66588d6f190a2c526b7cda31639347e68f8ae31ade2b6a68fcd1f15d530fe61f8ae11ade2b6261fcd1f15d1320e6418da51519320e6878a96987730ec6d28a8a9877343c54a4c93992630ec63289d2987736a44f04c939b4e27ba64dcc9b192631944e84c939b52277a64dcda713d9327664e8c9b18ca273a64dcda913b932766d389ea994b329464e8c65139932766d489da994b369c4f44c6198c232946e38998994b36ac4d34caf995e32946e38996994b36ac4d24cad995a32946e38994994b36ac4d14cab995632946e38992994b36ac4d04ca39946329464a88ad1939328e6d088d89b3f367c6518c9b192622aa6cfcda111ad321e6438d9f1876320c61f8c811b5d340e68182870dad35262f285e11a9232f266ac5770ada33541284e77983a042c07780d89b83297c5308d7f1b8137461328dd09ceb306c1ce83989ce7306c028804c9b331b642528d989acf306c04180630099364660d83d31b2135a60c280e11ad2359a67bccf70dc9348660e8d209a9f306c033804c9acb306c6b24d518c9619346a88d4e9ce3306c02981ff009935061ec8d409a4f349c36f4e6f9a06342a736cc8f0a3d39ae3728213197131a66138c689987330c3724e69910610644404e6787de1dbc1fa4e658db2045439381169cc71b94176875305d1345e68b8d2c9cc3308c0404e5f893a1b6a72ec2ed0dc9396e17286e49cb30bbc3724e57985214aa72ac49f0db5394e11186e09ca3307c2974e4f985a1a3a726c6310dc5392e61385689c93164436f4c3198620cba723c5c70dc139162e186e09c87307c0d44e418b8a1b8271fcc2b0c25331e66386de9c7b166c36f4e3b8b2a1b7a71cc2a30dc538de60e80d89c6b08943704e33844e1b82718cc2b051538be11486e09c5b306c0264e2b9832) (ReplayFast.packedGroup 6 0x40ce0ac80e50db140c65398c3aa05f189c3108df4a05b1b8c76e843f1c9940ae21d8e0ca05318843724fd986d63f62813cbf3182d409614882931821408e13e825ca02314f47854d2d8dae377c3838d2c9d473a8c7524f9b810a040c7cd5019a03240443774c91993232446998f7311e536f66de83730db52d5e5ab8b5b02bd343e5318fdf9fbe29c468750218192106436b4b6396c62da40af4b5f96be2d940af501f87e21d9c1f94f7b894a3dea80ec4c7098a304a80dc883110203247e586d69ca3144436b50119436404450e4d739ae614d47285019943a286c0f990179b861b7a80aca1b0e962872809c1f303ee1bba808c5a503ee1b7a807c579143940363728df50ea23972805c1d30ae21b7a804c15b16c20582803c94b12bd40166d28f359fba3cd26cdcd9b1f7d354e0c28d529cc71b9418c81431cc5355e0fe831b1aad400e76e8646989f1b7c62787431a6940060328e2c9fdb0ae460a865d1fd93ffe7ee8aa89ffb0e9c60b4ffb9bee1c646fc4ff984661d0c1184f638a9e3d8a7f7cfef0dc53fde63181bb19d719243be864296a301a41194bf58db62fd436f86db00620b5c69a8b5119d53fd6371869d0c2e3fba7f9c50107560fb27f8cc2118293fbe72687791bfd3fb66108c169fd7153c7284fe981b63f9e0c8815a97eb00e45fa4bbf8ce23b825f5cc6716b237da5d4cba917d62efa7f2c26504063caa5fbc589176e2fdc60b4fe38bfa180c37081fb04b5328e4838909027a04fc60a4f37850201a41174d6b882235aa5bac15b16ea057a797c37118913f1e06180c50ddd39c60338e709a131b9417f8d089b7b00fc6de86de9efb0c047be4f878dbe1b6c3448ccd1f0e336a674cc25182d373e6238c4c9c8b17e430086f09f231b847c88e449d5b3ab46e78ce89d5b1b8c6e78ab71d5a3f1c7974f5587ae31327d7cdcf1f5e3d545148a3714463cda6d1cda311ea1b6c36c88e11ee6328c47e89109fc3373c7974ea39f5e3a8a687cfaf1a1d3a0e6d18e829b573d4c6d54c9d9ea6327264dcf5319353a3e7a98e8e9897368c6254da19b46328a643cc871b463682742cda31d09369e6d18f53190e369a73ecc871ea6368c73e4c819b46321c6404e799b46321c73c4dc7990e368c7a98dc7146532966438da3194939ee6438da31cf625ba648cda3190e324264ccda3190e3262650cda3190e328264fcda3190e327a743cc951d0d325e64a8c969d03373c7404d1f9b9e347a61fcdcf187d36966e78da49d4f3d547534ea59eaa3a9261dcfaf1875320e7d78a7919053f7e7aa8a9c9fbb3d5454f4fdb87b20f6c6094cfb8a7e33ec3704b4d9bd22d347074fd987aa11f47784fd79a62258a7e9c6d7173a0d946b64d998db236641ab84a51fa53f5660b8edd0a9219127acc54d1eb1390672287831c813f4e3bc8d709fa3386c3998ce09f9f1b7c1b886891c913f3612182490ddd36e61328db899e31b9418d8cf09f97220c20c888098b31b8451f8d1d18b13f2630b8edd1c0d3f1e6a68ac29f8b14ec60b4fc3990e368c64c8d331922378447a4fc180aa061c0b14fbf940e28a47deca0f1f7727c44fc4fb9944a27c475a4fb78ad615bc6094bff97fe30043234fb584b63cac0e68f029b5b0ca437286bf0db93eb62b6866c99c7338c12a4fb39a06345264acda3192a3ecc4798fb11f5a36b27d9cc4b1b593ec67b988de9eab2a643138a9a9b47229466988a6990f321c1af8da29ea73d4c7aa86e09f5f29f43018a7a9f5b328c7424f159e2a1b827d5cde111c13ea636c80291f4f0b3c7d2c0e51bd13e8e37083a91f4317d46c24f9f940e283a5f9cbf30c8d3e760dd8277046d3ce679c86da9f3700a47154deb975e2ee46f54f999be62eb46f64ee18dc6305c770853917f216227cbc41306b23c5c7cac76d07dd3e4e20a84170de13e463b78d289f1f1b5c60b83671ad93e3636b8411076237ca7a5c2770dbe340c6628f4b1c793d763388f5c9c7709dc36f86871c753e2e33b85829f1306e47214f878a9a304a5f9cbf30c7d3e1620e841b0de13e0e0e78f8184ee36fa5bbcb7718293cde51a8a4914ae3cda7bfc1ef18293df618c82f0978b2f145e78dea9ef7128c60b4ce9956e3ab47978ac3158a33a45588ab297832f245e08dea9ef32acc5604f77920e04ec4844d9f9bc223d46324c599486294c5314c9f993e31646cf4f7593f2283a7b9c907026e24227b8ca5f049629827b7cd491c7e1bc27b6c6db08a2191c5f08e549ed71b5c0348df69b63334c07286d906b612946d84f5d8dc619d433b8f5d0db13d3e7a786da9e9b1b6c62984571e993da630286f09ecf3d346a24f65925e24da7b1cc63046d3d86072815a9ebf0c041784d4b94be352c5304f5d81ca387a5e6cd29179a35627adc53d0ce23c727acc5311ca13d5e0e881cd18213d564db8cfb13713d4e4db853f13713d4629e86389e9f115c3408c531e9b2ebc72a4f4b8dbe340c13d8cc706ce1b5a79bcea11d7a3a8c5398ea518763cda7a1c4df1e8538ee36f8d0304f638ec1b886d69e9314f461b4f479c1a304a7a2cd731b193d0e27286f09e83295c5334f3f84fa1b5a76bc0371dad3cf613282529e7738045da8e029e731a046294f379d522a7c7978f3595523cce55a8ac29e6309f46df4f2f9d0236946178ddb194e341c6584f2d89c6305a795c2570e8a094a794c5830f06))) (q (q (ReplayFast.packedGroup 6 0x445e1dd8b56a22b1854229908b0c563832889cd731899441e6529106a1c70f5c8714e4f8bc232f46db8d050b5a393a786c3ab1e1944462fe853d0b013b0e1d083b91d85443e30586071a09443635f86dca2173dc460a910994be091c53051079a663eac8664fb9940e27ec5078fb8a20b308c76351038a7a3562880c6e30a76430a7d0c3a71f4143fe25684b5182d3e365d08b9f1ad637bc3b58f8ca1a3255486889569fa735ac7e9836521fb1dc46f750fb841233fa72fd0f907e62eac5da8e5ea1f32eb45dc8e5e9e1f1b941008f0ea1ef3ca41ac8d96a1eb32f42e54de9a03e0fcc1af8de89c9f12cc72750e9a1d2304a683cd1d1479376e6ed8d0699231b9417983111cb942ae17982f90ddd3a5e1048f829a7b0eac78490eb1bd1417e82f8d3d1d2d433686690ab19213ab669e8eac9f5f417c69e8fae9f8743348558fc29fc334f47f04eb7a0be3ada74cd05f1d31344682f8d10990f42ac6434e7da19a42ac73e4c81a15643346404e79a156433473c4ca5a156329273dd0ab219a39ea64cd0ab1931327e8558c9e9a6743346994e87a19a3a1a64ad0cd192a24ac4a04c2f9a7a30ba683cd3d1a0d43ce82f8a34a1e3433449450efa19a249a876d05f146d43ae2fe835f07d93c362fe8f0ca1d334dc22a863e9cb31b94179830f1cb1439e3728e590e7637d2872c3d71ad60fda871c6d704fa0942870c2530e3e096a5f1c45117c6422a86fc4510ca2422a796c4e11e59437602e8df8a1b71abc6494e3981ca0c0471c4dc79bce09427c7c27b1a153c4636b83d70c123c447c74da7a19a417c8558da71d6e40546e34c8b86c6322a86cc0ed0561435e13f8c32a02b281480a8a06992f43344948c969b8b25446e250d58d7e1b92869c3f10ed20fd279fcc4707ae3cfc68a4bbb98a22eec3c78586a1a3063c0c68c14a19f402c623825104f60f5c36b4ecd81ba3b32866c91d028a247a7ebc943129e3f5a865c6e505fe08046fa50c98dca082418d90949a131b9419382011a11425637290951cb5426618d9098a18f09ec36b50c59ffe2ad267bc6e5051e1b9418d8cf69a2719d468950c38dc6193c6ff4eed82123bb2860cdaf1b5542fe11a8717046d2fbe5f78bf919d542f64978d31126e401a5fdc30102c12fc65f88bfb19d542ee12c874904ad42e613e808704a942de13e808704b142d610c8250a16742ac05580a510da220464c50b18dbe0b5c0e78dfca15f180c12d50ada1561b5c4358fcb1931328665090ab9082311c4214d1986363462854d0431425429e37085fd07563612852c2652147021c12b50a18ae615d4609509f863607f41828cd10eba33ca84ecc112137019c1175099851e0c9c1048f5ea12f1b8c3388dfea12b1d646bb5093897a12fc6095091851e3a22650cca1193e3f2c436508f8d021854336508d8af615f41f64e0d88fe3832845c6450f16191a844ccd301ca3552843c26104a933a612385ef19d142160dd831f1e6d420e742895f12e542065b58176a0ff31647ef4cad81ba38e2742ce85195936ae7428daa995f3a146574e8d9d0a3a32630ce8518c1369e7428da69b8f3a146e34ce999d2305283ec4790a2a397a83dc2f505f639825aac0f305612d4e5a98b55045d41e611b8b5d045d3cd62fe835d07d93a5e4fc8a151b363a4451b8e97148e3a6c52b8ea314ce3aa48188f351fc1366e50a8d9aa0ef052410880651ce541d66e58a4e9ecb258c6e28dcd1ec941ce1b5905a97b31b6c1b8851517b141c631f87930c8141be28e845709b941b650d8a1d187a3dfa835c18903061bba73ac3af1ce9357650d8d5d143941a622a8e0ca0cf1afc36e50659fea1d9c771506380d209ec1174e8592fe35cc4be4ea79d4e3a1483088fc9d0b3a1448a5061920e242447a873711e5417e518820d145d4106820905d8cfe1b7a82dc3db1de13cf619382011e79416637184410a7a415e6fd87931aa941565dc8c16a0a71b7c0da8237170e335a828c3d70dad413e2d281ef0dbd413636c8dd903223862726c6e31c9a1e14703504b87be0f8460950498dbe00e413e8dfc9cc304d409886ee96af0e846f84b63982a354c02b8b5f96be2d8c5ab8e60a08f238465486d91222244c7b988f318c9350e13e8f571a29314e36d837118a53ae65318a651b96293c75c4dbd9b7a350c36b4c9388ae1a0431f4fc5974e3172629c6db0a3a314a7fac3a708220fca7e4c6e30d3a3b747e48ff5087a3f12744c6e506024032745ce8b1d1225544ab894f0e7e250a5e4c3ef17920fb264ecd790d3a398a7eecb37167a31bc0db8277045d3ba650d85af14393bae36b8eeb1dd1320e6418fdc9d4b320c7524cad995a3272625cc4b12293a9e74289169fbb3f747534f539fba2aaa64dcc9b1ea6324c5015045993627fa821cc9b13f930ee53a8c3a9b8334743708d4b096612bc6e050418d020b7436d4d738326142c36c4e3d9c7a1b7a816cb9b20592e5e5cb8d729f933f2437150358bfa40d27aac6dd0a2a3d527e9cb9b1fa53d662b58f589e0b130437284c31e0940fe25f83a31d8538de0808e369a03188437286150c4e3404371503d9af21aaa7ecc5751fb13e6e0198f9a9fdb0aec7f64e419c821b827e8cfd10db535ee1948d7b0d2235da63eccfb18f932a67418ca8a07714f43388580a06b0eac81a503986b2161a81bcd5f1c8540d629e86a90b95) (ReplayFast.packedGroup 6 0x40744b584ed09e6250c7eb8c6112ea42f4657897319363a148228a131d223efc8768e99191a051437285fd1b96350480789f113f2283c51190f314923a748ca8a43147a080477b4c8d98263234229908b1caa2ebc81e90c90dc534fe36d85750ae61afc3728dad0d7a1ae436f86d91a7e050c81a86bf0d721af46d686e502861e3c3c08b57075e467c1d086db0bfa437c6db86db21be1b942fe84fd09d6393c72f8d5b231a305c1008cf3063a2fba6dbcd4106b215e48c6519fa1921b8a81acc1308a6422c7068cd317ba40d435f86e50d7a1ae42fe853d222a3544325919f06b2399c1f98db71ae630d4694830502b540d686486e2a07b354476e83a721a543d62fe83ed211a0d6487a4c03980640f269fc5750ae61b942fe850107563fcc6f28ddd211a0d6469f8359206a0eac28086e50bfa306c78f903f1e4e01ac8d58e209a7f304c60e84532262422c65e8e4704020bfc87382911a7e447636b8de719a934fe20b84151a7234fa710c6e501ca0c040a18e212196447478a51ab8dae09f41488293204a379c01a8df7191e3132721c1b31c8546565769194a353040c0808c109cf739ec6d54daf92d636ba8d3c50509fa34128aad1551579437636b902121b93d0e3028f42a34b085c65f90251d9936de65e8db709fa10a41f74f27875e3c9a8d1c209214546861488de6a32b29648ca519f997a3b741d385caa32b299c8188c83219246528c6ccbd1dba463460b4fd38dae2e747e9517f897245fa8cec6e30ce214f46aa519b8b0e1e3c2bf5199860240946fa4d6d9ad20c145b14edb86363b6a87ec6d71ad643f46b64f6180a20c047b051979d36295c7518a672062465655886e3154635347995193a1423fac6095191a04a439a81ad0df197a40d271cd0251c7134ce6998caa990332046988daea31f031c61c4d3f882a35ac20b84511a7e422a649c6af0a9e188c649518d8a9614ec7254e119c1e1c0c7084da39b4643ba8c5d04721dd462651290f2a2e327e48b851878db623d47b98da69b1f35ac6c783f2a30b3c343aa9034a307220c06588809c4f1b8c71387291c4146067ab915898630b4c17c8267032a30c273ece7d1f7145fe2808c4d8f0231328b3c56d2016459a6eec6e30ce237727d7d0ed1f5d45f63728209212937761d585fd0dc614f435490351bfe192c6a890d307e6141c1ac8ddd225d45ee612906c98e331c436b4e259c4a36aa8bcc671211d3bee77d8e1919a635527fdcffb0dad3b360808ecca2ef066c6fb4c458dca08248648ed5029a3112851c27b214531de6de8c76a2eb40948654e25a2a236ba89ac4bb2269388e71187591c493f3e2a68fcea237446c1f64fed8cbe3fb28b9c8e10db21b6c47a8f7322b545c65079162a2df15b48058f810dbd45b6698895ea1f71b9418b90faa2d7379c7c7516992ea32ba8b3ccf91a152fee0728bfaa13b24448774c6f98de42728b2d06b02bd37266e48908a137084484d5163944643ca8a9d1530dca1afc36e4c71833631c28a9c6dd22a61afc89b86e306020ca41048cf09a1b050c18d8d0ca28b31ac76e515b98ca34ca8a9c6dd22a6410436f832922be457437186bf04120c04678515fa0164562628c147029230428acc2091f01417e8218e8520bd45866ec8580a2a71b748a986bf0dc9454e36e91531b5a458418082090d7e33c287bc5fd21ed433e3c0866ca2c3458482086e322ba402c89b86df0e1214f433886150bfa1b64104831b1dea44046ff8d5521121944867915918a2305c1d3915ea2b317f46f282091dea050c36f827720a6096c8ac8c35074e3b7461083591aa6456c7335159a2b245128b0c6bf0dc9457e5e885caa2bb19c430a87810cd9456e6b98162a2b335cc869515781de375a8aad13d157d40066f390009ecf34cc49c4c7398c631ca8a9c6dd22a636b436e86db08f241041048143063634342fe86b90d7a1afc6bd8ef721921b8c338853d0cda35548618d59179a37fc8678bdd182e0e846a883592142399c22984eb1ecd454e35f86e4a2a334cc73f514f83f6332c6c04ee99436287477485ab0de133a652f8a611ee233a27d7ce991f5d3e361d88f8c9ebf0c6c7af4d8993f6283a674c5f519d1323636d8c8d1b11453651190f31485452e0b28167045d452650d81ef1439451e7dc90f2a2071a748814f6d8a7a425a8a2d0d31baa134c8a24f4d9e9a3db287fc9071212328c61190fea28b0c14110815a9b0308dc11981b51b01450e4b98e849a1b189c3108d0ca28306dc7214d3d8a0234f2813c30f05ee35da7afd0251ebd3db67b69026a27f023c0328df69e673aa47ff8f331fc144f615c82bb182944ee30a8d8ca1ef331487b513986b2160a89bc6150f0219fc6c64d078c4e36343714e898dca40947444eb9948a294c75c8d0714c544d622a902aa2670664633512fa25e1b8a898c435089e3832766c14b1d9944be3548f129ff701a47fd512d997e094270bc09d0136385a81fc3b9207d44ae37191298a7a19c43548d54a24f412c5e14e399c721b8a75bceb51d6d3fae2988feaa10f09c484351259a2a39026c1c6bf0db93b6e76d8d82a2470d5c2098e66a2431b7435f91209973082465c51218dca0b0416182091df1447e29e8d84a22f131c88b511d88a2197c8454d718db212941ab8d70a20f23cc88386daa2372ecc1f851199aea2dca86dc55121b5)) (q (ReplayFast.packedGroup 6 0x435a879c6a921e5401e49b90072285367e654909d1b3e43ba8dfc185237d470636b82811ff53f7636b8039063631c40348fdd1bcd371e13e8dc6a37f038c6a351bd807209f482485a503d1445688a8ab099770ca435f86e49eb318a47ac502b8d5210ec81583ab0a02310465d817ca377257c6574e399c721b8a8dcc6490efe1912658cb9b087e32c28dbc35908260fba7f9c3db1fe546d61eb917ea3670d641f750198f22429a614ca2721d937368608dcd22a5448689091aa9dd33ba46149018a36314f42c04cb399661b7a8a0c1cd2281366e5098a0f1b3546be8508cd5183a379a7d7c26104ea095a611d06d184635726cdcd9b1f5d341e84a8d071cb543de2b690f69b1742846c54f89839a3e227d2c1911f4946b613d8087217532ce6628cb29a5308246944f15876e37b2792c6df0c123c92710c36f20b534a613d8b5097ef2f345fb8d289fa72e6c7e94f2783aa400475f4e5f8dbe331471e8367198d30ee75c8c3a9a7b05440a78d3c9b6f41145094f478836305a8bdd17b1ab9359e0a68d6699670da46594f218bce3c82777ceef1e8d408e6f390229f7319dc1678dff1aaa2f745fb4dafa34e40f2646cbc9182d465e5dd90ed232d393e4fd89f11b852d4618d8b50a1e7304c76f843b1aa9455e18d814b22ad32c625c8f2d09a930be6178cb0a157115c8555119833601a413d9118a1370c6c84d4ced83fa33b26acc3a11ab143e687c8c169cfb12a425586f09fe717f41a98ff2a2cb3c3c3ad8bd4a22b0abc1568e5a9d0b1d6c6fa4f558a023d5287acc9f18c9447651390f09c970824725516d80c638b25eac20119d9383630f84c5086e11347064e4b862e396a64bc9f11b8542ae357855120e136ae52c8a669f3f3e7c8b14dc39b52458c8c48dc3140e3ad28a9c92f1cf234c48604e63860a398a88bc3d9222d37266e489069d332af43298abe993709dc6854f89842a3e227c6cf8d0dad44c631284bd22613a367468c9a98c3318464d4e8f9d1a3a3a653cc611d1d30be6178ca6a1db43b474c4bbba1da2922878d0ed148d312e62590f09d4f3a9c8784caf92ee32ba877c91321dd3d7e0a18f5e97af2f5c3725175a2ea1b92871cc4721c5440e88186e0a27f44fc36b5027a04e1b928bfd17f0db9427e84f86e49a33346437250998286426283ed07d0db541ce23b9072a05b2e7c8164b9797262e5a766c2931d9930c61918c30a26b186c89a4c4d989a1b72786cf0d0dc12ece5d98bbaa0ef020c83b4ee5898a186c22a8ee498eb36f463a4c7b99a631ea63cccd318f131fe6318c7e9d733ae462c51ab8dba46ac8a991370dc61afc6d68143219132066408daaa2a7410436e91ab22a61afc6d686df21562f5e1048f8103a22f5a8c9cd372325388e71186e2a08f080485251338dae3f1c89986eea2ab30848aa505f92ea25cc657905e9bbb01446b350ab8dbe1b8c8af915c96af334c8ce51ab8d7e1b926eacd79060237543714bd7839a31128b9c20104ca3caa728c0871ca231328a9c6dd22a6311c82086bf1b5a1b940a190c90d7e1b946d686e322ce45728a9c6dd0d7e454c36e86e5226e1b8c0a18dad2191454e8a986150dc6189c36e86bf0dca36b418081432019454e82086dd22a6457437186bf0dca36b40a190c89a7f16a471f51538dba1afc6d686bd0d72454c8208d3f028a13b4864878f0dca17f4371917321420e846a090d306b235448458d8717ae32f48d582011ded34fe82091530dba34fc2ba85730f1e402c35f8dad0d7a1ae45ab8c13215641048a986dd0aea15cc35f86b90d7a36b4805878f1a7e2d5c6098ddd0dbe0b5416d86d91ee61b943c088571942411c87788e112d6050c86486e5028634c46d08ea7192e43c449e8e8b125e24dc6e28e8d12ea32bc64d84fd1ae629bc50388571b962b2c371853d1c962f543278d050c9a367461585e11dd23a548b686e30c9e13f488e90f51ff944762fe8f17223945b636b886d219a32ac8b689731d0a41145098fbf21da3a6488a814304020c14870822104c6459288aca3d1f22291c88a862b1d3a465447a90691486250c73e90f2a15745cc35f8dad0dca050c86451aba11a391a8d0c6e51e1e468468a51738dc62f546a8903d06b2399a761c44f21162f747064bd5a1162f546c350f58bfa34142f086050b5243d2725c651089e422a88ec6e30dca32f46ad82011ded43d66a88e3f1a0937762ba85731826307435f86e51b5a1af435c85fd0a020eac7f98de51bba44c484683590af232f487a8e471af21a9c10090e7052244747c98d6b0a9619547254b578dbe0b5416d8709140e23846d08ea7192e43c442b8ca1208e43bc49e8e8b0db241045658c1b222e0e845ab8ec312863f5c03586d71d1a09f40cd8df71bf225ac0488975195e326c8b986d70dca17f42808de51bba46ac06680cf234a42aa8b9d0bd12e63a148228a131d223efc8768e99233e45cc27e842f21a545ce37281431a6224bc4a18a6f0dbe215c65085fd1b961b8c8b9853d0286066c16a82db023e437c727817f1c8e06240c182011b6632343775173a2e639fc6d78dab1f7243cc5248e9d232a290c51e82011ded467e3728143234a466281ac3011be9323613190e0a15742ac8734d3f8aea15cc53786bf1b5a1af43c086b9140e23846d08ea7192e43c442b8ca1208e43bc49e8e8b15961b6c69f81452126) (q (ReplayFast.packedGroup 6 0x441477d4c4fa08219fc6274bbf977e1b8a7e4c7850b05478655a8eab23c12f0636d8ecf1c592f1e5e38bc11b09332e0fe8ccb04712f366098cd301ca3bbc30d86e2a3273c2428483ab0ee6464a5facbf50dbd3fae3118fea9c5b1b6c6dd870919c13e1e36f86db1a0609ec36b83e107be0dc47c34f9b83ae3e6a828cc471a2a09ec8285103853a32fa7f0c1cf193539c67388c10996b08043704ea1948629647508ea31d5232d47f04b5996b23c02742c6e51d0a35da713c6e3182a35847134ec18cfe1b7a5b3c6d7063601a40cd8d751bf22d9c60a505586420c5c8384ee78db23b9c7004e679cce2f2482a4edb82863b6a666c6db06e21a2466650fb8dca0a5419390faa1770e7c86951fba3f61622863cc4707ae431c85d50cd86363602883cca1220d3f0e7e190cd0db139ce1ae850307ed480614e82e305360b8478192011d7e019c7395201864e0b847c1869b0dbe15b4900829d05363c0c14786e305c60b8419382531d8209948818c3500ce38b2900c29d05363c0c17083270d36094c760828f0dc614f490082651d820a3c371853d0d3a2f347e4829b0db23bb41328ec1051e1b8c29e869d179a189c6e886d91f7237645af52018ce216027e4c6e30cf20d6c7e44b5f988646725c1cf830dbd312e62589071d4e368447088df0e6a24226aac6e10bfe09b2815c4bd20552ede5db8d549efb050c7be51dd97364772727ce4f0dbd40d681a86e4a33346643724cb3973632ca658cba3196139466238e509c272e3c709518b851e189c3408d1296bb2d145ae51d1a3a21b6a5bcc2d916f1470e8e186e49c4311dc7104f559eaa1b725eacbd50dc945968b286e499db33b43724e4b9c961b926eac3051ba9398e73186e49fd716cc7f551f3840a47ca8f8d00b23e13b5e0e88ed69eb316ec7ac4ddd828237727c4c2971f11445e2db9116a07f16dc81f4d9f9b3e462a714c6db03ba076c0da8ec71c5137a61f88d731bd12dd601780c1017d2d3666590be9c3f387c5a68e0e9e170e6c7854ec99d921b62719c1451af21a4c6fa50818dc6185c34f8f0696df2dbc840515b828a0c8434b8e5a9ca7394c3705107a20e456a729c30502861b8402c8e531c662dd45c18b5ea3ff3afc79e4c55851e31525bbc4cd0996434a6b1cd030c12358c85d4e27835e389a70ec185025e38725a6cb4d16ed412636f81cf209147f60188cc8a0930b5c8244f23998a15b489c8f22a3f71da42c24e138aea316c82d51b5a36a1b72835c14320d605827d2c6d9032203947d287311c2547e63988e1aa3ef189c147867f1f5947d628083ef07e20d641d28edca16f099485b4ded9bda031c2074d998db2140c2348d98a06f40dc60851f380a6359a8f8cc630b1a37f28f7ccbb0db932d65618ab51ffe40c468e8a66966f2cf459b8cb5063608ba8f6cd790d3e439a5b9c47b0db9456e47986db0db2237c6f0915aa39706148e54b5d967e2d745b951eb83d641aa656ccad0dc547a636d810505ae47428f3c31b1e6d2d9e5b38b5904653d9649b8fd712a23d92855c68921552d865b48b611c6947968058d14a3c7311c128507984ee06ec83c4f6d9eda1b8a8f0cac323af36948eb51df86ba19e424851979546465a5eec6e506020a346fa4d559aaa37fc5ee8d969a5b1b5c13d8ebf049a019469650398b4640e2851c1fb214547765ce835921c939ee4a18e7aa2ef1b5c03191769c23384436c4fe780a23f9a8edc5fd1a8147661d39192a3af347c6ed8cbb185d3c2e1d78df09eef1b7c705874719ad328e483890919461b646f086db1eee3c2a819c5010612015c6b98503206547560758dd69d8b07ec76251d39e0609940fd82529c931b7c2b6867f1c913e967d286d89f531b640c88fa8a3a304cc0188d3a9c931b7c2a886091c91473e0e78f3ea39b42845cb8c12a0b3416437151938bfa0d741f551c98b5647228dfd1bf16bd3f9e0728fe69eff07e47bf4cb7996e464a8a0c207228133d60a18f009c0f357c77c50659aa607c48354e0389fe11047014ed5833a435a727d1631c9e452461e90d121813dee7bd84a0a38f471c35f86e4a38b026405f503598a240d28e3c6bf238e1b5c0e78cbb238a082464d808f0122357c8a08ed4a02317f4808512398c6154482451c78d7e471c14786e30ce632ec1048f83238e073c2818c9b188e448c147827704b6180c83286271c0e35e467850598d5241628e3c1cf197609dc1048f831936096c62386030a06448c8328209238e439c3718d790ce61854703c6e31dba381c8808cf4a0b31b8c33c9058a28b09dc01c80690336379c05f4c4998922f0c8a24b5f9aa62d7c60a4b79863e06ec5aa4ce58bfa0d7467251c5a38a1afc372500d9aa603448354f0b8272305282fce8f20bd47160e791c50dae3c2c35f85fd064e0d74180828f19f640340a3916b16f209f401c82d71bfa46f4672878f0b0d3c2e1048f0aa39703ac0c04e37828e38da785c3271e15470636b8039033647028e4c5af0de13c2e0e786e3238a1b5c339850319f617f41ae8f0b19ca3e0c6a082d720922de48d74fef839e3cc28e2c6bf238a08248e3c301051e0c9c87351c584121b8c8e283d70a06448c67d81cf064e471c31382770636096c77a86031fde3b8c76e51c7864e1afc18d8cfea38b073c193915896bf01545af51c382860c6c66851458c9619348a250d78626) (ReplayFast.packedGroup 6 0x325449d8e8a970b2e1470f4ccd8db611cc36d85151999373673c8dcc9ccf17f47334c0f8dae09f46074ba7974e410436d8e1b0e623f127f4c059060a051c7f44dcd9b9a39ea607c6d7007245da711cb3b166631447f34c0984120c9c7c14f3d84123cf477e8c089867067c1898325186532b637181d11eae409465650a384ca428a665cb47199531c636b803918e13fb67f68e229d6b189c3108bee98a7314c36d511f8d52447a6c3cb9d1732143c22b8f7a9f4f3e9c36c4be18dc61a7c30b9081182e1e148164bb386b22ecc1f54d57864e355a5edcbdb17c2361a5fbcf1d17ed2d2636e81d503ae1afc1648b48967b2cf459a8b390dca357c5a45189a2c6462480a8eb4a1af067486b4c0983aa3afc78180531a9d302e2998c129c7b1b7c6628cc70d120da471e4ead95462a9c65d8eaca0032cec59c90009f2b3e541f94deb9bd60d942504ee78db22e4c5c7867906aa3b9a606cc0d181630246078e451a7d317652f85ed14c147e68fc8c5ca21b073c3728f0f04020a7414d8dc69bbb29bc6ee885719423a0c7538c95221a24f47458fd712861b7428090bd195e1b940a18d7322761b7c5039197149e33b43708cbb1b3625ac10490c91596450c8429045142627c47df905e96fb3a444f8904299db1b9418d8143197633b2665cb43036a332a8cbcddd0dba44ec36f82810dca0c6c0a185050eea32ec35e8bd517de432410486e10c4e1b8c6bd91970dca0c6c0a18bd50dc243243718bef0c4e082436f828100d22df45bd825121c208e405780ad0c0617a40bd8b5d19ae3db46d781851efe35446b45197a32e402c2fe86710a7a40ec78c8f1d07ca32f46c24d698c0a38fa89dc6e50dba050c6cd8cbb09de4324371867f2275366e6cd86e4a32f0c6c034916b04a202bc5b74d9b864e32e414d8b7f853a0b248b551e19ffe47828e1c301238534d682086810cfe2e9c69d8dfd0db634d45bf8ec6a0bf450c4fc8a0f0dc635345518ab1195e3a348228e9115da417c52f8a611ee217d48bd8d9aa0bf1b8c6a68aa3156232bc7469143208a3a44372814315da417c8cb8a3d22c60c146b48c3c9bbb377436e850107ce0fa43728d73010e394c91e8cbb0db948f637281430ada40ec86486e29bbb1b9410486e50dbe021c36e85011ae6394c1f383e91bba48f465d9158a47b1b9480581d120763d2c37190252385394e37082650402394a6cfc1ed23d5443688688e10a061b72636c6df04ee31b291dd0b70dc1443688685010db94436886923b1b461b746cf923d0dbd367e88686e504121b7465d8d9e9e970c041828f4b0dc5394e3708e5300b2030401580a29b3f367c64f886b04fa328442b910d0dca3d846cf8c9f10d609f4650885703a236fa7b0cf6118a207346df4f619b3e328442b910d0dca48ec36c8d731ec2367c64f886b1942215c1f483e7221a09f43728087208e094473786e09ec31b8c7b091989e9719c48d886e09cdf402c81d523b8a061b72913c371244d3bce28e8ef29bc31b6c4798de1243d486e7b29168a47b11e437281430d0e082418d923d0dca0c6c10481430ada1a1c1938cb9213e486c14d829d19a2189c16486e10dc635e429e86711eda1af435c8f1d22d61b5c1b885152476342c73782531e96180c5e3523d8652341a91dc6d70dc614f48618f03188e48bc6248607234d48e63018f2a99a335dc3ae8cd0a46f3b4c6605107a20e39fa6d7cdaf234e46da91ac3211af5476e1ae85032022476c85050d785b6435a919c4fd0a0a1bc2918c6e30a72430a917c6e30bfa14f477191b71e3a305a71bc2991c6d3a4e180828d1cb93a467488e93202a284a797cf2f0dad48b688b8cb6a45709f4043912ca45305b40b78df698a71a246294b37850201a40db8b3698cb328463252278c12103a723ccfb1c8d32c628083ab0d5232c2912c09f187144b67ab8ed72259418e10490629f931b8c29c864f1c1140e681c85a306b23f22798d00b0ada3cc436f52239aa247d2910cebf1b7d3f3e7e786dea43f23f484e4f158dae412c78a8c129c1338243714cb9864e32e290ecf57216d41760da905c9dab0c9476a5057a0ae1b8a90dc6e5064e45f25a4c6e5064e3b4c65c4b698c861e543204b4b929e258a5a9c6df03760c5c5a98b4a96b72d6c5b4823296970a647658b4b169237f290cc6150d02191a7bdc4691ef52ef65de84a0a413073c9044b4d83f62d32815c3ab07ed44d623f8615226a40aa90bcdbd201606ec13b82d90b1e37f290acd6b2415484e0e78fe2a3733b748dc4c4998921b5a908c6e30c2a3b7460b8539212d483e10486bf0dc9483636f856d1cbd2fbe65c86e497e3152c5f88bef18d1482e2808b5e9c03380436c4c8d8d7e1b926ccc6d91b32140c1ae8c8c96c71b641ae8e04a29304dc25b86d8987b30f48a48b6296af057c0b18d7916ad4826805915c9e8f0c5416d8c329f331b5c37191011bfe3c74682850d1f323d1c6f952078dae105c3028df2a40b36f4820849918b938266ff877b1c1144d623f91349e373c6c36b52038bba17646f94f938dc610442098f930d4a3c4a7e2d0411f89437e34090dea29f09dc8a74b4b96fa2d2c6084b5f874a434a6ecc3a5182d33267638cc8a3fb1b6c09991fc9f7306b48a04fe384ee3f8a700c35d1c0137468a086de9c8706ac7214eed86a640ea87ccbd921f144161ac835f182e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc46ca8d6922e61b846ca919b0a7a1b8c7668c0f2259344e23c868122f2344c37186d9181e3b349154f298cd219947944deb88ae1a0428784790dae0ef41b28deb094218145f48bb9096637bc37883df180a34dc8454fed8a1e311c04386d7077a0d946f78bb909412f9e82d921921561afc37286b90d7a32ec5f38fed247217f465a4fed99761afc35e86b92156486482d8be704ee0d6423c850f0d02115c5de8b9920de1abc64986e5233633ec7f6863f0c8e318c6108dbd06ca2eb47ca83592412337c13b8d1519ae1b842d8853d23353e5636b8f9507b213c47ed8eef07d6307466984d11afa46ac6974f958dc60d6423c850f0d02115c5de919b19f62e647ca83ef07e635cc61a83011b62056c0a381491afa350c8d586e0984332ec35f86bd2432416c837845708f2143c34084a117d22e645ce8f7b0d5e2ef41ac8fed0c8e30148cd8cfb04ee1ae461090e9241234ba610c6e308ae2e645ce86810a1e3dec36c8479094212cc5dc8cbb0d7e1af490c905b20de2fa41ac8bbd233633ec13b8c211736324c37286b9180a43a43708c7d04020bfc68a91e50a8a151c2c18f8b19ce3acc3328cad0cc2306c89e8eef16c231e481984d107d52f9e23c850f1e9e311c5f380391fa52f9e1ac84790a1e3d3c610906f0d5e115c34086e5188e34ac626917f1fa61b646b98be704fa023c0488c5f0c2a467c3714c5f8c7e191c6318c0518be38d46238fd30122023c695919f0db138d637192090c96354466b8e4523360fcc67d853d186a1b8410083051c6a050c5c38d6c9fdb19a43328582a1d312cc3788bb908f2143c3408457177a3d3c5cd86af1926445c7b790e9182618142ec8c1d0dae44846078f5722452ef65d88bbc9afb466c67d86e30602402c0e681d11eae3e2c65f8c511afa3fb28d5c4790a1e3d3c85886e317321a041288dfd216a32fc090811d235638ac33a8d870a0635c41b2810f17d63fb2837c6af08ae1a04649850f08f21374837806b07760ed436b8d3721d2304c13e906517e6191c7618f4d0bbe175460b819b1bee311c04780911b9e34ac60686d9234e486a82dc6bf0dca08242ba847920b641cc60c86bf0dca32ec13e8dbf039a314423c850f0d02115c8328575197641cc7f791790dc6021c795826704fa2e3c5c892190d7e1b9435c86bd212a0c440b98175062a40bc05f83bd20de0f841b58fc71bea37b46168f42a0b71b5c1b5905a9a73152c69c8b68a0cb36f483250738aea41cc36b827d08f2324c5c88fdb1de236f41a98c1924321abc28786bf0dca32ec8bb8217042a080465f8c510dc217f47f98f4b20761b8c81280df1cba2ce46e78d7302d6058259cc6bf19761b947a5902f1cb945de2ba90730dae11e47788dbd06a6115c340850f0d7e1b9465d814322ee2ce459d808f1792371c91c8d730a0614049048f4b0db21b8c6bb816b17f545de1a9857518324664371867122f2444488686e0a05f05cc0ba8df6a4331abc22b86811926143c35f86e50d721af423c8cbb028a12e426384c509ee13b480e90a11832486435f82090dc948666fa90731de20d4c36b8dbd04fa2f248cc86e3241248646a890af07dd2f2636b827d011e48e47a58bc9205e45dc7a64df598324284372847920b60dac5d286d7010e3fbc91c91791e961b8c6fa919923163f9c36c50ab8d7e32ec372820921561b8c86d86270dca0c048734f2f9826316c8344fe1864e3f826d4c9fb1b512dce0868b730db52f0e36b837117863cba695cd2b0db939a636b886b1cd2418275cca4f1d7141b68369016985330a480a90ec9bc332846f088e0a17b23cc85e4f7fa23a43c480ad015141d3e9e7d286e29e6b3cd48758fa69b5f359460850619ece3eac6544e018db219e470050918dca050c84850ef84121b9435f86dc9943328484e90ef20c231928fcd1f90db545466bc869f1aed404e80991fa99474304651915096bb34cc6989082a09f413c2c4505f8dae21ac7e58ca49f7f42747d88c9e99db45447d88e7ea29f04cc097914e9ea319e47a851979d8e09041228e60a0cb00e46a24d2b8a0634aa701ce030db147ae8f581f51aa547ae8f59064a27732ac7eb513384c244ca657c9431a62252c8dd4c9f993e4274877906121e942f670d88fd21de378447090f4a0334064370521ba33e1b8a80cc53d0d5240647864e879d0e486a630cc9519563a2c7eb8c60a20b441436c4c879c36321a878ca2921e12eee5148bbaa1db28a48764e91944e2eea822d0451d212d5e8228a14a087410c748514392c2450a625cc4b12753a9e753893a99573a9c49e4c959d4e32527e1cfc3195539fe7e18e7e99533f0c49c4ca1994232a2741cca11d05327e64f8ca89f0f09dc7c34e7b8cf239ea6f5cdeb0dad374e6e98b56a46f48dc3724b7f858e2dfa69fc31b21a92e9e3408ba698670a14619511fa23e1b8265cccb90dc93a4e74986e49dab0b6c76a4fc58d023f12848d0910dc93df61468f7c99672e6465950f98d7e1b9273ac5b71ce930362158c0ca003082c8004e13991e01ac0588dee99a333443724feb8ae63faa5c9cb931c2538862b78e2097872f0c87c4e7b88823b7429e86a90c71486e745921a98c345a4630521ba43631826c6c6871b19386e64f8e8296eb09ec88c808700d2066c5ba4b4b928634c45a5506f877a1abc83751b58a2246d270fcc4b125e) (ReplayFast.packedGroup 6 0x3fbc13e819b2246438468a90af1e8e098c0478091236641ec6af90dd1882456c69a907096ef18543388fc9226235ac280921523662ddc8698f070c0217e472684c9175e395a605c493093233bc6c54fd197424852620cdbd188212547e8513197362e7c7834f6b8dae066c7b54ba5833640aa682cc4707ae31c27b3c9431ecd39de06d8e769caf395c68251f5828a313283dd07b1cc20c446bb50bb8642454262ac1cf064e31528c7c4f3231d482e8b18bbaa1e71b8c29e90f29c13194470451b38c2a19c47e4850123660fbc90590bb23ea2e9460b8e092262302a8c8c6e505fe464282dcdb71f793dfe4fc8f7e9ecf3d9c82d4b719ece34ca702cbaf175638128c7ccbb231d47f633886df22ba41048fe8b71182a41748278e0a9aa33094836518fa31e1b840fd86bf1ded481613b81fb04ca45bc9028fb4a11b42346a84ff3a03641b2902c0ef240a4572739c6d90882333a7dcc2911f7140ae36b827b22ae379c7b5518f991e14041d5918f0a32100c3bb83fb08020ffc2fe902b21a639cc5d2835f1fe643e435c853d0c2a19c41d585fd0d5234fc28090d30412050c8b791350b12429c1048d910d36304c8c291cd1eb233e47b150a799e643248538bfd1f313fce36c86e31f4a19dc1678ff31aca08247668d0d230245bc7604ff38d7e1b925d6cf571f013b0676090cea31f125c64785011b7a17f48c78bad1fe61854354853d1ff6144c86a922517ca14041d58c8f21aa489487586bf1e121b6436b827b227e03949078105020646a489b90251d121b7c0a79141053e3b22907d0d50d7e489490786d704f644fc1d58501204202448128e89206a053c69e8f35053e44dc6e850218dae09ec1d5850121aa4894869902119623c2436c8c3922ce41bc5f58c1722ba309c8208cc897cb425c35c903c9fe73fcc35f86e49fe71afc10486e3060233c27fdcdbd191e463c2fe8bad0756125c2808ffb21a63fcc5f28c771d6214846038e6ca31f1b5c13d8c8f1b7a311c7b550218dae017c8108df89eff2d5c7bf502b8bfa40aa784c35d0dae17f4784902b010e463a5f5c5fd0db2041436b827b18722fac6cb8bf4a44b1b5c91291a29b2f1b640828501075637948758cb1084e365c60b8677184e3b1c7324bf3864e3e3a750c6e1147e3a82700ce010db12f7e31391ec977b136c26c90709c0311047004cf580d20c6c67a4bad975a2eac815506f884e482a734c44123bd489604b9224a3672eb48d94d519aa2382284fc143213d2f865cd8b9f17462f828e1d1c30dc9329685e88f30db621ac42b8fcb194a39a2712c9431a6238927decfbd21e1401e6989006a0b7252c90ccd31210542ae4978b5c9ff71b5c13d8ffa96b3372c5278a5296cb2d945ac50bb8a0242ea5fac6df039e2fd2815c5012055324e28786bf0dca1ae435e84791976324c34084570d5e42ac90c905b20de2ef45ef8dbd17e632ec35f86e502863ad25f9c63f17e6191c5f184d703163cb460b8c0517a62f2c2748bcf028632146b7863f18c6191c904864b1a0a181413b8e4519ae472471f4d6f8dc635bc1808c571a8e41a479780df2096306c6f88e751eae086491d92029adf0f5c8698d730a062fec36c4c858dca143c34086af08ae41bc5f98f2d02862f8c60b8bcf09d22f2c5e98647180a062c26b863f18c636f464984790dae31d413e837d190a35bc85886710cea1b8c36c8c7917f63cbc1ec9112a16342c480591f119ae2e2c8e48c030c96341461590471c8a38fc2ec8d5b0402345479f8cf3060a43846e78df11b320c541318d73179a41aa601c6e518063bbc04391249ddf1b8c3728eef0dc62e541ec8c7b21a63da46674eef98263bbc60e8c792342140c8ec86e0a16309f431f8c630c8e19b4858910d1eee395437091c917fe36547b785890bb214f46018e40a08f09f40439047217242d43018d5aa24b42d48924f699ae62fea5efccbb0d7e1af483786af08ae1a04649850f0d7211e42508bdf17d23da465d86bf0d7a41bc22b84790a1e1a042508bdf1a8a1abc37286b904fa4194779901f010e48a430a8bd70dc548a631f8bf318c6345c914818b1e5a305c8248bcb1a26402c85c90b51baa026404e815ea03f1afc3728cbb203e050c69b501f99761afc35e86b91de611e4287868108ae419413e906f09422fa45ef8d450d5e324c372863f17e6191c5ff8c6303163cb460b8c0520922f4c5e58bcf0de239140a1901f09e2311c7ed8d25181e40bc60e835d17aa3d5c3708dfd216a391c890501f98c6434c80f83f31ae61b641af8bfb026e1b8c90491791bfa15e408e8e3f1c3217647858bcc9ed31b5c7b486251e2a412c3028f1b179e34e460b4f698dae2fa45ef8bf30c8e2ffc60b8c051ed22f12779d06f08ae11e4287868109422fa45ef86af0dca050c1eb8d3717e6191c5ff8c17180a3da47794d378c4e185469b86e3222e432c3704bbd99761afc35e921920b641bc35784570d02143c37286b908f22e6c5cc8b9d1e9e2ef45f38fed22e61b846f5827d1ef611e4287868108ae1af435c905b19761afc90c906f1bd6419413e8be70dca3fb48b986e1177a3d3c85586af06ca2eac794863f18c64124689900b1e621e3c8f882551bc6085c2bf82db05aa048408e82670a7a44cc63386e3013638ac914902519213dee2508f7b17d22ed45dc84b31a921b647948647180a)) (q (ReplayFast.packedGroup 6 0x46d437281431b3546d68da86bf0dca08246e08f1706522f5c82c8ef70dc146d68da86bf0dca0ca46e08fdd04123c5c8c98ef70dc13f7636b91571fb946d635f86e504120c6c6e091b50dae3f740cd8069197603bc0a58d7702aa060278bcf170dc21b646e086bf0dca3b3c822847904ee39c43718da1201645e26d0c26503fa0ca412d5045a08a1b8c89b8a071a9a2a8c6d18ecf12d61afc3728f170dc207f468e8a3f063623846d086d91b822bb45658a4f238244ec630916916fa344474d8a6f04ee3b5c7518b7520b6295c53390311ffe3aac8eb8ac3156a2ac40dd909b1d96398a5bacda311ea1b647b988e102863d9c87a8b7510d547066e08ecf236a4702822cecf1b821afc3728f170dc239c436c4ecf8d7e1b9478b86e103fa0c6c767904508f21a040a18f55065212f425f90c91a02362c37150459e2e1b8468e8a4f147e25ac4708da110ae328476791b5227645a463086d91ee623d46328f67208a344474d89431f96370435f8aed159629bc7568dc10d7e1b9478b86e103fa0c6c7fc8fd10db22bb47dc915523c2040c7698329219147863708a6f03fa0c6c7fc8d1d147e2b2c52791e1226e281c6db8fbd14ae299c8188c8320fe0a345bc82b5169941fe5588ea923ae2b0c55a907f1f3e27c44fc507fa0fe3d4a8f0ca6f03fa0c6c7fc8d1d149e2a9475191e12062299c52b89f11efd3ab63718aa31a9a44dc7518a071b6e3ef452b8a6720623ffc7568eab1fbe475c62c8ac3228e320455a4fd187ae2e7c7e8515587ae455490a51e1954a478416c91d11c4d3b3e78b86e10db21afc37281fd1b821b5c1408b511d9e31c46238b37033600e47ee8ba501de04048bf850f19c13af65278ebc9e2f3c5c6e086bf0dca082413b831b205646d40a18b5a9e2f40ac1eb8dc10d7e1b941948f170f022f5c371915f22f21ae435e86bf1b822f5c371853d0ce21aa430a8f1d0dca4564904867b0db23b5c0e68ed322be082413b902b0a020eac2fe8cf31f2647745df8e29020246a47818fb50142353a714c53d226e1aa435f86e50412370413b902b06361b6471480ef0e5e31bc8fe4e299c5208bc85f8e1317823e8a78bc6bf0dca0ca4815850107ae0eac2fe8ee31e2e44bc0a190c899032ac464090ef10d5465e099919696b701845ad8f00a32f465c6c0502b8d7e1b9418d86d91b821b5c638803903362cdc62390ef1fba418c8158ecd01de318c8bf86e3174e2ef275ecebd1d22295a80aca4f1d3e3a6c52b8d1d147a3dfa748ce91202a2eea713c2ff05b206ec18b828d1c4e358486c4f9fa26e45ec7cf4d7f9afe317473e51fd8a7a47f2624d10f189137066e086e3226e1b7a6e0c6bf0dca0c6c194814322f939f673e8dc0a09b39848264ff980c208f47fc4b4d84ee0b640dd8b4c98df09dc0e681dd18dd39c676b8fb91d9a3b4c73850ef863e06ec8778f36a3c32ac48f04fcda19a3f348cb4b4592ae062c4aa4b47968e2d148364b9997322e6c6ae4ba197422e8c6ae4b3f967e2d048364db99b72022c9104b558d7e1b9275cceb91fbd3e2630a82d91d963e240dc8b5523da33ec329909697632ec45d5857e9e6740c45768f329ce33c0c7385175a2ea022c8b94e5189723942679ccf31b7a3412679ccf31a36463c90b8209062e14048fa8eb5189a1304661917d233a3a12626c501189946763718d7922ba18f47b64cf399e636f48ce8c4707ae3daa8ced18f0a02313290bc56d242e1b7a679cd1b06321304370820119e5346e68d8dbd1a0b0f5c6238f6a9a3732ec68d918f1a0a140418d91f504123ad462684c1219235dc6bc84cf2339346e35f86e49a0b36f468283d7188e3daa682cd050dca13048c7850118992d368e88b4ca42b2af455f92151a3534166de8d05188e0f5c7b54d059a0a1b840fe831b212a355c3718b73064e36cc1b6876b1a76051426084bf1e0a424c8a88b3d1dbe0a6c299902d0cfe483416491d31fa134ee8c78501189936ce84a83270a021b840fe918f1b7a1b5c7b5808f0122357c7828c4c9a6734cc90c4b7386361b840fe9095064e355c280918f0dc62dcc6d9921305ae36f468283711a762d8c8a78d09239d36ce19386d718e2023c0488d5f1e0a31326abd0950dc2463c28091f51aad425665d86e11a0a44dc37182ff0a02463c8fa8d19098231327b5c6d704f63daa90ac65d0cbe4852682c6df1a0a42541938db30dc207f478286270dbe425490984c1028a12e467b831b19a21b8c6bc8dbd0ce23f2489891d51ad63a5c8d94b7396e604147005095997642525d2cba50dad42566d984bd097e428425c831b0982051436f86e103fa463c6de8d19212a34046bc82f505f61b8c739867122ba302c89890410cfa47545bb8df91a763b3c09a813122e6481413b8ed504ca02540498ed91c5e38c467d90129bf304048b9808b2301475618d86d7238201a4140819b23aa37e4665906f16ca3fc49084b638dc6140436c835d0cf211045b18e052292376429c864f1f922f7c6fd4dd98a02376487251cf8a0231326d9c6df1b66311c1eb8c709b67463c2808c4ca43b462452151f3a3e648727dfc8fd1f7d34263388615028a44dc2608d091f9208048c781cf1b66473c1b6829b053a424c6e385331c123c428e7cdb30d7a08040e791cf231e38cc5bb82771b7d36ce73981050402073c6d982d7239e13040a28dbd0dae) (ReplayFast.packedGroup 6 0x2a9c7bc4e4f8652393c36e8d830db2333c21c91db0dc20c146c186d9199e10e48ed8d190dc143461d38d849c9f1afc36e4f79956235347bc4fad8cea3eb2676c85710d6417c6764f8d87ae14447c64c9f940e27c464f89f9141e21b449788571c9e434480d8e7ea1a324bc42b8ca1126e252c4f886df1b9a458c73f8ba121a131b636f82d9006e07446364b45949e27c450386df1e66297c5308f71168a17d48bd90832009373650391431eea393a8a9ca53167e453264fc92f10da327a612cc87126d327e64f893712962d148414c959d4e32526c1cd8319761b727f9c5fd074e10446f44dc39b86458c7f98c2522a53fce4f889f9141e325c8b18ff31b99441e4fc8a07141e441a612cc2517423672868d0d122f5328e4978c9722c62d1c5d08ca2a1a32e7c6ce51998dca326c1048091011e46626c1c6e31b061b940a190c89f7b44747de8b47167e43448414f8f90ae3e3a6d3c8570dae21ac6d35107925e215c8b18e4f1742441c6ce901b1aa1360e35f86dc9ebf0824048808f1ebd328e87f8e24a0bf215c82f5109925e3dc48848b4519453eee7dd8c28987730ec90fcab1243d3eae65d86df1f56360c81f86db226e3c9436b86e50286366a6c1c6df207e3eac6c186db08f244dc3728c5304121b5c5bf8ef89b071b7c6c1903f1f561b9418d81430db61a1c23c8d0723e61b9418d86db0d0e11e4683856d0ce244441af853d19ca185465c820916921ae435e8d9b191e0b2c15e8d7b0dae39946ff837107ae41f42588c489a0f1b941048d069e8b11e43438e211e892dee5218e9d23293e3e36b886b1f96441a647c31b191e145436b906300d23e3c5bd8b6f1bcd40fe65d86e31f561b940a190c8a3e71b9418d8143060208246684dc990da2d7469988831102406c2138dc89f571afc36e4ce58a7a19e4672522787ae14541d98411244d369e7e58da69a6748646998fab1f85427636f85510d120da46598d2720163eca6c1c6dd0d7e1b7437086e503fa1b8465d8ef69bc33a0c6f04b559aba458a7e6c133025e04d40988fcc995343145658ca89a3f2cfc6748f3298d731ac60b4fb19f6232826d2cacb1b4930fe61f8d1f16a9487e8628d4d243d40166db89f9202a283c75191631d523af4802521f9d5232a27d8cfb1243d2d566ed8c2ea2fb294c5cc914c990f327c7d88c869e673a6c7a08ea31e6532a67408ac3195230ba802ce81206240146174ca99b4a376a802d0051bb547ae52c8a689d3f295c74f4e8b94ae29a264acc951d153a065768e809a3f2bb468f4ddb95da376a61acc351be144161ae91049893312436b4bc397861b6a6cfcd9f23d52dfe14d8b7e994b329436b4fc39f86328465450a3a1461afc37250a386521afc85186e30636050c8be4fad8cfe3eb2851d09121462d546c1909d0d7e19c47f5913720321b7c1008ed723e61b5c81f8dad19e645cc5c9808b232243ca84ed09d16aa36b4795900b22b13cae84890a316aa1b841008dad04ca4274795808b1b063b5c35f85011ca24644551808710d61b5c623896b14de2bb467986bd0d721e046a68f7315963cec85b89f1226e45748bc8eff1f26281c8208ab11e36323c8ac8e1b19563f5c8b490a9147e31848218d1111ea3dcc0e68f57235203bc71691f9026e07647348a1b11c2447487a8ea11ece45c285bce1b216d427685191370dbd321e643909c9dff022c77f923706323e2285bd09d193e23f447088f50ce6423a8f9c19b040247cc85b810101de3f149044f3b8c2a19bc33d90ce9813344474e4d8396aa0ca46c18c0921221af430a86d90ce62d5423884ff08823cec0a186bf0d52380c82c8feb1dce14f473d8f512126179c1d48c010c9a13545f48d951e42447c7f2808d22e9360e5aa83291b062d5437082011ded302685191370dbd428e851832716a9428e8518c0916a9428e85186d721221b7c2a8867f1f3633cc5aa4f9b8dbe182466d50a396aa428c7cd819b010e377c14d829d2206357c0318d670592471484880870336428c6ef8f9b22060a5468d8d5f00c6359c6b18fef1ced471636f827d007247148114e778aa219fc66d4ddfa146377c7cd8e77197e09ec6df4ddfa1463e6c0cd80872122073c36f8cf30aa239dc75f8cbf00c6359c6b1867f19b5358e68186091ac602646ef50a396aa428c36c909920b1428e85186e09cef052c73b50918d7e4242634c5490b3a31a2848d0910dca37048da909f19b21b8c82c84410cf21b840fe8b3d04ca36e479e808d0116093c6af91ed20ae016467d90371c5d336684f86e5236a0c6c1478cd8a13f1b9419391b4a1231b948da9091213e1b82848d0911cb246d43728dc122c20824679916f0dca3a5c1048cc70dca3bf41648cb8998f36fc681827b198e1b7c2cf86e30d5219fc66d854d0c2a44a47b6843b20961ae47755161a36a0c9c3725091a36a1b941939090a06f08ac81b4e599cb246d436b86e51b8209ec193820922c2429437051618dc646d436b8dc10c2a19c40438209064e335413d86d9020a17f4894853d22c2310c15f8dbe9cb346d46e086e504120c9c1478e590db230c416786d704f6021c1938209020a46b46df8faf058a30cc7308e1101ba385c6964dc18d7e370436b91c3236a1b9419386e307ae1b9410485010c2a19c47e48f170dc61aa49174f179dee1b828e1d1b50dca082414791c29b83))) (q (q (ReplayFast.packedGroup 6 0x24bc64a8ea71a3e2d2c7478e4f1dca321c65790431a221b7437086d714de250c4a58dcb0bfa314c6988d830c2a437c4b5908313f23dfc74e9227140e283c8ca8d830dba39543708ee50dae185486f8e4f07ae14547e9853d18a619c47f95195959646548ed8a4311c242b46514c558db623d47b9896b20be420c71289f91efe325c74e8a43232a36ac565903118aa471c6418aa311c23aa4862918715863aec68752278ce2489c7914ff3841233c45f790c91af20af416590891fe64842772ce550dc2372c51e8c5313e2215c741892f192a3a9c68f8b4b1d1e34c44a18d830dba393c7728acb226e281c883896b033645a482190a91a223ef44f888571d0624bc64a8ea716963a3c4b59169208634446c19137140e42a45658dcb0bfa250c30a868108f2437c8bc8a6f0d721af42ba91db11c22e841eb8ddd1dc646dc81e918d211615e42298d41196d2e86503886d17423a7464f91949f7b23d47d889371296420c7de89f91d3a283c53791951486458c5a38b3f1db5441e6c186dd1dca44dc5038acb1caa1b846e585fd147a314c4f888571d0624bc64a8ea71a3e2d2c7478d311286185472786db1bc2437c49b8a6f195e252c82190a91a2225ac8418fbd220e27e474e886d141e46541eb8ddd14863b8c5aa5107925e215c6f089371296281c69890831f7a441c5bd4c9f993e290a8edc4790d0217f430a867106ba140c8ed843908a634848ef8bed09ee399a5d0c92f10ae44747de8ba1129636746124ee598a6366a72acc5304023bda629c6bf0db9347e6c186150ce2353455886dd1c9e27c442b8e83125e32547538d1f18a61b5c4358c871f960f5c2888dc51d1e39543708a3d0a7a3b944708fc3240e082413b8f49140e34c4678831b17de43248dd8d7905fa2a8c82190a91e3a430c844922f1a2235cc6a290d71f9a29bc7078acb12d62d126a2c2770412293c7e18d4d156227c436d88f30d0211e422b8a6f241235147a78dbd1a9625ac8298e9b21fe3a8c73c8dc29c1f041415e8e0e9b873aa46e1514393e2450c4fc8dcd1d7a281c5278d4d156240c46e190c514be29847b89109158617d48bd8eb7187e3ae47bc4f498bfa1b5c30a856d0cfe3d2481c8f8d0b1646e2903ce550dc21b7468f8c530dae1af428883d7077a481c6c1853d07ae1854338820919e243246bc9231212e469c9174e559a3e39526e1ca071a9a2ac47de8dcd1e82370a72ac2011ded314e68f8d831a9a2ac436e8e4f13e2215c741892f192a3a9c6298f7312d6329c72a86e1147a3b944708ca1126e3d948b490431a22396c79c81cf24122b2c89b8681140e23d463290ab14de2e648648aa29e73396c1048e55147a215c741892f192a27c47278c5312d6329c7538d830dba1b8477288e119423d948b490431a2224dc2fe853d1ee63ce428883d704fa347c30a86711a9a2ac48cc8d1f1b3546665659137140e29bc8cc8d0b1546023c5cc8b5d18ca23d423c8fd922f215cc80e9113166e479c18d8dc7235e46a40da8ef5183a0e849188f1d220a363a5a2c9f1140e42a47de8b449cb7395451e88571d0624bc64a89f11c9e314c4b58ca71d4e360c36e86e11dca23846508f6522d2410c68889370a7a3dcc79c8d1f0c2a19c46e58e5b159644dc6498a0711ea319485589f91efe283c74e8209243e402c0e881cd22220d4c916831b188a383477a8bf9212d487e537853d04fa08248cc8d0b154602bc0558ea3243e40c46d58a4322c60c6c77a91cb1e3a308a72acd1f04023bda629c6dd1e7214441eb8d1f1b0618543388d4d156227c442b8e83125e325475386db1bc21a0423c84571eca29bc9048c531e9e39547478a071faa1af452791991fc625ac55191691b36410c8548acb219e1ae482486e1147a2f6c6bf8d111aba3ccc7fa900f223941261048ef69e73347c6c18d4d15621b7472789f110ae3a0c4978c951d4e3ce47b9896b194e41248de86e1147a3b944708ca1126e3d948b490431a2229bc8478d1f1b35423e5659137140e423c5378a3d10ae3a0c4978c9512d6329c7538ca11eca45a48218d11126e082401c886d04fa360c6a68681241209448cc8aa31732372464c90b323060c6c0cd91cb16cd423e47a8c6521562e648648aa29b8740c452190c514a62b0c687cd0f1ef230fa8dec2091a3e3bda824c8571d0624bc64a89f11c9e3ce44b58ca71ee621b468f8d830dba3a9c8248acb226e324c50388f51f6224dc7b29169208629bc8de86e1147a372c6888ee511c231948558f7f1b863a7452191949dcb3b948ed51bd9a3e080477b50499e72347c6c18e5b85ae073c1048fe316fe3c3c72d86e1045a14f482491bd186d3ce668f8d830ce2353455886dd1c9e27c442b8e83125e325475386db11e6378434084790a1e115c49b8f6514de482479c8f4f1d1e3f54104919921c62a8c4b591692086366c5659137211e281c2b985752152407463a8d2b06fe23847578c651b923eec8028b9917422f5463f90549fab324c36d4dc393e227e4507892f10ae370a68fc6bf0db945ae36b829d053645aa5ccd0051732347a6aeca3d0dc235345588d4b1aba3ccc88e90a9140e1a247ea4d1f947a1b8452790051efe347a5fcc6e10bfa14f43388f190b1232f45fc8ffd1b093bb62fe861d0c3e304c8508eec973b2e745d890fc990f1b5c7e5886b10ae24dc6438ca49ef3) (ReplayFast.packedGroup 6 0x428488f8d830dba424436d86e30dbe0f5c1ec86d716fe3d12850d0a1052a19442288e4d246a348a7e8cfd10dc6424436d83d91e8a2f8465c4fd19fa22f8465c511f9b061b7484886db0dc6447c1048d830dba424483386db0dc62e7c5cd83290c4e42ec1048329188e13e48718fe1201645e285dd0a1052a114485d511fa23e08241948c4709f2438c7f0900b22f1447e7e886bf19713f4637186152143424436d87810d721af485050678dba1afc83383292191419e36e86bf06522fbc83386e31fa2447c1948d83203208046618ebf1e4a1b748288e490c4e0a7414d8de7213a0b247d98d271b7a3884837827b1a2d388636f8e2119de32cc60b856b1f6e2fc46349093073e173c2eb8df09d7f0ca45f78d8306521b7488f90670dc640641008cc31fa2392436d829d0536379c75f8d1b0dbe15447d9866719b53afe164911e9c931b5c79286db1a363922828d11f0652419c5f786dd0dc60ca46c1901920a20a7436e83d70dae311c19482011d7e45b468c821f218d3f461948bef0dc6360c88f832920ce406410081cf1fa20a7414d8dc69fa31b743718d8320ce40641008329223e073c87186d71fa21b5c19486e32032080418d8cb9242635ec3138f9722a23b743c29096a0cf419c6c186dd2122488c6f28209063635ec88f832919722cf4668829b1f0e33148318d2904f6379c5c08c73038232245c6821b043a3c9c7624b8d84ae2e345c48d54998b189c36d86df0a021b5c7e88cc50cd644e41648e3b215d3e1e18d820919a22cf46c186dd21220ca427a83d709f23e1c36b91e302ae3c9a911c6dd0412447c19486bf198537966c186e30dba424436d82090636447c19481cf2426438c6f286bb0d321a5435b92231fee418c36b9213210137966c186dd223e082419481cf21c6484c18d8d7b1972189c6f28b370dae3f447cb8f129bcb0ca48718de4a1033f447cb9080a23f1b7488f8f0ca1431b8c338850122f233bc850839f211a434a88fc2010d7e0ca477b4f0d8dba1afc19490c90dc217f46c183ab0dba1e0435f850106521b8c33890191e1a1aa429e911f212208645d98bef0db6189c6c6912b1bca1b7c21d83d7175209dc36b8ee10bea2d426f2c6e30a021b841d585fd1eda379488f911b19b944e6371867122722efa85dc667217533162ce8cc51ad62d7a659c6df0d1215446598cef1c4238f460b8ceb18d2186476f85d30b9a424c7ed8f1e99d71b7c3448551196638f476e8c1719d617446344b37839e0c9c6948b37167a346410d8ec4a2a31b8c909831b1f2e454478350818dc619c484050bb8dc6185478990bb2005360e1948d829c3b038470e4d839b061b74727867106324594370853d0bfa3a0c36f856d186e167c2ce85a11efa459437085fd1b0614f47278eed22ca3a0c36f8d830dba393c2b686bf04122f727bec2091efa3bd430a8bb717ee0e9c7d0869b1b0a34a487d85f10dae433c1eb922f0d0a48ca741d1650dc217f46c1853d147a393c18c86710dba215c741892f192a3a9c4f8908522ca1b842fe8d830a7a393c7768e4f0dba1afc7498f9d041233527cec6dd1c9e360c8b286bf04122f72842c20904ee06ec7be8ef50c2a42147ce907921362a8c78e8f6d0dae21ac6438fcb1b8a3a3c7d08e9922f643dc5038e951a223c648b38a6f12d645a435f8bef21f63b2c5a98acb18da44545cc86db11e6417c6994f198bfa14f43388f191b2647ea7d0cfa10dc13bb63138eed193a36d46ac4cd599aa330404780911d953a4e8b286d70dc2393c36e83d70632360c35f8e930bfa14f433882091dea434478e9211173a13ac8db51659c9e1b7435f916497bb1b8429e867117ba3a146bc8f1d17f23db2868c6e10bce4342727c6dd1c9e360c33886151a3e1b7c7d591370ada04141048d310dc214f42fe831b21323bd48448bb717ee0e9c34d8e6b1b0a0b2415e8bd122d60f5c6f44d3184121b7435f8ef69a3f360c30a86710dba393c4f888571d0624bc64a8ea71a3e250c5a58d311d1e314c527820904ee378436d88f51ee63f744b590d71f623f2c1eb9169126e410c4a5908313f22d5c614901519ea33b48608c971d7a3a9435f86dc9d4b3bdc6788bef21921b846bc82fd15463db4880853d0bfa42247e68ea50ca235ac9178cfd1ae623847078da7159630ea67ac6db0636082459b915719ea00e488c91451bce47a45a79167219e313c7ab90010d7e054c6784de198a609dc10489f110ae3a0c4978c951d4e347c5a58e8f1b0618543388d4d15621b74727868114de4824871896b22d2410c6f08fdd21ae3f2c35f8ef719e22fbc86486e1147a35e417e8aa30a7a344484490c3245e3f346b985031bba2384707886b1f862d126f0c9f110ae3a0c4978c951d4e347c5a58e8f0dba360c6298681241225ac8b490430412438c53784791a62250c30a86711a9a2ac44798de1126e252c84189f916ae30a480a8f8f0d02482464d896b14de08246a68f5f15461afc77b8d9b0dc228f45a24f8f8dae3e3c82f85152182325c75e903119063aa435f8ef719e243243708a3d1af22a8c29e8f6d218648bc8a184fd0a0a443c5e14b45959644dc5a24c5393e2215c741892f192a3a9c68f8b4b1d1e34c44a18d831a9a2ac436e8e4f18a639543708a3d1b963b9436b886b190e3f2c657894b14de410c6888c551caa28f44f888571d06)) (q (ReplayFast.packedGroup 6 0x360c89b8ed70db22ccc6c191ef22b2402c86486e2a26f1b7c33f9137219e1b8c33a8fa706021b64014870301ca388c6289009235240947ae4ed798221b6c76b8d5318221b6c76b8ecd18223b5c7c08623166635347b68d791fd615cc8ae904123a1354e76686e2a3a3360c36d90a30322036c0a38161020203bc36d91d11aa606d410482771daa33c48a583231f9a36ea6a6caa31f0215cc8ae9041226e281c6a68c110db63b5c71b8ab12146360c7f48a3d0202051c70f8c4b0ca61944537896b16962ccc7c08feb0ae6457431d8277172e0834329904118221b6c8518ed701b604040a38d8303220c6c0778fc123a2387476a90cd182a2e046ba911f02d236ec6a382fd232d2d2e5a5831b01de474470e91691bae442c6118e8d16fa27c46044ed798221b6c7c08c1f1b063b5c6d74f8198221b6c851892f189623d45998d831f02306c8f78c8d14de25ac68686d911c2368c7b981911eca3a1c8b48fad226e1b7c5038b7d200e3eb489b86df0ce2343436c8c8d23de3e0460d8c110db62ccc6c1820922de2eb48ae81470202036c82090272152021c61991a30bfa3ebc133904d236142a67c08c8d12d6304462586db214624bc6868da31eca45a47d69137140e1b7c10491ef1b0627c48548c1b175a3b4455186d91fd228f45c7901d1d0e2df46a686151ee6238453788f516661b5c43590f516e23dd47bf905b1d3a3a8a803d007186236dc5518e251b061b6c36f86d922ae48aa712c86b21ea38946c4918921e23a8c8c090a31666360c7f48e37147a32a46d491ea9f5b1b8c64691ef2191343664687811b0608248f78b331a1a43247d686e30dbe402c8ac505ba0b63dd41db83df1b06304436d90a303222ccc0a38e3715623aa486290311a3a2d642db8e75229a30d48bd81871ba543c68788e9c9ebb1b6433b86711eba2e1471c4c319862467c19290a302861b640c88bfa9f0347bc6468209191a3e0436b8d8318b6482c8fb86e30ce2021c13e8b331e6248e46df91b120ee30741a98c12a0ef360c36b90771ead47de6468f810dae360c62d920b04fa47dc1048c8ca3ef3b446df90771ead482e6468c110db6428c6c186df226e1b8c9058c8d0dbe44dc37183010cea47dc10490e6a4171b64711920b04121b8c18090e69f033e048648c8c9f0332341048c110db6428c37191370dbe360c7c081d1039a3144813896b1c3e27c46538a0722de3cec8ae8b330a7a19c46a68615154629bc35c86bd18b624bc62588f506363b546b28cf1234a2fbc6bd8bad1d960bf451e8b6d16d63d6c7b69101183a2ac4326904b18263e147748c8b1d2a352c76e8fc510d642f47b2916921523024803911d0762392c5278cbd1bae14446f985db1f2130267ba914d20b630227e2c19b1f89375e36d90a3125e23d48038dd710d642f28cfd0a31c463b5c8cf4c11982246fc36e8301197633c28dfc6e3237e1b8c3409209168d46fe36f91370db9482690486dc968f2d1c60850c982864322678c20919e12fee5fd91bf1b3e1b645a180311f4a04cc01582d1201a3852608cc110db92d1e6c191ef22b1482e36c8d8323ee40940148fa6a1e3050c878920b147a2d1c59f8d6ca00f250c8034fa79b0619dc3388fa6966747bc59991a50dc12f6636d856d0dae2f6428a8ccd1cbd2cce64686dc99ff33fc0eb8e0699ff381c67f86d9020a360c1938b33166a02347d4802923fe1b8c370853d0412342c8438ce304f2099c36c81050322050c6788ef9240235e43138e611cca19dc77d4cff99fe075c7034cff864e082418d8cff051e1b8c14d8d83053a474c67286e0a37f360c85191be97b31b6c23c8bd89eb73d6c3714d0d9a1a40a28d2c1fd234a3bda768c293234a3b42618cc311b05381e6c18209234a381a754cea91d0236946ed8c2e9c3f23d436d90a31c3d312e47a86db214624bc6254ddba34a376a721c6bf0dc930268d28c08995346946544ecba34a3b2a740d1a51d01392e8d28e4a98231afc3724befa34a2fba8cfd1a5233d409e8d29026a193469486450e7a34a439a678d1a519e13be68d28ef899ff33fc8d2c6bf0db946fe76b819102860c048df8e231d9a46948128c109f4b1b640158fa49c0f0c9c6b28e06982330447ab8e42a017402c808520185ee0c4417892011aed428e8518d829c470c0471150a3a1461b728c4cd8913e2462268ecd1d22f930266048dab1d4640c475490c51d0236946ed8c2fa3de30ba8becf75149e45f26d4c9f11b51397e36b86df06e21a2472f8fcf224d3e167c28c6aa2fb45f45cd8a4f147a1b847a08e8b22a633a28beca3d1efe3dd451e86e11e823a2c8be8d4aa3d740c45accdab16b247aa5b8cb712431392e5518c091c9532a65588ca89c973a8c7254da99b52487274ece9d20ea43b2725cf41206232a2765cecb1c9532a63718aa31a9a32a25ecc68717b132a67548ca8a17b42f470d8fbe9b4b2b0c6d24e8195963a02876d0ed1d3d3a768768e9ca31346245dd5197825e465a68eca4f1a3a3d026c1cd832032050c37250198d7e1b726c1cd830dca1afc36e4e1d81d6387288fc17102e608ba6c1cd8306521b7435f90c89b071b8c6c1911f20321b741948f0f0dc6360c88f90190402419c21f86270ca2393418d8d7a9e1f1afc787511f9b061b74833911f0dbe3f4488f86df0412360c36e90910db6419c371843f0c4e) (q (ReplayFast.packedGroup 1 0x32341938d8304123e0c36f8d83064e33fc703808d03ae1b746858bf31a062f6267fcd83064e082467f8b82991b32347c085730c46307c60886db2146) (ReplayFast.packedGroup 0 0x36e8e430dba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000880040020000000000020000000000000000880100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000880040020000000000020000000000000000880100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000880040020000000000020000000000000000880100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 91, 157, 205, 218, 231, 235, 251] 0x8000880040020000000000020000000000000000880100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
