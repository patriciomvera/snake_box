import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12b64f278)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe21b42682d) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x13225c4a889) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x173ee02a0)) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1fa3b45e8ad))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x146685286)) (leaf 0x10f1bd)) (.fork (leaf 0xf21dc3a839) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c22844e891) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e238468851)) (.fork (leaf 0x15a2744888d) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x10315d) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1622b454891) (leaf 0x13683c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x134e6227c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x73))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023846f8d1)) (.fork (leaf 0x1422744d88d) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x158900)) (leaf 0x1da3446688d)) (.fork (leaf 0x3105209411021441004) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x17a2c45688d) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1576a754c)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e2a4538a3) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1b235c64899)) (.fork (leaf 0x13a2644a885) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1ea2d452835) (leaf 0x121e3c272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 35 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(inc h 55 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(inc h 37 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 47 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x12fe584ae)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1de1fc37867) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x181efc2a8)) (leaf 0x1d636c668cb)) (.fork (leaf 0x106181) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1d62b45582b) (leaf 0x106e0640a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14fe9828c)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1f23c4748a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x1aa34c62895)) (.fork (leaf 0x1a22444788d) (leaf 0xc6585308))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1762dc598a3) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x13be704de)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xea1942a835) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x17a1f41e81d) (leaf 0x1d638c51863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x19e32c6388f)) (.fork (leaf 0x15226444809) (leaf 0x11c888))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1101f7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x165ec4298)) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a453889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x123816))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x126e4648a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(prev h 36 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 59 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 45 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 30 [14, 62, 94] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 51 7 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x12d6534a4)) (leaf 0x1f23045c8a9)) (.fork (leaf 0x1de1c43786b) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x17aeee2a4)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1021f43c871) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x114a27)) (.fork (leaf 0x1762b4558a3) (leaf 0x104e02262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1458da)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1f21e434839) (leaf 0x1021c420831))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c62ac538a3) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1e22c454891) (leaf 0x13783e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x13866927e)) (leaf 0x1822f45d83d)) (.fork (leaf 0xfa1e43a855) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2bd)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x15226444887) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2b45288d) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x15eeb6294)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1fa1f43685d) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e2a453827) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c236464899)) (.fork (leaf 0x16a2744a885) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x124e42482)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(prev h 35 6 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 57 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 38 7 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(start h 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 49 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x13e8cc)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1e21c43786d) (leaf 0x5b036))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1762744d81b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x188f0a2ac)) (leaf 0x1a2334658c5)) (.fork (leaf 0x12622c41803) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1622b45582d) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x153ea028e)) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x10a17b) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2a452885) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1a626c4b893) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x11ee3646a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x141e7c284)) (leaf 0x1fa3045e89d)) (.fork (leaf 0xf21dc2b837) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1be27c4b88f) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c2344668c9)) (.fork (leaf 0x19626c4788b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2bc5588f) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x16ced229c)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1622a452829) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e25c49817) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1722dc5a899) (leaf 0x12964b276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 61 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 46 6 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 41 5 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 53 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x12c6514a0)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xda1942682d) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0x104139) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1422644a889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1776e72a2)) (leaf 0x1d232462889)) (.fork (leaf 0x1021fc3c871) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x148e8a288)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1f21e43a839) (leaf 0x820e418829))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c230450899) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1131d1)) (.fork (leaf 0x19a27446885) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1822c456831) (leaf 0x11762726c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13666527e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x7f07e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2744d88d) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2b5)) (leaf 0x1da3346284d)) (.fork (leaf 0x12e23c43883) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1da2c45682d) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15b6af55c)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2644a885) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x16e2cc53897) (leaf 0x13a844)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 35 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 43 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 38 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(start h 2 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 48 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x130e5a4b2)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x10c16f) (leaf 0x42004))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a26c4981b) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1857032aa)) (leaf 0x1d63346584b)) (.fork (leaf 0x11621441803) (leaf 0xb0559232))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1d62ec5582b) (leaf 0x108609264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1478de)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1f23a454869)) (.fork (leaf 0x16a2b4548a5) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1b235c69897)) (.fork (leaf 0x1a625c4a893) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea19431845) (leaf 0x110a1f)) (.fork (leaf 0x16e2cc51833) (leaf 0x11de34466)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x13f6774ec)) (leaf 0x1fa3045e8b5)) (.fork (leaf 0xfe1e43b857) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1d2394718a5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15623c4688b) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1181f7)) (.fork (leaf 0x1622bc5388f) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1696cb29a)) (leaf 0x1111c5)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15229c44829) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6989b)) (.fork (leaf 0x13225c43817) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x128649276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 36 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 40 7 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 52 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x13d8ca)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xfe1c43784f) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x3605009912c25044018) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x17e6f52a6)) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0x2022043e841) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1e23b474871)) (.fork (leaf 0x1d62ec568ab) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d69328a)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfe1f43d85b) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c62ac51883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba354698c5)) (.fork (leaf 0x15e2444780f) (leaf 0xc458123c))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x11ae2e26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13a66d280)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ea1e43a835) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ce39471863)) (.fork (leaf 0x17a2744a81d) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1922a444885) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2f45682d) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1626bd296)) (leaf 0x1ca354668c5)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1131a7) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23644c859)) (.fork (leaf 0x13225c49887) (leaf 0xd259d244))) (.fork (.fork (leaf 0x10c169) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ee2dc53897) (leaf 0x125e44486)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 58 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 44 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 50 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 5 (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x133e6027c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1e21c437831) (leaf 0xc3))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x18bf102ae)) (leaf 0x1ba334658c5)) (.fork (leaf 0x18a2944a885) (leaf 0x11a884))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23d45a875)) (.fork (leaf 0x17a2b45588d) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x148860)) (leaf 0x1822f4588a1)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13225449885) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ea2f45a895) (leaf 0x11fe3846e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1438d6)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c22844f899) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e2384688c9)) (.fork (leaf 0x15a2744688b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1622bc568a9) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1706d929e)) (leaf 0x1ce32463847)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1131ed)) (.fork (leaf 0x1622a444829) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x124818))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1f23045c8b7) (leaf 0x12a64d276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 62 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 92 [91, 96, 124] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x12be5049e)) (leaf 0x1f23045c8b5)) (.fork (leaf 0x1da1c43682d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1422644b889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x151872)) (leaf 0x1131c7)) (.fork (leaf 0x1021fc3e871) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1448d8)) (leaf 0x1171bd)) (.fork (leaf 0x1f21e43b839) (leaf 0x720d414825))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c22844e821) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1101d1)) (.fork (leaf 0x19a2b44888d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1622b454831) (leaf 0x11662526c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x13f84e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x7c078))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x2023846f8a1)) (.fork (leaf 0x17a2744d895) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x18ff1862e)) (leaf 0x1a23344684d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1141f5)) (.fork (leaf 0x1da2c45688d) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x157ea854e)) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1fa2043e86d) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15229c51887) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0xce595242))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x122e3e272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 35 3 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(pinD h 56 0 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 43 1 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 47 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1306594b0)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x108a0f) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a26c4988b) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1558fa)) (leaf 0x1b63346584b)) (.fork (leaf 0x10e21441803) (leaf 0x119802))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1e23a458871)) (.fork (leaf 0x1762ac5182b) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x150e9a28c)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe1ec3583b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1f23a4648a9)) (.fork (leaf 0x16a2b4528a3) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a22c44888f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xda19431845) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1762dc59833) (leaf 0x11d633270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13e6754e8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x105175) (leaf 0x9a11406805))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be33c6388f)) (.fork (leaf 0x11e23445883) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1141f7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14d8ea)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22e4548a7) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1be36c698cb)) (.fork (leaf 0x16e2644b887) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x13b8c6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 36 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(conC h 3 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 45 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 40 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x12de544a6)) (leaf 0x1f22e454899)) (.fork (leaf 0xe21bc3384f) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1538f6)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1021f438841) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1e23bc58871)) (.fork (leaf 0x15a2ac5182b) (leaf 0x105603404))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x14c69128a)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x820f41c835))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1c629c51883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b634c49853)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1101b1) (leaf 0x119e2c26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1408d0)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xf21d432835) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x400708de1b836068060)) (.fork (leaf 0x13a2544681d) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x63e)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x15226444885) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x105159) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2f45688d) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x14b8e6)) (leaf 0x19a32462845)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2a453827) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23846c899)) (.fork (leaf 0x1aa2d44a885) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x17e2dc4b837) (leaf 0x125643484)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 35 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 44 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(cycle h [26, 28, 30, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(finish h)⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x13365f27c)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021c437831) (leaf 0x60040))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c237c4f85f)) (.fork (leaf 0x17627c4d81b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x15787e)) (leaf 0x1a23346588d)) (.fork (leaf 0x14a25446885) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1546a128e)) (leaf 0x1822fc58841)) (.fork (leaf 0x1021f43d875) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2a452825) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a62cc4b893) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1ea2d459835) (leaf 0x11f63746c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x142e7e284)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c234466891)) (.fork (leaf 0x15a23445885) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e47a879)) (.fork (leaf 0x17e2bc5388f) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x14f8ee)) (leaf 0x1ae32463847)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1d22e4588a9) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3846e8db)) (.fork (leaf 0x16e25c43817) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1822e45b8a9) (leaf 0x129e4c276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 37 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 46 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 41 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x12ce524a2)) (leaf 0x1f22e45a839)) (.fork (leaf 0xfe1c43786b) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b22844c895) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1528f4)) (leaf 0x1d234464849)) (.fork (leaf 0x1021fc38841) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1762bc568ab) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x149e8c288)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1f22043c839) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c629c528a3) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b635469853)) (.fork (leaf 0x19a2b446885) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1e2304588a9) (leaf 0x11862926c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x13766727e)) (leaf 0x1822f45d89d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x400708de1b034050060)) (.fork (leaf 0x17a2844e895) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x2b9)) (leaf 0x1da3746684d)) (.fork (leaf 0x18e25c47887) (leaf 0x11b886))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x14a8e4)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x13225444885))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2a453887) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23646a899)) (.fork (leaf 0x13225442815) (leaf 0x122894))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x1fa3745e87d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x124641274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 35 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 43 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 38 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(start h 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x13165b4b4)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021c43786d) (leaf 0x4e01c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1b62744d88b) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1568fc)) (leaf 0x1d636c678cb)) (.fork (leaf 0x12621441803) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1622b45588d) (leaf 0x108e0a412))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x15369f28e)) (leaf 0x1171bf)) (.fork (leaf 0x10317b) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1131e9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a625449883) (leaf 0x120890))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x10f1b3) (leaf 0x11e635468)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1428d4)) (leaf 0x1fa3045e8ad)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1da394718c5)) (.fork (leaf 0x1be27c4d88f) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c2344678c9)) (.fork (leaf 0x19623c45883) (leaf 0xbc571238))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1de2c45788f) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x14e8ec)) (leaf 0x1151c5)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1622a452889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b634c6589b)) (.fork (leaf 0x16e2644b817) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x128e4a276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 36 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(pinD h 53 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x12f6574ac)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1548f8)) (leaf 0x1d633c668cb)) (.fork (leaf 0x20220438841) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1d62b45588b) (leaf 0x106605408))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1468dc)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1d2394648a9)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba35469895)) (.fork (leaf 0x19e2bc4780f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2d459833) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13b66f280)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfa1d42a835) (leaf 0x9211404805))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ca38c51863)) (.fork (leaf 0x1ba2744681d) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1be3446788f)) (.fork (leaf 0x1922a448889) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x14c8e8)) (leaf 0x1ca33462885)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xd216424847) (leaf 0x1fa3c47686d)) (.fork (leaf 0x15229c52889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13225c49817) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1ee2dc53837) (leaf 0x126645488)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(prev h 36 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 39 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13466127c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe21b428831) (leaf 0x6604c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x18c711620)) (leaf 0x1da344668c5)) (.fork (leaf 0x18a25442805) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x156ea654a)) (leaf 0x1822f458841)) (.fork (leaf 0xfa1ec3685d) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15a29442825) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b899)) (.fork (leaf 0x13a25449885) (leaf 0x121892))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1ea2f45a835) (leaf 0x120e3a272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x145683286)) (leaf 0x3783f05e8ba1682b04e03c)) (.fork (leaf 0x106a0b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1d239c718a7)) (.fork (leaf 0x1c22844e899) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c234464851)) (.fork (leaf 0x19a2b44688b) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x2023e474879)) (.fork (leaf 0x1e22c4578a9) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1508f0)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1181ed)) (.fork (leaf 0x1d22a444829) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x115197) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 37 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 62 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(prev h 47 5 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 42 5 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x12be50278)) (leaf 0x1822e45a899)) (.fork (leaf 0x1da1c43684d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b22644b895) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x173ee05be)) (leaf 0x1101c7)) (.fork (leaf 0x1021fc3e879) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x144858)) (leaf 0x1121bd)) (.fork (leaf 0x1f22043c877) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1c23045089d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x19a2744888d) (leaf 0xc057923a))) (.fork (.fork (leaf 0x10615d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1368bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x134e624c2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xf3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a26c4a88d) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x18ff182b0)) (leaf 0x1da3446684d)) (.fork (leaf 0x3105208c11021441004) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1111f5)) (.fork (leaf 0x17a2c45682d) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x157ea8290)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1fa2043e875) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23646b899)) (.fork (leaf 0x16a2744c895) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1ea2d44a835) (leaf 0x12263d272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 35 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(prev h 55 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 43 0 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(prev h 37 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(inc h 63 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 47 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13065927a)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c237c6d85f)) (.fork (leaf 0x13e2744d81b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15587a)) (leaf 0x1b63346588b)) (.fork (leaf 0x14621c42883) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x10c151) (leaf 0x1e23a468871)) (.fork (leaf 0x1762bc5582b) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x15069928c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1f61f43d83b) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15229451885) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea35469895)) (.fork (leaf 0x1622844888f) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x1388c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x13de744e6)) (leaf 0x1fa2f45d83d)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1be33c6588f)) (.fork (leaf 0x19226444809) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14d86a)) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1d22c4548a7) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba36c6989b)) (.fork (leaf 0x13e2644b817) (leaf 0x123896))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x13b846)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 36 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 45 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(prev h 40 4 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x12de54278)) (leaf 0x1f23045c899)) (.fork (leaf 0xfe1c437867) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x153876)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1021f43c841) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1e23bc768e9)) (.fork (leaf 0x15a2ac5188b) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x14be9028a)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1f21e42c839) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1d239c648a9)) (.fork (leaf 0x1c62cc538a3) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ae34c49853)) (.fork (leaf 0x15a2744680d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x1378be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x140850)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1e43a835) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2744a88d) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2bf)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1922a444887) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2944682d) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x14b866)) (leaf 0x19a32462885)) (.fork (leaf 0x1fa1f43683d) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ce2a453887) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c236464859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe21a424829) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x125643274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 35 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 44 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(start h 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x132e5e27c)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xe21bc34831) (leaf 0x5d03a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1b62744d81b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x188f0a612)) (leaf 0x1da344668cb)) (.fork (leaf 0x18a23444885) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x153ea053e)) (leaf 0x1822fc5e841)) (.fork (leaf 0x10c17b) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a625c49883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1ea2d459895) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14267d284)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ee1e43b837) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea394718a5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e2384688cd)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2bc5588f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x14f86e)) (leaf 0x19e32463847)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1d22a452889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x12964b494)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 37 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 61 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 46 6 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12ce52278)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1b42682d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1722844c895) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x152874)) (leaf 0x1d234464889)) (.fork (leaf 0x1021fc3c841) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x14968b288)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1f22043c869) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1822844c821) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0x13a2344280d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1822c454891) (leaf 0x117e2826c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x136e6627e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1422744a88d) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x2b7)) (leaf 0x19a3144684d)) (.fork (leaf 0x14e25c47887) (leaf 0x11b806))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x14a864)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2644a885) (leaf 0x122814))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x13a8c4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 35 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 43 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 38 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(start h 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x13165b27a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21bc36869) (leaf 0x4c018))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1762744d88b) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x15687c)) (leaf 0x19a32c4584b)) (.fork (leaf 0x14624c42883) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x152e9e28e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x18220420821) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x15a2a452885) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a626c4a893) (leaf 0x120810))) (.fork (.fork (leaf 0xea19431825) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x142854)) (leaf 0x1822f45689d)) (.fork (leaf 0xfe1e43b837) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c2344678cd)) (.fork (leaf 0x19623c4688b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e2c45788f) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14e86c)) (leaf 0x1131c5)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x1fa3745e89d))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1d22a453829) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f636c698cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x128649490)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 36 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 46 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 53 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c03803) (leaf 0x12f65727a)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfe1c43782f) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1151dd)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x154878)) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021e438841) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762b45582b) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x14685c)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c62cc51883) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15e23c4380f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16e2d459893) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13ae6e280)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1d432835) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d639471863)) (.fork (leaf 0x1ba2744a81d) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1a233c6588f)) (.fork (leaf 0x15226448889) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x14c868)) (leaf 0x1aa33462885)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xb214424847) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1622a4538a5) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f236464899)) (.fork (leaf 0x16e2644b893) (leaf 0xd259d338))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16e29c4b837) (leaf 0x126645274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 17, 65] (by decide)),(inc h 36 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 39 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x133e604be)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe21b434831) (leaf 0x64048))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023846f8dd)) (.fork (leaf 0x17626c4581b) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x18c7112ae)) (leaf 0x1ba3346588d)) (.fork (leaf 0x14a25442805) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x156ea6290)) (leaf 0x2023045e8b1)) (.fork (leaf 0x1fa1f43d875) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ca2b452885) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23846c8d7)) (.fork (leaf 0x16a2644a893) (leaf 0x121812))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x2023f47687d)) (.fork (leaf 0x17a2d44a835) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x144e82286)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1822844e899) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c234464891)) (.fork (leaf 0x19a2744688b) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1f23d474879)) (.fork (leaf 0x1822c4578a9) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1706d95b0)) (leaf 0x19231c43847)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x10914b) (leaf 0x1161ed)) (.fork (leaf 0x1d22c454829) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x110197) (leaf 0x124898))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1722dc54899) (leaf 0x12a64d498)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 37 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 62 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 66 [74, 82, 2] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 47 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 42 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 54 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 92 [91, 84, 76] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x12c651278)) (leaf 0x1722d454899)) (.fork (leaf 0xfa1b43282d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1c23746689d)) (.fork (leaf 0x1b22644b889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x176ee62a2)) (leaf 0x1a232462849)) (.fork (leaf 0x1021fc3e841) (leaf 0x1fa3d45e8b5))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x148689288)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1f21e43a869) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844c891) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1121d1)) (.fork (leaf 0x15a27446885) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1e2304588ad) (leaf 0x116e2626c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x13f8ce)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x7e07c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ba2744d895) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2b3)) (leaf 0x1da3346288d)) (.fork (leaf 0x12e23c44887) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1161f5)) (.fork (leaf 0x1622b44682d) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x15aeae55a)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfa1d43685d) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15229c51827) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13a2644a815) (leaf 0xced96242))) (.fork (.fork (leaf 0xf21c434865) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x17e2dc59897) (leaf 0x12363f272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 35 4 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 56 6 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 43 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(start h 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 48 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x130e5a27a)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x10a16f) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1762744d893) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x184f022aa)) (leaf 0x1d63346588b)) (.fork (leaf 0x14622c42883) (leaf 0x119882))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1e234458871)) (.fork (leaf 0x1762ac4582b) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x14785e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1f23a464869)) (.fork (leaf 0x15a29451885) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be3646b8d3)) (.fork (leaf 0x340580a012223044010) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xda19431825) (leaf 0x10f1fb)) (.fork (leaf 0x16e2cc51893) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13ee764ea)) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe1e43b867) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1d2394718c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1de37c6788f)) (.fork (leaf 0x13623c4688b) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1161f7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x168eca29a)) (leaf 0x10f1c5)) (.fork (leaf 0xfe1ec3785f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1da3945686d)) (.fork (leaf 0x1d22a453889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae2644b887) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x127e48276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 36 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 60 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 40 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 52 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x13d84a)) (leaf 0x1722a44c839)) (.fork (leaf 0x1de1c437867) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x17def42a6)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x2022043e871) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762b45588b) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x14ce9228a)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf21d41c835))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c62cc558a3) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x11718d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x11a62d26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x139e6c280)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21d42a835) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1ba2f44e895) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19226444885) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f23dc5b877)) (.fork (leaf 0x17a2b44682d) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x161ebc296)) (leaf 0x19231442845)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f23846c859)) (.fork (leaf 0x13e2644b893) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x125e44274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 58 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 44 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 39 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 50 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x13365f4bc)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21bc28831) (leaf 0x43))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x116a2b)) (.fork (leaf 0x17626c4981b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1578fe)) (leaf 0x1a23346584d)) (.fork (leaf 0x12a23442805) (leaf 0x11a804))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1546a1540)) (leaf 0x2023045f841)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ca2a452885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13a2644a893) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x143856)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f89d) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c234466851)) (.fork (leaf 0x19a23445885) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1f23d4748d9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x16fed829e)) (leaf 0x1ce32463887)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1121ed)) (.fork (leaf 0x1d22c454889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1822e45b899) (leaf 0x129e4c496)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 66 [70, 74, 2] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 46 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x12d653278)) (leaf 0x1822e454899)) (.fork (leaf 0xe21bc3584f) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22644a889) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x17a6ed2a4)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x2022043f871) (leaf 0x1fa3ec5e8bb))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x14585a)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xf21a42c839) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c62ac528a3) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1aa34c49853)) (.fork (leaf 0x15a2344280d) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1822c454831) (leaf 0x118e2a26c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x137e6827e)) (leaf 0x1fa3045e8bb)) (.fork (leaf 0xfa1e43a865) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1422744a81d) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2bb)) (leaf 0x1da3344684d)) (.fork (leaf 0x13222443885) (leaf 0xb7567236))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fe3e47b877)) (.fork (leaf 0x17a2b45282d) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x15e6b5294)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b42e83d) (leaf 0x15229444885))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xd0599244))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x17e2dc53897) (leaf 0x124e42274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 35 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 57 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 38 6 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(start h 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 49 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 62 [54, 46, 30] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x13e84c)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21bc36831) (leaf 0x5602c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c237c6785f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1887092ac)) (leaf 0x1d636c6588b)) (.fork (leaf 0x14621441803) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15369f53c)) (leaf 0x118a2f)) (.fork (leaf 0x104a07) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15a2a452825) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be35c69897)) (.fork (leaf 0x1a62cc4a893) (leaf 0xc958b240))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x17a2d459895) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x14167b284)) (leaf 0x1822f45683d)) (.fork (leaf 0xf21dc33837) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1da394718a5)) (.fork (leaf 0x17e27c4b88f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e2384688cf)) (.fork (leaf 0x15626c4788b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x16c6d129c)) (leaf 0x1181c5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1da3345686d)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ae2644b817) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x128e4a492)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 46 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 41 4 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 53 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12fe5827a)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1de1fc3786b) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3846f8db)) (.fork (leaf 0x17627c4e89b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1816fb2a8)) (leaf 0x19e3346584b)) (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1e23b458871)) (.fork (leaf 0x15a2ac4582b) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14f69728c)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23c4748c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea354698c5)) (.fork (leaf 0x12223c46889) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762d459833) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13be70280)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ea1f43a835) (leaf 0x11221404805))) (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0x1d639c71863)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1de3446788f)) (.fork (leaf 0x1922a44c889) (leaf 0x11c808))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1656c3298)) (leaf 0x19a31442845)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1422744c895))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a4538a5) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ba36c698cb)) (.fork (leaf 0x16e27c4c897) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x126e46274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 59 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 45 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 39 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 30 [22, 62, 94] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 51 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x1346614c0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1e21c436831) (leaf 0x70060))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1422744d895) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x158880)) (leaf 0x1a23346288d)) (.fork (leaf 0x3105209411822042804) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x17a2c4568a5) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1576a7290)) (leaf 0x1822c450841)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x1021e438869))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ca2d452885) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16a2744a893) (leaf 0xccd92242))) (.fork (.fork (leaf 0xf21c434867) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1ea2d452895) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x145e84286)) (leaf 0x3783005e8ba1682b04e03c)) (.fork (leaf 0xf21dc3a869) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1422744c821) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e238468891)) (.fork (leaf 0x19a24446885) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1822c4568a9) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1736df2a0)) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1422644b895) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1f22e45b899) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(prev h 37 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(inc h 47 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 42 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 78, 30] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(inc h 55 6 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x381c0bdcdf102f737cc0bdcde302f737540bdcdcd02f717fc61540c182e6030600880c1823603060b580c1825203060b680c182e2030673080c19bf2030673180c19c9603060be80c19c6e030670e80c182f603066c880c19b460306060817f9b6605fe6e18dd682fb39440bece4f02fb38940becc811c4d030608d80c182d6030609480c182e2030672880c19c9e030670e80c19c3e030670580c19c1a030670280c19bde03060bd80c19b2203066d180c19b6603066e180c19ba603066e580c19b9a0306060817d8c7e30b20bdce0d02f7382c0bdce5102f7393c0bdcd8902f7362c0bdc0c302f71904616401182e600460088e4c82e738fc0b9c13b1c810046008817382da05ce00981739c7605ce71e81739c4a05ce713817382e605ee6ea817b9be605ee0bb817b9c3a05e6705817998fa38320bbcdf91c0d05ce71381739c4a05ce6e5817398ee3732009c16d0027004c6ed416d82da05ce0b88dc482db05b40b9c1291b6905b60b5816d82da3692008c11b002105ae08d816b82d6364a08dc11b02e704946bf411b823605ce00f817382ca05ce6b481739ad605ce6af81739ac205ce6a881739a7a05ce69b817398be34e2008c01102e705ac0b9c16d02e7004c0b9c17102e704a40b9ce2302e737e40b9ce0702e738840b9ce0d02e7382c0b9cd9302e736940b9cdb502e737140b9cddb02e737cc0b9cdd502e7375c0b9cdcb02e737340b9cdc302e736cc0b9cda302e736440b9cd8902e7362c0b9c0c902e7190c6164013802605ce0b88dc68027004c0b9c1291b6d004e0b680138026369a0b6c16b02db05dc6cb416b82d605b60928d8082d7046c0b5c1731add046e00f811b82da354a00fcd4b003f046c6a640118022007e6fc8e088023007c008c1770023004c008c171002304a4008c125002305b4008cdf5002337dc008cde10023378c008c16b00233604008cd970023369c008cdb70023371c008cdd90023376c008cdcd00233714008cdb500233694008cd93002335fc008c01102f3354c0bccd6902f335840bcc601185500466a58011802235320b5c17302d705b40b5cd6d02d735bc0b5cd6102d7354c0b5c05b1a99007e0b5801f82e2007e094801f8026007e0bb801f824a007e0b9801f82da007e0b2801f9bba007e6ef801f9b96007e6e3801f9b6e007e6d3801f9b2a007e6cb801f9b12007e6c0801f9ada007e6b7801f9abe007e6aa801f803e05e669b8d3c82ef04940bbc1791b0504966bb8125824a35e20b5c17102d705ac6e441719b7605c60018dbc82d704a40b5c16b1b7104a66d58129825236b20b5c01302d705ac6d4401382fa004e0bc80139b32004e6cd80139b12004e6c180139aee004e0098d7882d705ac0b8c17d1b3905ae0b8816b82d6361a0b8c17702e305c46ba417782f605de0bb8d5c82f705fc0bdc17b1a9105fe8a9817fa2a234d20bec16b02fb05e46c2416b82e205ae0b58d7282e305dc0b8c1711ab505de0bd817782ee351a0bdd15102f7453c699417982d605e60b98d7082d705c40b5c16b1ab105c60bb817182e235120bbd14f02ef4534698417382d605ce0b68d5682d705c40b5c16b1a8505c68a68171a29634ba0b6c16b02db05946a0416ba29605ae8a48d2c82cb45240b2d1471a55057e0af910882c7441c0afcc412209002e0058fc682bb002c7e2415b80163f0a0acc00b1f81055e0058fbe82973ef4005cc371f750026004800b997a002a0a2c009028b32ec00540078012001e65c800a800b0014003ccb5000d050e00281439966001a0a0c005028332c4003413f801204fe641800a80070014001cc75000d0006000800398e6000a09ec001027b31c4001413b800204ee637800282530004094cc6d00050496000812598d2000a08dc0010237319c00141199886046661c8c54822f310408bcc3718a5045661c811598863142089cc37022731046274111957e002a087cabd0015043655c800a82172adc0054109956a002a083cab100150416557800a82072a1400541019502002a07fca7b001503de539800a81eb29b400540f394d6002a078ca63001503be00580ef94be0022076c00b01db296400440eb93de001a073c9e9000d035e4f3800681ab279400340d393c6001a068c9dd000d033e4da8006819b26bc00340cb935a001a063c9ab000d03164d48006817f269c00340bd9346001a05dc99f000d02e64ce8006816f266c00340b59332001a059c0070167265400240ab800e02ae4c880048147001c051c98d0009027e003809f9316001204ec9670005026e4b180028133257c001408b92ba000a044c7690005021e34d800a810b1a6400540838d2e002a040c693001501fe348800a80fb19c4001407b8b6a001a03cc5b1000d01de2d7800680db16b400340678b56001a032c5a9000d018e2d1800280c315c4001405f8ade000a02dc547000501661f1800880af0f740044055876e0022029c3b5001101461d88008809f0eb4004404d87560022025c3a10011012600480498732002a023c009008f0e5c0054045801201161ca800a80870024021c391001501061ac8004807f0cf40024035865e0012019c313000100c61878000805f0454004402982260022013c111001100860858008803b041c004401b810e001200cc04f000100560258000802701240004011806a0002007c0310001) (ReplayFast.packedGroup 6 0xc5e06f8c2c862b10040c2431384d20c4e131831384d60c4e624831398660c4e5c88bf685cf0b9c61d4311985a0c46333831199b619aa187cb09061f2c2c08c430d8c3e0c363158c4c84e71b0c13943078af20c1e2c08c4c860b25e4182c97d08810c0618d844085ff068417fc3fd05ff145422042fd987e0bf64b582fd944a294a13acc3104eb09d43f442fb988a0bee59782fb98222dfa17cc25105f3068417cc3fd03090bde62282f79806064a0c5cc45031730140c542f58d920bd63bc870685e70b3c22542f198760bc646982f18ab20bc655282f192e2243a149ca1305250b8e171907c828b051486b42ef85c641fa176c2e321010bae0a290d885d330b4174c9f705cb18bc33242e3a0ee0b8e0a19078828b434c0a2c14521a90b8613282e184d2067213cc71904f10b7e13482df98620b7e13482df84ca0b7e13882df98660b7e3cb87e6853f0a7c84a42dd853e425a16dc29f21310b6687982d9883a43d216ac007075d0b4661682d18c660b464fd8664859f104c167c40d022d0b364208c32838f11f40e342cb985a0b2e33e82cb94121992164caa505932aa4164cc3b05930c6c161c2ed18750b0661f82c18d060b0660f82c1940e0aae4b88a4a833b30cc0cecc31033b1e940ce42a993ea0aa65008114853f423c14fc00521210a662aa82998d461c220a6c72502990a5e5c28c44852b0fec181429395d22f3a148ca2b02290a2e4fd828b941e0452142cb2d050b28344d2427b97ea312213cc711023109860348c28848b3014122c9d517090826132820984c60826122820984c2082212fc9bb04bd098661f8261989209865fe8261965e09866188261969a0986130827995362e2a130c9d518550826122820984ce0826131820984ca08261468209989208265fe8209965e08266188209969a082613c820985120826104826199820986550826184f609865c6826197ee098608282619612098622482618886098661f8261995a098661e8261940a09861fe8bd884133124104cc3104132d34104c20904c32ff4130cb2f04c32e2c130c28504c30464130cb8d04c32fdc130caff04c30414130cb0904c330fc130c9cf04c30984145cc3b05170f34145c44907f90a16624828597fa0a16597828598620a165a6828597160a163678285850a0a2e3f4828b8f360a2e61f825f9892097e5fe825f938e097a143caeb050f100c61e428598920a166188285818a0a1605f82858fc60a160808bf081fb03f4142c67f18590a0e2248283995a110a140c0cd0503019408a427f819a045213cc28d04f3312413ccbfd04f32cbc13ccc3104f32d3413ccb8504f32e1c13cc27904ff068413fcc4904ff2ff413fcc3104ff2d3413fcbf704ff2cbc13fcaa104ff2aa413fc27b04ff041413fcb0904ff112413fcc3f04ff09841fe427d943e045213ccc3104f32d3413ccb2f04f32ff413ccb8504f32e3c13cc279185509ee104827b9522046213ccc3104f3273413cc9c304f3045413cc79b04f3176c3f34275841209ce367811884c33124130cbd904c328e45fa425f822a097e50f8257971e2fd2123ca91048f2a6c08c42458fe609161318c3084871c4c121c71d0231090661f8241943e09064fb8a50847f25f461f422f96ae08be5a7822f986208be23d8c4884470df4111c3770447292c111c971187908865268c3e843f1ab410fc69f023104ce0998184843b127410ecba11891086e0c68151829205460a88116842f30b410bca0b042f281410bc0e3042701cc61e4211985608462ed82118b76185a107c4fd18910536394814d829a083e08c820f828a045a106c5c90c21082e27d8c48841330c4104c6c304131e643f44207983630fa102d14522a9080e8a191548003000482842018002413a0fdc001209907de000904a827b04f477d41f5827a3be20f9c13d1ded07be09e8ef483db04f477941eb827a3bc2008c0111d0903060608e7083cf030473741e5818239b20efc0c11cd5075e0608e6882e705cc72541d582e639220e9c1731c8d073e0b98e44839705cc7214013802638e20e2c0131c6d05b60b68e1a838705b470c416b82d637b20e0c16b1bd505fe0bf8dd0837f05fc6e7417182e237020dec1711b7d04a60948db0837704a46d7411b8236368203ac0751b1d06e603a8d8c824b04946be41af824a35ea00fc01f1aa106ae00f8d4e82cb059469f41a782ca34f20d2d1471a51067e61c88e4833b31040e14199987e06665258199949a066605c81999a360452016c02d1851065e36081978d9604620cacc45032b202c0cacb2f16fd064e62281938ffe062e5a68b80830707fc0c1c201030730ac0c1cc45030727540c1caa116fd05ee208817b882e045a000d04500030004823413d9dda04f609e8eee82ef3c340bbc1b71e1d004e0b680139c3e004e009817682db05ac0b6c16d02f5004e0b68013802637ca0b5c17f02d705ac6e9416d82d605b60b68dd682ff372c0bfcdcd0127024c0bfcc2d02ff171c6154093812605fe614817f8b9a30aa0bdcdef02f737e4702416b82d605ee0b88dc282d705ac0bdc1291b6505ae08d816b82d6368a08dc0750237046c6c840759b1201d66c5807180ea01c661680718b1601c6614807080230304008c0111ce5030673280c1827e399a008c0110183004c060c16d01833984060ce51018337e4060c0c102f7)) (q (ReplayFast.packedGroup 6 0x30b2185c30b187903860708c2c88f7292c61f41558c2e30aa015c02b1851008e0118c28829b05540a64479834211e61fc8184836306c423cc7a5186101fe619807f80fe11e6040884288ef092423bc12b030911d618d8c3a88e7254461e421d866e087610e8c3288e33044238cb2f179d11be0a089a48667098c199c269066730cc199cb91189108be1178332803f007c6b243c5878a3c02236c3c51e0511ae1e28f0487870f0c7ae446987863d7a233c3c31eb50efe1df8f8688cb0efc7c44463877e3e121dec3bd1f2d117e1de8f9888bb0ef47ca43bb877641c21bdc37b2141001e00390ce87730ee486f43b7876e439a1d3c3a7221d0e861d0911687670ecc8934457878a3c1a22ac3c51e1111461e18f60889f0f0c7b1444d87863d9221fc3bf1f1510f61df8f8c88770efc7c74439877a3e6a21bc3bd1f3910d61dd907288670eec83a443186f6428a215c37b214910a600390d0884f0ee48704423876e43a2210c3c51e15107e1de8f9e88370ecc894401380263a0a20bc3a7222110561d091188023004474f422f88da08be1178c4488233114208c9d508231ffc5c2440f95ba103e56c840f84260612203c527080f148c626425b88be096e2298b7e81d330b4074c25b01d321b4074c84f01d30e54074cc3301d304ac074c06901d307a4074c21501d1100e35884038d52100e614840380d204ca1ffcc3f07ff274461543f393a630fa130c6b504c31ac4130c26105f10fc655083f18f1a1bfa1f4c9fd06c90f9e2aa8c2887cb156c1f2c55118990f8e5a68c4887c309cc1f0c11907c31a8c3814101820204621efcaa107bf2aa422043dd82420ec2133c26304cf099c1eecc4907bb30c41eecb4d17e90f6e03b82cc87b330c41ecc7a307b3176c1ecc7fb0fcd0f5e3fd832487ab189c1eac62f02290f460958c28879f1504614426b84d60f3e4548c30879730c41e5c119079709cc1e5c7a70fd1071661581c58c2a071630981c58126071607e81c599be0c5a0d3cc2b034f19f40d3c7fb034f18440d3c35102fb17141b2417392ee05ce4b982fe82cb30ac0b2c61102cb186c0b2c9c302cb27340b2c079022902c60588112824b30ec092c12b024b30a4092c559024b2a9448840c184e61fa203acdf91c05004600880138182004e009807582d601d60bf807582e201d60948075823601d603a8125824a059600f81659aca05966b081659abe05962b08c2a8027004c0b2c16d02cb37e470140138026059672f816583aa059672e816582fa38ca00fc01f02cb05940b9c1a502e7349c0b9cd2502e7069c0b9cd3702e7316c69c401382e6004e00981c58386071670681c59c1607160e283cb9c4a0f2e63e8e26878b3bf41e2c1a31dfd0f0e61583c3902e3d621dfc3bf078730cc1e1cf810787218c7c143bf9f020efe11c8f82877b0ef41dfcc33077f3e4c1dfc2671f210ef61de83bf98920efe7c983bf91463e421decf93077b09c47c843bba0d60eee0a0906c86f70dec1ddcc3d077730fc1ddca0521390dee1dd837b985a0dee84e837b86f6426a1ddd09d0777285c84d4007a196001e00390cc877343741dcc38721b50ede87183b7801243921d9d123076744941d9c3b3076b2e6c61943b3a24a0ece19b9122874f442c1d3c3a7076731141d9c45922190e9e88583a7a21a2cc21d0d113074344541d0c3a106670ccc62443a187420e9e1d38c44876306cc0f443af8b7204521a6c2cf041d012e220804b831a012e222804b80960d3608e834c875b08bc1d6cb4d04150eae7e483ab91aa3f2a1d4c7e718610e9e88983a788da44521d2c11f074b04c416743a3a26e44ea1d0d113074308bc88a439f98920e7e191839f86fa0e7e45482ac873b284c5e9422b845630ca1cdc61518550e66618839981260e662ff839983d20e663f383998f4a0e660db8c32872f06841cbc3fd03190df61be8c48872b04ac1cac069031d0e4e6f083938bda378a1c8ce75072304bc73b438f888a0e3e0288440871b3a1c1c6c6d11d110e2e3668c4c86970d2c0c6438787a20e1e1ea8387988a0e1e5538c3a870707fc62243818a7e30a21bfc09306ff02441bfcc2b06ff30a41bfc5e506ff153c30a437d969a0da21bcc1ff06f32a84622436f975222021b6c12500e90dae2f28c4c86bf30b41afc06906bd0da65fb8c48850b236c14243679f920d9e46f8fca86b30d641aa43658bb60d962f58114830f061c1b2cc8d031d0d8e038836380e60d521b0c06b06bf024418b435d97f231221adcb4b052d0d6661e835999a625621abcc4906af2fcc1abcd0b17f10d564aa8c3c86a72fcc62443518c2630aa1a6c051022d0d2e631818886932aa41a4caa108910d1e61883478fd20d1e67187e0868b157c1a2caa50dfd02b605280ad815a044a1a1cc45068727541a1c22f17090d0648e8341924e313206fc07301bd0cfe61f833f949e0cfe05f8a4a86670ccc19fcb5d18610cf6616833d80d60382181c3031879085e5048216867719ac616433998560ce62af833993b6184219bcb93066f12a46244335970e3112199c22f066711cc622433181d230b2197c61b18550cb63448c3e86572dfc6224229845230ca194c37d06530ddc194cc3f0653292c194c97318790c9e0958327825e0c9e61483258aaa1bfa191cc490647301c191cb4d064722545fb432180d20be218cc2b30605) (q (ReplayFast.packedGroup 6 0x20425943cf98520f3e1e7848399a6120a266cb4d075113261b284c996aa0ea2231c07108c5131619584c58962131659684c596aa04521d7c5cb075d130e87a84c3861e43ca07fc32b01ff03fc14b446d95d22f6a1f8c55507e111ae4e68114802b0aec16a400d802a00360068c4a88d330cc234c14d0959119e80c8467924a405a232cff708cb3fcc232c43b08cb403c232d00b08cb409c232d02308cb10e4232c43708cb4174232d05b08cb117c232c44f08cb42fc21f44638ea60612212c221084b032c0cc43c384720f0e43a8188869f0d3c1e1c9d718890c1618283bf863e30ea1decc2b077b1fec1dec55f06a10e8635b83d686f7400c810436da006406a177cfcf1fd104a60948fee83973f3c7f7414b8396052a0dfcf2b037d06ae0d58f1283af3a9475f41af9d4a3b120bfce7b1d19046e08d817e82e305c40bf4157884a04a6094815782ae06be0eb81af878606be1df81af877a06be0d781df8742077e1bd81df86da077e0ef82ee81d321c407441df8236077a228c23910fd073e4ea8c3e823705ac0e7401f803e046a0e0c01f038101d600f807485db007c1764433803e1142212c01f086504a600f812882af007c0ab41d7803e075a1e1c01f07850efe00f83be877b007c1de41af803e06ba1d0c01f07410dee00f837a86db007c1b642ef803e0bba0efc01f03bd073e00f81ce82d7007c0b5416d9752239a0b4c42502d101d603a816c85db01d4176445180ea38520e0c1c108a1046e08d8e1088a3046c70b416b823605aa20dc41b2261057e87c815e828b0514878443f887e43c216dc2db08a1117e16d90b4887b10f485a4001a05a000221dd02b087511767fd901288473fec80a400b80163f7a0f9c42303e510c621184308843108421844579e4a3cea22acf231e7504f6768813c87773b441dd401180223ada0eac0111d6905b60b681d48387070c0ea42ed82da0bb208dc11b1bfd113689a913a834b34dc0d242dd9a6e0b72003c00721dd0a7e14f844c88a30a7c85b444f853e42c20fac1f5215911360fa90b28237046c6f34075823601d220dd12108350ece88f83b282bf44040af4163a1fe058a0a2d0c5028910fe861814485b7418416d443da0be0b6a000d043000110ee8208000840340fc1004439a07a08020fdd03b03f510de81c81fa83ef40dc0fb4435a06a07da219c4331fd504a60948fd0886704a47e6400b9f6e002a0aecfb302b9056e7d7815a82b33eac0ac41578866055a0a5cfa702ad04a6094814a886704a47d441f39efe07ca218cf7d03e507be7bd81ee88573de40f741ed9eee07b2214cf7503d907ae7b981ea884f3dc40f541d7884e075a0e5cf6d03ad04a609481ca884f04a47b744239eae1132210cf550899107e7a9844e882f3d4422744159e9a11421e2cf4908d10f0e1e283c2837f3d141e14129825206fa1e2cf47025304a479443bf9e5a04a60948f10877b04a478a413d9dd204f21ddceeb027906f677381bc87733b940de41bb9dc606ea1dbcee1037506e676f81b8874f3b740dc41af874e06ba0d5ced9035d04a609481aa874f3b6c094c1291d790e86760812982523a8a1bdcea7025304a4745436d9d1e04a60948e7885df04a473e41e79cb6079a0f2ce5903c9077e17781de82ff39540ef4129825205fa177c1291cad075671a81d485db38cc0ea41d39c62074a175ce2f03a5073e17581ce82e338ac0e74129825205c2175ce2d025304a4707416b8252384a03ac16b00e907060e08074825337f4094c1291bc9007e00f836c840744fc10142e3a282080a0d2cd2503490b7669381a482bf057c20a416382c60e820afc15f082d058e0b183a6828b05142114007800e0eda0a2c145084d001e00383b8828b0b741754007800e051216ed0c90851001e863800685b70b6c215429f853e10c20fac1f506f50b6e17682da853f0b8c16e41f583ea0a7a176c2ed21190b8e171908a83eb07d484442ed877a0bb2171c3bb05dd07d60fa82e2877b41a421943bba0ce10d20fad0650775052e7d2814a83e710ec20f41ef887a10da0f6c43f087107ae232845e83af0efc1de41cb88ba072e7b58462837f3d0c233413d827a10820dec1f508a906ee0f98456837307bc23541af83da11b20d5c3c503573b5c0f5417f9ca6075a0b8ce290395046e08d817e825304a40df411b823605c2094c1ab0379046e08d8128835706ec0d5cd9f035706e40d5cd63035d06960d581a5834a34ea1dac3370769081689e8205840a130e89c84c3a26e130e89a84c38406130e8a084c3999644fa11cc239098730cc431440f902e30aa1ccc60b073103a643480e884c31aa4130426784ca099a193cadb081d0a160918326828305041424245848a3112116c22d1865089e1138c3289832114619413b827619d225ec83b186512ee41e8c32897320fc6194309861230f225bcbf1189112d63338c2c804b009461444b38fc630c2258cb81188912be5c48c44895b210c61944ab8fd630c2254c7e91861129e3f28c30894b198c61644a3949e30fa250ca55187d127e5288c3e893b00144f8449980122b0a24bc13f0d39125627c8c48844b0894619449389ea3122248c4ff1891123e4ac8c3c891b2e0c622448b8cca30b2244c661185912163348c2c8907151461444818a8630a2071c0e3185911fe3088c2a88fb186461540e581ca) (ReplayFast.packedGroup 6 0x1a1c03ace2700eb01d4059cc3d016701cc059c31b01670614059c447016704b4059c17b01670d74059ca1f0167289c059c3af01670d941cd40759daa01d61c88075802601d60ea8075986201d61c680759d3201d67588075827a01d614380758a9201d661480758aaa01d66b08075872601d60e0807580ea02ce0f380b39d0202ce74a80b39d5a02ce76680b3877202ce22b80b3954a02ce7ff80b3987602ce1c380b39e7e02ce61f80b393aa02ce84280b3a1d602ce62480b38a8a02ce85c80b3a1fa02ce12580b3959602ce1b380b38b3e02ce12380b384e602ce09f80b38d4602ce29780b382d602ce0e980b383ca02ce73f80b39d2202ce75480b39d9202ce1db80b39e4202ce79b80b3882e02ce0f980b3801602ce059811b9142046e453811b914a046e619811b9ed2046e26a811b82ee046e0a9811b8856046e08d81eb9e3607ae76181eb82ba07ae0bf81eb9e6607ae1d381eb9fb607ae0eb81eb882a07ae78b81eb88ba07ae0d581eb885207ae79781eb837e07ae0ad81eb878a07ae0a581eb83d60af67eb82bd82b20af67fb82bd9fa60af680782bd9fe60af60e582bda0160af680382bda0520af681282bd80020af610082bda0ba0af622f82bd82ae0af61bd82bd83f60af682d82bd889e0af685f82bd828a0af60af82bda1ea0af687982bd89be0af658682bd825a0af623c82bd85aa0af615e852b880e14ae038848086a711fc1a9c58b06a102ce1c380b3989202ce61880b3969a02ce40a80b3896602ce2f580b3985202ce2aa80b3987e02ce4ea80b3850e02ce62480b3959602ce12380b38d4602ce29580b381660d4e0518353943e0d4e275835389420d4e1a9854d8cf21536343854d92d615364bb854d927a15364a0854c8a5730a4295c3af0a570504295c3cf0a5714ac08a459fa0aa167e4bb90528b3b04fc167456d986615b613c84ac873f048c193407f95c601fe566807f80fe15b2135c377187901fe079807f959a01fa083c105020f041c1cf40f384e209aa078c0f101e5166e139859b8f4212a22cac3870b2916663fe818a8b2f0ddc06f459587be0c1661f8305860a11ea2c9cc450b271ff42c7cb530961162e032858b817a0b9a2c2c12d0b070474167457f87de045a0cbcae3032f2b340cbc1970aff0c1c2bfc6c50aff1b4c29a457d891215f6033848a878f0e3c1e3c445078f0f1c02c456f80de11da029c44100a7110c029c3f900a70fbc02942758ade09d22bdca9b0af515ce18d857388021102180c3cd06010cce87a833382f643ca03fc33300ff098c03f44dd987e137685c857282f713740bd457b8ffa15ee5a6857b96562e2a2bbc3cf187915d67f28575994e3f8a163cfc9058f0b1c7e543139e1a0c4e0d88f0e8207429c081d0a902030e24080c385022501fe080807f80fe040e1898103820604622b9c54508c9053e80c814f9956405a02ec14f00bb01740c445719f9215c646b8fca85a73f94169c2d31fc515be3f78c308adb09cc618452f85ba14be29781a48ad71c142b5ccf30dfd0146028805980b2045a072c33101cb31ac07245698e1215a667b87028acf152c2b3ca050acf28242b3c0df187914865cb8521971a1482080c07f0201159606a85659446159680c8565a14e11922b1c8a10ac72d34254455d8d4604622abcbcf0aaf343c5ec45539e363cca2a6c4470a9b12042a6cb0f080d152e5058c3e8a33312428ccb8d0a31152603484768a6f14dc622454782860452257c32b095f342425743d387a60c022a2d0a70a8b28cc854452d8f4e14b22a1c21f0e0d1506618854184e6150662285418952150625985418f4615063d08541822a150608c8541818a14fe54884b08a7b1e84256453b84fa09ea29bc2970a6f33e42574475954a11d623a83de8a6b2b3429acae3023114c6139853196a612a2135c26b189114b62958496879731141e5cc49079730c41e5cb4d07970a5c1e5c3350797097c1e5ca3f07972a441e5ca9b079709ec1e5cb8d079509fe073827e8a53284c61e4527987e149e4b88527939e11ea291c9fd0a472844291452580e60612291cc2d0a470454291c3d50a4716f419d4521989214861328c328a3f2f7424f451d8c66147631481148a3304141be45178e0e145e66787008a2730cc289c1b30a2705241154511958a144656982728a17100461e45098966142603d84a8856b3f2415ac2b51f95054e75d815382a63ae2281c1a10a0714341564501856614060378022875301dc1d444ff81ce04521c5c6c907150ea603283a889fb0e1c27ec30507bd13ee61884fb86ca13ee08a84fb8f4612aa191c2cf064705ec19144f985620b5227bc72909ef1c9408c40f381e60caa27ac32909e3275461f44db987a136e18d84da89df0f04277c31b088d13b646d846e89d730fc275c27d09a1139e61684e78b0e13962e0848885cf30fc173c27d093d00fe161803f807e0b9a271c0cd0331137e87a84df82f643ca268c4d1187d04e6744813982723a1a13eca2704f9137609f830e80a7014c08b44db987a136e037831889b3311426ccb3509b32a6c19544d78126135e04884d787ce11fa26ace0d09ab02bc70542d79fca0b5e16b8fe289a702f4269c11509a701b4269c077092d134624f84d19a2a088218cc3191879133e64981e889071aac241c6af090730a4241c09103d109fe03c827e8103)))) (q (q (ReplayFast.packedGroup 6 0x14921aecb4d08210d362b38c3e865b159c61f407580ea0682158c31b05630ac461e43279f920c9e15f8fca86030aec16ac13505a9067e383819f8e02067e28b819f825e067e614819f80d6067a15ecd0117a90ac6035831884270c7c23d41eb869a31220e7c073039f15540e7c3d1033f157c0cfcc3b033f15540cfcc29033f02440bbc56102ef155407fcc2901ff0acc0114075985601d603a80fe821330fc084c68908f503fe56e80ff849603fe56d80ff864e03fe1cf80ff8a9203fe09780ff985203fe07f810983fe311207fc55501ff103c07fcaa101ff1c0c07fc51101e307c46184085899e30c203ac1ff00e901fe61f807f8d12046a03ac24b00eb30ac03ac07500ff021403fcaed00ff2ba403fcc3d00ff03c403fc1fd00ff311403fcae900ff30f403fcaed00ff11d403fc40f00ff2b8c03fcacd00ff01fc07fc77f01ff07c407fcc3101ff09cc07fc5930a8501fe195807f975601fe258807f988a01fe566807f9a0201fe156807f83e201fe079807f80fe03fe61880ff969a03fe2c980ff989203fe29a80ff843e03fe13280ff8e0e03fe61980ff8e5e14f2078c0f101ff311407fcc3f01ff274407fc301187503c64ea8c3e810b01d4042c24b010b0214078c1f101e330c4078c1ff01e33114078c1fd01e3103c078c2ad01e31014078cc2b01e305dc078c0f101ff0cb42ca40f181e203fe2a480ff985203fe2aa80ff849603fe25880ff8b2603fe08480ff917e03fe1a880ff8fb203fe38180ff825e03fe35180ff830a03fe07f811882ef30ac0bbc1ff02ef073c622416d804e07a2092c11d00b30e3c02cc0590889012e222804b881a012a084c51702130a14084c2730213061407fcacb042502160ff8084810f0b3c2224085810e0216624808584d20216132808581e60212063c445018f32a42244085987e02166158085988a02164ea80858496021603a8085881e021607880859862021620280858a920216614808583fa02162aa808582da021606380858736021604280ff894203fe27e80ff896203fe19580ff8b2603fe3e680ff8fb203fe5d580ff977e03fe25680ff8e0603fe084855c810b3114042cc33010b021407fcbab01ff2efc07fcb2d01ff09fc07fc2cd01ff12e407fc7a101ff1f3407fc10901ff091c2584085985202162aa808581e2021662280859866021619580858a6e021607f8085954a02161ef80858f9a021661d80858636021661e8085959602160a08085823202161b2808584fe021635180859732021625e8085810a0f3a063cc3f018f19f4063c555018f3114063c9d5018f103c063c0f1018f30cc063cc31018f1014063c093018f17fc063c177018f2eac063cbbf018f0494063c0c7033f12840cfc4fd033f12c40cfc593033f2d540cfc3af033f18f40cfc0e5033f30f40cfcacb07c1031e62280c793aa031e52180c781ce031a092cc31024b12e4092c2cd024b0424092c083024b09cc092c119024b2d4c25940c7988a031e20280c78bfe031e0bb80c79662031e2e480c78b96031e07880c7875e031e06580c7818e049625881258a8204961cc8125824a067e1c3819f9596067e2b98c3c82ef03c40bbcc4502ef30c40bbc32b02ef03fc0bbcaa502ef0f7c0bbcc3b02ef0c6c0bbcc3d02ef2b2c0bbc27302ef04640bbc7a1095505b62aa816d987e05b6622816d93aa05b624f816d86a205b62ca816d88fe05b6258816d865605b62e5816d8f9a05b65d5816d977e05b613f82cc810f07fc043411b860a1102083cb2d1715021e61f8087880a021e03a80879856021e622808793aa021e2078087810e041e134810789e6041e61881078692062a043cc2b010f1014043c549010f30a4043c075010f3114043c555010f30fc043c9d5010f092c043c40f010f03c4043c0f3010f07c4043cc31010f2d34043c18b010f041c043c273010f12cc043c387010f1654043caa5010f091c043c347010f17fc043cc3b010f1a8c043c087023715cc2bb407583fa01d603a811b8a36311204cce0d013318dc7054075849601d603a80999856026619380998256026661480998aaa02660978099902a026655080998e060266288809983e230c203ac1fd00eb146c03acc4500eb30ac03acc3f00eb275403ac28700eb143403acc4900eb205403ac0f100eb01d404ccacd01332ba404ccc3d013307c404ccc3101332d3404cc18b013309cc04cc41101330e1c04cca9101332a9404cc24701332eac04ccb3101332cb404cc21f013330ec04cc31b0133111c04cc0b30133229c04cc8a50133026408dc11b02db05ec0b6c35d02db287c0b6c27d02db0d940b6c7a7094d046e09a84f8813330f404ccc3b01330c6c04ccc49013330fc04ccc290133155404cc29901331cbc04cc74501331e0404cc52d013309f404cc4a101330d5c04cc099023705ec08dc9830237101c08dc2b10237261408dc481023705b40cf40b3989202ce284853a80eb146c03acc4500eb30ac03acc3f00eb275403ac81500eb03c403acea100eb446c03ac51500eb44ac03ac2e300eb143403ac44d00eb106c03ac28700eb312403ac24b00eb393c03ac54900eb30a403ac55500eb0a9c03ac1f100eb3e8c03acdf900eb30c403acb4d00eb062c03ac41100eb0e1c03acaa500eb2eac03acb3100eb2cbc03acb2d00eb30ec03acf2700eb0d4c03ac67d00eb) (q (ReplayFast.packedGroup 6 0xfc640983f087772cc41dd42bd857a2f62072c0e51859118e09784628bdb12c42f6c7d90e0517a60d085e987fa1202177d00705df4024177c2ef1ffd179e80c85e7a02e179e7f285e79fc6179e49285e791ea0452248c4950923327c248429194460a421d5c0b907570eac61e45e38cf6178e2e184888bc32a942f0cc3b0bc30c6c2f0c31f0bc330fc2f0cc3d0bc31a0c2f0ca0708f5177622081ac8bb330b42ecc67d0911175e34f8534858f0b1c23f435d86ba311214acc3d052b0dc414a44939e1a124e0d88f0e84173124105c20b0927331424945d588821756662844685df3ff4177c57505dd174e1da81ea87b730c41edc365094d02066188081969a020604084cc8163019c1ed40a7814e02c22e8c2010ba310fc2e8d05b03f710dc0fdc1fb0ba3053c80f435f985a0d7e12a835e826f2a4410f4127824e04de09b87068b9b2d2c2e6c9c3052d171e64587668b7f0d9425944cd899a30c22dec3b5045516d65c7811486c30d8461645b387ca153202dcc2b00b7171402dc15500b7016c23f45b1985616c640a847e8b5f28245e945ad985616b661f85ad93a216b6344846483f307e461845a7987e169e504849e8a5b0c6c296c3cd08950b6e21d82dba04e0b6e21c82dba0ba0b6e81182db886e0b6e82d82db85b614b680f852d886a14b682c852d83be14b60a2852da17242fa0b1c1ff0b4d001e0b18007a176001e00390f683cb079429642c5858a0b522d5c0410611154e75d85538e363ae2189c42b062707bc189cf6906271054189c3130aa510fe82e843f85b610fe227843e8b53171408a45a7988a169e6088c3e8b4b1c042d2ccef0e05147e4dd851f938e045223ec51f17a90b1e671847c81730b1c05cc0b91851023e04781128b470b6c2d1c1df087f42fc21f45a196a62e2a232c47f08cb11941a8459f88fe167e03283508aef30fc2bbca090aef1a0c23d44af895e31122b8cc310ae312ac2b8cd0b094d159625885618fb20d422a6cc2b0a9b0d442a6ccdf073514be297854d83fe3112297c52f0a9b304461f452f985614be403852f965e14be0ff855c89bb1b2426ec6cd09bb0d0413944038806093a1e7d0fd079f0b640af432d98620cb63cb84aa85833114160caa505f5068e61581a383460b063448c3e8347068c160cc3f0583307c160c1ff1889068e12481a39856068e40781a389ba068e0d182c18efe0b0619682c183fe0b0662282c193b60b061e782c1858214be614852f8a9a30f2196cc2d065b0cb4297c1ff18890cb626e832d8efe0cb63c6832d83460cb6152832d98560cb6407832d847e0cb62af832d93b60cb619c832d86a20cb626b832d987e0cb64b8832d987a0cb6297832d8a360cb6286832d865a15862ae85618b16312226ecc2b09bb203c26ec55f09bb158426ecaa509bb276c26ec4dd06a115860ff8c448abb31142aecaa50abb276c195454d880215ba2a0c5c1185914f6221853d888214f61fb82ce8a77122429dc079067514be200852f8ade14be614852f879e14be616852f80e614be0c2812583120496096812489bb07c426ec1fd09bb07fc26ec4dd1861138e143844088cb019423244dd8e02121e3ec84b088cb138c11043cf98560f3e4ed840c867f30fc19fc48b067f15f419f43bb870e0eee243832a864b20541924381972209ea02bc18f00af015c0c2434f869e0e061e784dc856b0f3c15ac34f08c90a7e1a7829f879e15920efc34f053d055e1c08157856a055a09ec2b5027b0e040ef4011802204f20f3c0110775007e15a801e83830ad40e0416b856a05aa0bcc17903cd10ce15a843282530e04094c2b502510b6e1a782da828b0f3c0a2417f870205fa21fc3cf087d001e1e78006887b0d3c21e444f869e113a0fac34f03e914b61c08e7e81a70e04740401380263a6a02bc05701a7009c08b407980f2034e0698114878f0f1c220452b985614ae3fd840c855730fc155ca050555128e56d84a395ba061222ccb3108b31164622433f88f60cfe19f84a3894614ae4e384fe8a4b30b4292c3d50969148e616852390be148a288c06b0a230ddc18b426b80e209ae2c6826b84d60c5a285c3870a172c8c08d44f986b2136e49184db9236313225dc7d306a112e661584b9902a103225bcc49096f2d3425b4481859e031a23ac6e70965117e33e8c2a88af30b422bc48508af339c2444449818e112600a82ce881b30ac206c5c10819104661984118972104668184ba881b155423f440780e2101e2c88184880b0d94202c115080b2d5416f43f3a0320fce494901687a31c0c1e8c7d909190db622d801587920052106cc2b041b155410641f7886a07de0fb836d829e0db2176c9fd03ab2e645e941c3985a070e61f81c39412070e25a81c384fe127a0dbc50b09b506c60db81b1836230ca008c01300230754008cea1002300440e1ce870387321c7444179856a05e617681799c4e05e6712817982f2070a0a7d02f029f053c818434fa1060d3e1e8834f98760d3e842834f869e30fa1e8d08307a30fcc84243cfa1da0f3e14390ea8027004c1c0ce75070304bc73b42b598560ad66b082b58ac2357a008ce990021070e21981c281730ad405cc571187502d605c80b5816a0e021cfc55f08fd0e662aa83998d561bfa1c8cb4b09610d3603a834d84960d360d0834d880a0d3668b834d869a0e4661e839183b2) (ReplayFast.packedGroup 6 0x16d4705443f8b7610fe2e7843f99c210fe2a9843f8f7610fe21f8633987e18ce502863383fe18ce6228633965e18ce4ea863388e218ce319867f832a19fe14b867f870e19fe252867f894219fe11f867f8342138a334c069030910fe61f843f887e19a6608863b988a146a21fc51b087f311421fcb2f087f18cc21fc50d087f10fc624461f8c3e12b2249cc3f092727cc249c4a1092703541aa4455988a1156550862485df039c25e40b981720bba0f2c66903c90b6e31d82da869f18ec1a7429f8c760a7a0abc49302af19a40abc0b902ad04f6334813c82e319a40b84129892604a63348128839702e40e5443d8c7610f2005c0b9001506ae24981aa8023004422ac49308a919de2498f168ceb02e47e946738c764162009c0131d95034e0698e968ce3004c766466f89263c6a336c4931e3d194e05c8fd68c7b02e47ed46318c76416a2e8c63b20b900960698e94801b003401245538aa6174661f85d1983617460ff8c448b6b38342dac4d50c79154e6708553987e154e0ff8553988a154e4ea8553988a154e550855386562cba252c0d70ca510fe2cb85b4852721e414942b58c760ad67fb82b59fe60ad680882b5a04e0ad621c82b580020ad621f82b5856a129682d84a58aea18c21d5cc3f075742e41d5c545036b18ec0da437b80e606220fbc37b03ed0e0661f838198560e0650483818cfa0e0612083818c060e062db82e6864f30c4193cc49064f0e04193c8a1064f0f6413e422981a608a63348229892608a605c82298c7608a674a82299d5a08a67638229876e08a678d82299e6608a620a8229838208a6175822983ca08a674882299d5208a67618229874e08a678b82299e5e08a61e2822983da08a60ad82299fae08a661982299ed208a626a8229884e08a600f822982b208a60b882299fa608a60bf82299fe608a60eb8229a01608a60d58229a05208a60df8229800208a60a58229839608a680381b5a04a1742052cc33014b06d4052cc33014b029411442ed985a0bb643c82ed8b2212920f3c85f05d905e65de8074827321e42d740c1818230c2008c0130023079c008c139002330cc008c01102f3154c76a4139802604e60f381528027034c009c01302733a5409cc327027330c409cc179027304e4750432781a60c9e0098327871a3a5205cc3ab017330ec05cc0b9064f0c9c61e41e79d96079a0cccc3f0333289c0cc466b985619ae622866b93b619ae258866b8fa60ef200ec185003b062400ec01d00b1034e06986699ca219a607e8e4e83a707040e9c2eb03a7074c334ce250cd3135400f436798560d9e08a836786ca0d9e4de8350864f0d9c193c327185114062808c288ccf03f417346658f9a0552331c3870cc72a842b941b78a9606de50281b68cc301bc305465f84120ab232ecc11187d196e04981e88cb30f3c20d4655959a193a329c0cb022919460798651910e0ab2327cb9717a5043e087864f821a0da2326c4db0939192e364864b8ef21c22324d0a70c930a4485446478c8a100231ec63d186506ee0dd864782a63b0a322c1a108050ffe07e83ff87fe1192320c34106a918fe07e863f87fe0aaa308cc2d0c23284c308463ba0aa18ee11f9052858330fc160cc3b0583273c160c809058117ee0d685fb8bf617c231cc2470b2504de566813795c604de13981378b4a04de09b8708870331241c0c8a10701037e61680df8492037a31ac78d0c6b1fd446641258492049611f8125834204962008125824a182a2ccc5991889186e61f861b982212822dfcc310b7f2d542dfc0ab0b7f027c2dfc7ff0b7d03e662280f98ff2186a071cc2d01c708d4071c0f901c70284071463397aa18ce68b8bd68c633fb4318c4370c634034811440598322f3a134c269080b10146184275986209d607782748adb30cc2b6c2790adb187c2b6431986360c62316c9bb187d17ce10e85f2840f30fc103c0fd040f081c315c97308f513c62788c2a8c5330fc314cc0509d50f8e13183e384ca0f8e1f18c308c4b3114312cc110c472754195462180e218862c882f8804b00b4012cc5d0049187e07584c08c3b0ff4063456f8ade30f230dcc450c372d3430dcc07052d09de13b861b84e2186e618861b9152312230cc51303d5185e2aa86179852185e01e86178046185e0bb8617857e185e61e861793fe11ba2cec3870b3b091c2cec59d08951506038854180e615062a084888c2b1fe430acb550961184e60c8613940a2f4a308c59109110efe1a883bf88fe0efe06683ae847f08fc1df460d80e60c52305c1a10629181e61886039856180e1b28154860f1794183c5df060d037603880dd942e037606e84888bfb070c0aa45759ffe15d62ba8ffc812f27d404bcb8f17a5023e04b808e81fb03f4615427596a609d213dc1ad04f7101c13dc58904f704ac614410b821609ea2fdc0f3055909ae2c3826a8bf313dc0c445f78f9e17de373839a8beb0e6c2fac6e1095517ce24d856c8be32db42f8c6e3095117be0bb8c3a8bd70c7c1ac45e98a9601d22f1cc2b0bc7270c2f1c5eb02a90c7e4b9831f8a1a0c7e0d0831f863e15fe167857f888615fe063857f878215fa285c50b08f5004e0098eb282f3004c75840d382f2034a283c5070bd109ae1358c2c8b9b178c61645978b9a3112288c51118590db61fa836c8ac7158c618425d84ba165a241c6a90905))) (q (ReplayFast.packedGroup 6 0x38661980e19ece038634580e1884e151a056c42b02b9015611e8055988a015661f805593aa015604980558b7201562e5805580aa02b617380ad8c5202b611f80ad8a9602b615480ad987a02b60a180ad969602b603980ad880202b625880ad81c202b618180ad954a02b605682af855e30ea129c253187d06660cc8426876712ec25843a782560f9a1d2cb8d17a50d6e565835b95c20462196c6771e5d0c866228321822a0c8628f835a85d704c400a414f97fa18ea094cbd5025305e45e94077825619a2032c06500ef01dc253406d9ed201b6008806d802601b61dc806d8cda01b679b806d886201b6005806d886601b6175806d83ca01b6069806d9d5a01b6763806d876e01b6337806d9e6601b620f806d885601b60ae806d8c7a01b620a806d885201b60ad806d8ca601b67fb806d884601b6748806d9d5201b6761806d874e01b633b806d9e5e01b61e2806d884e01b60ac806d8cea01b67f9806da02201b6805806da05201b6000806d829e01b6114806d825201b60368648862f13741ac4201847a0806095820183d2080603482018662080610a818683f70c6c181414f8872053e100814f829e408a0fbc25503ef06b40fbc12b0cd1055e18d81578802111a094c5d10253055c094c12903ef40240fbd02503ef07ec0fbc1f7062f18c418bc6730b450b76502862a814f026405342c1937a0b9a134c7ff06cd094e502825392e60422102c2eb03c9077e62281df951e163a003c2db000f407c003c3cf000f10d4003c41b000f19cc003c205000f0e8c003c1df000f44bc003c545000d0756502820680db01b416e400783ea001e00383b283330f140cccec303331a147974147892630f208fc9f503a9040e127856681ff152c25040a1940a11b202ec2a900bb0ac408a40558332088201cc1030073000c3244037886e18c2019c17102fd0086670802183fe00866228021804200ce3dc8033987e00ce4ea8033806600de60d803795420caa019c1ff00673114019c0930067170c019c25300671724019cc2900670084019cc3f00672754019c7b900673384019c5cf006716ec019cc1100670cac019cc3d00673114019c06b006708e4019cc3f00673044019c8750067215c019c60b006730cc019c40100670684019c11f006704c4019c3c300670174019c67f0067051c019c2c10067198c019c2b300670c6c019c4ef00671434019c309006700cc01bc055006f312401bc2c9006f038401bc039006f00dc050402184a6008661e80218b9200866148021804203fe61f80ff83fe03fe62280ff86ee03fe27880ff99c203fe1fd80ff965e03fe14480ff987603fe60880ff954a0caa010c1ff00433114010cb2f00433384010c5cf004316ec010c3210043008407fcc4901ff165c07fc11501ff2e3c07fcbd501ff27d461f4021865a00860ff8021988a00865978021864200866708021812600862e1802184a6008661e80218b920086614802180d600862dd80218b9e00861258021987e00864ea8021852e00860ca8021868600862868021862e008607e8021884a008616f802193ea0086154802184d200862cb8021819e00860e280219216008661d8021856600861448021807a0086143802187ee008607f8021805600865eb80218042174a196c1ff065b3114196cb2f065b0c84196cce1065b16ec196c5cf065b30fc196c9d5065b0a5c196c54b065b0b7c196c471065b03f42f4432183fe0c866228321982230fa16fcbd505bf129424f40e181c20b7e19882df8a96199a158cb8f17a90a261588c3c84a71724129cc2904a73384129c5c304a7173c129c5bb04a7024c129c43f04a7094c144c515051330fc144c1ff05133114144c9d50513154c144c0fd05131824144c5ff051319e4144c68705131444144c693051303cc144c28905bf326c16fcc3105bf133416fcc4905bf09a416fc26505bf0b7c190cc3306430cb4190c4d906430c841d2c3fd074b0e942b6c34905f5136661984d98f2e136662284d996a613664f984d981e6136642984d98ada136657284d98d7213660fe84d98c96136636684d989b2187e54d861f89b6187e524861f8ad6187e1aa861f8e5a187a266cc31099b3114266cce1099b3014266c4cd0d2f1ecc1ae4693887e1a4e12986938aa61a4e07e8693987e1a4e34486938a2a1a4e15681a08a8f075c2a3c1590a8f06ac2a3c6750a8f06fc2a3cff30a8f052c2a345538b92154e61485538aa61a4e21f869383fe1a4e2dd86938b9e1a4e62286938c521a4e62486938d2e1a4e670869390ea1a4e6148693988a1a4e314869398921a4e34b869395d21a4e61f869393aa1a4a34bcc450d2f0c8434bc11f0d2f04c434bc50705811a4e6228693987e1a4e5028693965e1a4e6088692858701541614629987e18a64ea86288143028462545b585ae16d60af85b59fda16d680383aa8a8f40442a3c1cb0a8f40342a3c0b9036b40a40da44c9986213262648114836b00040da40a79c16029e05385478b6a151a003d0bf000d1a562da81148d272f6c349c4d10d27129414b4691886a19ca32cc65907451a3e214868d82b6194a345cebb0d1713dc75c40a79c1a029e0538e0a880b28142024685874e19da341c1590ce91a060a886818cfe1a0608f81868cff054433fc1170cff0fbc0c4443f887e19fe61f867f982219fe0ff8c448c67) (q (ReplayFast.packedGroup 6 0x79603981e5880207ea0a0c9cd0281074e3fd8178837727542d84001800206ee2868c48837331140dcc81508a9000628d800082f330ac0bcc2af02f311fc0bcc9c906c900066158001987e00060008179820605e61ae817983e230c2000c00102f3311428d415f987a057e18b8516800f408c003c437000f18c4003d027000f10e4003c5d1000f0b64003d0fd000d0576427864e82b706e4196410b9892042e5a6810b821612da057c12f015f048c381409784aa025e09580978122133a000c2a7000330ac000c45900030954000c1030003000404bc815012f0df404bcb2d012f143404bc51b012f312404bcc3f012f2d3404bc9d5012f064c04bc097015f073c057c555015f1544057c55b015f1b9c057cc3d015f30a4057ca05015f04ac057c069015f0244057c1f1015f0a8c057c1e9015f0c9c057c14f015f0e04057c1b1015f30cc057c331015f0d1c057c3db015f02bc0adc8a502b7287c0adcb8f0c99025e081809785ee025e28680979892025e1be80978a36025e61f809793aa025e0c98097954a025e7ff80978a8a025e28a8097a256025e88d809785c6025e22680978836025e5a68097a172025e6488097a1fa025e59680979656025e1c68097804a025e1c98097902a025e7d1809788b2025e79380978022025e00080978722025e0bc809783e2025e0fe80979e7e025e19380979d42025e6fc80978702025e15780978b62025e61980979ed2025e75680979c4e025e1b2809784ae025e343809782a6025e0e980978842025e3388097812e056e452815b8bee056e763815b83ca056e005815b837a056e748815b8cda056e754815b9e6e056e0dd815b882e056e337815b8626056e799815b82ba056e20a815b8c7a056e214815b88ba056e0ad815f8ca6057e7fb815fa01e057e114815f8e12057e0af82018e9e0806614820181220802114c74304531e4c114c45104530dbc3ca415f9866057e0a9815f9d42057e14c815f8e12057e261815f8e9e057e0af82299daa08a212bcc4904af176c12bc36504af09f412b42f78a1a0bda1c8c0fd0b610bde17b839193aa30fa17bcc4905ef2a8417bc37d05ef328417b437d83e230c21bdc25506f70a141bdc3990c190d5e5a4853e81cb30cc072c37b01cb03941abc4f706af18dc25e434f987e0d3e4ea8252866706c40f443258b7e13ea181c4390ba10b5e0ae863c81032e3c040cb8d0101034661e80d18bbe03462f280d186ca034626d80d181a20d620dad00703690b1e1638c2a855f0e6c157cce5065d0a36344828d8fee05c210ac103042b143410acc49042b0d7461f408186ca0206040811883ab075461f417f81fa05520b8c895119905be40a84d682b32a8419240999c16026604c869482af31240abcb9d0285053e33c814f8bbe05520a1cc49028722841be40ad815a18f2086c0710605040e2878103829e3122036c9f300db27fc08a40018a3600060a18001829e00061718001985600060108001849600067938001812600066228001a236000640a8001800201b60f8806d986201b679f806d871a01b61c9806d969a01b6086806da1fa01b6286806d8a2a01b6226806da25601b661f806da17201b620d806d93aa01b61ae806d832601b622c806d817a01b6552806d8dc601b637d806d854e01b6146806d854601b6193806d9ffe01b6032806d9d4201b67d1806d9bf201b61c0806d820601b60bc806d986601b6713806d85ce01b626a806d82a601b62ff806d8ae201b60d8806d83d201b6095806d825a01b608e806d89be01b60af806d80da055e76a81578e86055e0b781578b7a2f4a086c1f1021b30c4086cc45021b050c086cb4d021b30ac086c815021b053c086caa1021b12c4086c9d5187d0156622805593860e42000cc2b00033114000c00100ab275461f400183e200066188001871a00060128001988a00060a18001969a000661580018726000679f8001902a000688d8001829e000617180018042000612580019e4e00060088001812600060c980018af6000629b8001870e00065508001954a000622c8001817a000687e8001987600067ff80018a1a000628a8001992200062268001a256000661f8001883600061938001986600067b4800189aa00060a98001884200060098001854e0006151800183fa00067d180019bf200061c080019d420006005800183a6000600f80019c4e0006756800183ca00060b880019d8e0006748800182fe00060de80019d5200060eb8001835e00063368001837600060dc80019e6e000633780018cee000620b80019e66000679780018856000620a8001878a00060ae80018852000621380018c7a00060ad800182b2000622e80018ca6000633a80019fee00067f98001a01e00068058001a05200060008055842a01566148055999a01562dc805580aa043613e810d8bfe0436157810d83d204360d8810d8ae20436139810d8d8604365c6810d898604361ab810d82be0436187810d821a055e0ab82d7a0320b5e817834e855f04bc157c12d055f0474157c709055f0ccc157c273055f057c157c009055f0eac157c117055f401c157c2d71fd90856648821582860856615821580420856125821581260856095821580d208561ee821583d208561988215842a0abe0c882af885a0abe1fc82af87de0abe87982af8b6a045a0a1c50d1891) (ReplayFast.packedGroup 6 0x30ac0d1c555077d04a6615812993ea04a65028129940204a661e812986ca04a60e7835081f316e40bc40038202000e0018290816308fc1ac405d864630aa029c01d03fd013e2af804f834616b200ec1f1003b311400ec34f003b000400ec053003b03e400ec01d009f0174027c04f01632754615404f9722013e0d6804f909e013e443804f988a013e3fa804f86ae013e0c5804f86de013e17b804f987a013e3d0804f86b6184a00ec01d009f1a24615401d988a007600e804f93aa30aa00ec053003b213c00ec34f003b1fd400ecc45003b097c00ecb2d003b2cac00ec459003b312400ec0f9003b1dfc00ec1ad003b221c00ec1fb003b0074027cc3b009f2a94027c4b1009f0b64027c22f009f0794027c04f016304a4058c9f501632eb4058c2a9016302c43014129988a04a6029812981f204a61a78129909e04a60d681298efe04a6624812984be04a622c8129965604a63fa812983f604a600e812983ca04a661d8129954a04a62588129845e04a60ef8129851e04a609481f683cb1dfc0f2c1ad03cb09541464129965604a64278129827e04a608c8129972e04a61528128809f0d3c027c7f5009f07ec027cc49009f0954027c265009f0e6c0fb401d84aa0076000801d82da00762a5801d940a007661e801d83ca0076306801d86360076027801c82db31140b6c21302db012c0b6c28702db0fbc0b6c3f902db193c0b6c36d02db04fc0b6c6390231012e220804b809605b61e4816d80b205b608e816c866b095419ac39b018d097e1a7825f80a6097e07c825f835a097e427825f8fea097e12f83358d1230aa12fcc4504bf000412fc25f066b2754615425f988a097e1be825f8656097e502825f86de30f207cc84f01f30d3c07cc88701f31fd407cc8cd01f31a24615405380a603e63448c2a81d308fc30d405383e2014e1a780539866014e02980e9988a03a63fa80e981d203e65a680f9912a03e602e80f988b203e659580f981f2097e19a825f84be0eae28483ab84e60eae28c83ab82160eae5c683ab94720eae5e988bc866b311419acb2d066b2d3419ac18b066b1b8c19ac0b3066b142419acbad05cd03e662280f98efe03e60d680f98fea03e607c833593aa30aa07cc25501f3311407cc18b01f307ec07ccaa501f30e6c07cc0c71875017644a805d988a01765a6805d8fea017607c805d866a01764dd805d8dc60176284805d80ba22f21becc4506fb2f3c1bec32b06fb0a1c2ca40e9988a03a6074837d93aa30aa074cc4901d330cc074c34f01d3014c074c0e906fb09941bec45906fb1dfc1bec1ad06fb09541becc4506fb1fd41bec1fb06fb0e6c1bec0c706fb30ec1becaa506fb12c41bec22f06fb0a340fbc8bd03ef31240fbc34f03ef1fd40fbc00103ef0b3c0fbc1eb03ef0ed40fbc1f706fb0a1c1bec40106fb184c61e41f783f607de3bf81f7835a07de12a81f7800207de0fb837d888a0df6614837d847e0df62ac837d88f60df61ff8566851b04b4146c3f9051b1834146c1f7051b30f4146c2f11851031e00080c7818e0a361f7828d88020a361fc828d987a0a36146836c83f7135c61540c784aa031e00080c7818e07ee0fd837d825a0df61e4837d8c1a0df6220837d987a0a36502821283f7104c0fdc583043503a662280e981d207ee4ea8c2a81d30d3c074c05301d31fd4074c00101d306b4074cc4501d30cac074c36f01d330f4074ca0501d31654074c28701d32f3c45e40538342014e0298c2a80ff311403fc32b00ff0a5c03fc36f00ff08bc03fcc3d00ff186403fca0500ff0ed403fc1fb0b29014e0008053869e014e12a80538fea014e3448053851e014e03f805388b2014e622805393aa014e26b8053833e014e61e8053940a014e02980e987f203a62ca80e9896203a615280e9851a03a646680e981d20df661483238aaa0c8e2b08516851b0ecc146c66b051b1554146cc3b051b0a64614419f988a067e000819f86de067e0e7819f8aca067a029c25500a730cc029c34f00a71fd4029cc4500a72754029c68900a7135c029c00100a70a3c029c07f00a71164029c39b00a72814029c053051b0a34191c19306472ebc191c38706470c8c1bec37d0885014e50280539866014e1a7805384aa014e3fa8053988a014e4ea80538d12014e26b80538002014e147805380fe014e22c80538736014e624805380a60eae15283ab80ea0eae1da83ab97a60eae07483ab98520eae17883ab863e04221cdc11d07610db6167836d86da045a029c61900a7144c029c22f00a712c4029c38700a7014c1bec23f021101fe622807f93aa01fe3fa807f86ba01fe312807f868601fe1c3807f86de01fe61e807f940a01fe03f837d850e0df61fc837d97b20df61da861886df2a941b7c66318750076039801d880200721b6c3c10885061e0a88186869f30c40f84347850e142a0a2c43d028906f633881bc8027004c1a340d381a63aba012c0251d5906f60de866c868f0ee4336432d876e19ba072c0e518590c5e5bc85fa81031ffc04043139392185a134c26918550bde37a85f0837706ec61542eb983a0d3a146cc0d0519053e0a78c2a84a7305c12942d98c2a311213ac0ed04e90abe5fe857a8283172c0a042a3855e30aa10ac51b04290a661fc82ea84bb12446244229826a0db2100c25d185901764e3805c83f70a1c5ec41e5987a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e10280079d22001e75480079d86001e34280079e5e001e1e2800783da001e3468007884e001e34180079fe6001e8058007837a001e79b8007882e001e0f7800785ae001e7fb8007a01e001e008800783e6001e00580078846001e00080078406001e319800788ce001e00f80078066001e0eb80078356001e0df80078296001e0e580078172001e85c800681f719e407dc68701f730f407dc7fd01f70c9407dc4c901f7137407dc1b101f707a407dc11d01f704ac07dc12d01f717ac61440f9985603e62aa80f98ff603e607e80f981f203ee2e5817881f330ac07cc7fb01f3155407cc0fd01f303e41b340e38bca038e2a78350801f003c0fe4087987a021e4b984f8801f003c043cc3103e1003e615800f801e021e04380e38f1a038e20780e38d12038e0ff80e3988a038e4ea80e381c603ee61e80fb8542067a071c9d504a502a60958332810f103c043c00f010f30cc043c23d010f0004043c1ff010f0de4043cc45010f30ac043c9d5010f1664043cc49010f0994043c087015306b4054c2ad015303f4054c12901532c9c23d40879866021e007808783fe021e62280879856021e4ea80878002021e1bc80878b32021e624808784ca021e2078087847a021e0d08087855a021e07e808783aa021e61e819e80ff30ac03fc09300ff024403fcc2900ff155403fc51700ff1f64151406b987a01ae4b9864080a730f4029c97302bd00c66228031902a188a007c00f03f900ae6518224801f003c015c1f11861003e007802b985600ae048802b985200ae2aa802b812600ae029802b986600ae11e802b800200ae3fd802b83fe00ae622802b93aa00ae0dd802b872200ae0d0802b83e200ae0ef82ac801f30cc007c1ff001f01fc007cc2b001f003c015c1f11861003e622800f8ffa003e502800f987a003e500800f93ea003e2a5800f847a003e000800f93aa003e1b2800f810e003e007802b88b200ae0d0802b86a200ae1de802b8aaa00ae61d802b985200ae18d802b851200ae159802b807a00ae1ee802b87ee00ae1f6802b822e00ae1e0802b85860a0a007c9f5001f2804007c365001f3114007c9d5001f1ff4007ca05001f30f4007ca09001f152c007c23d001f0004007c537001f12bc007c55d001f0d74007cb55001f0e1c007cc3b001f3124007c2a9001f0c6c007c603001f0d44007c5b9001f30a4007c06b001f0acc007c03d001f0d84007c33d001f038c007c177001f0c2c007c02b001f0b24007c0fb001f02a4007c121001f003c018c031033714f40cdc19b1895021e11e808781fa159a03fc07f010f07c4618407f83fe01fe622807f986601fe029807f985601fe4ea807f84be01fe40a807f847a01fe000807f83e201fe12b807f80fe021e22c8087965a021e04382678342099e1cd8267855a099e23d826780ca099e62482678456099e61e80a580e60492032c49f00cb3114032c59900cb2d3403240879866021e029808783fe021e62280879856021e4ea808784be021e0f8808784ae021e40a8087847a021e0008087814a021e0d08087855a021e23d8087810e099e0d982678456099e61e8267833e099e1b78267839e099e67782678bda0d42115c23f045718fc115cc3b04570c7c115c3c904570fe42ea4181988a060640a8181850e060627181818b2a0606222818189620606167818182ea06061e48c3a810f07fc043cc45010f30cc043cc2b010f2754043c25f010f0004043c23d010f01fc043c0a5010f0684043c47b010f08fc043c459010f07a4043c39b010f0604043c12d010d083e139854282eb0ef40bac55f018f1f642d240a583fe029662280a580fe029659680a5985602964ea80a584be02960f880a5902a029662480a58b3202965a680a5893e01961a9806585ce019650f80658dce0196032860280ff30cc03fc1ff00ff311403fcc2b00ff275403fc25f00ff07c403fc25700ff205403fc23d00ff000403fc55d00ff0d7403fcc3b00ff312403fc0a500ff068403fc07f018f011406340a583fe029600080a59866029662280a5985602961ae80a5989202964ea80a584be029640a80a58aba029661d80a58426029625780a5870e02961a180a583e2029612b80a5847a029615e80a5876a02960528175841e05d60ba822b836608ae167822b8456099e2ea83f884570d74115cc4504572754115c267093d05d60ff8175988a05d66198175985605d64ea817584be05d60f8817584ae05d615e8175876a05d611e817586ba05d66248175902a05d62ae8175987605d61098175895e05d61c38175845605d60d081758baa05d212bcc4504af275412bc81504af099412bc27704af312412bc59904af2d3412bc35d04af2cb412bc257051b11d41a842679892099e622826793aa099e40a82678a6e099e25782678aba099e1a18267857a099e1c382679876099e1da826781ae099e1078267875a099e0f582678346099e21782678202099e15b82679852099e23082d484bf014c12fc0fd04bf07fc12fcc3304bf08f412fc00104bf103c12fc1f104bf077c12fc2ad034107de62281f79522164a0f2cc4503cb2a6c0f2cb2b095d077e61881df9856077e62281df84ca077e13b81df9892077e1e581df8b32077e5a681df86ae077e15781df965a077e12b81df8102077e25981df84ce077e37381df84fa077e1d482a28347) (ReplayFast.packedGroup 6 0x963e58025804a00ce61e803380e600ce20080338c1a00ce0728033831200ce2508033825a00ce08a8033829a0bba012c273004b1374012c02500671264019c363006710042fc402f8ad200be2aa802f8c0a00be614802f815212aa012c273004b1374012c499004b0d64012c4f7004b0e54614401f8cf2007e343801f9542007e142801f82b2007e1a2801f8ad6007e383801f8c1a007e614801f9876007e2a8801f807a007e364801f84e6007e61e801f80d2007e011801f8682007e4b9801f857e123a002c005003f07c46184005800a007e07e801f83fe007e622801f89e2007e615801f902a007e094801f83fe007e622801f800a007e615801f902a007e278801f81fa007e007801f8002007e14e801f803e00967d180259e4e00967508025871a0096012802f801e00be0ff802f988a00be002802f89e200be0f2802f83ee00be345802f9d8e00be0de802f9e6e00be0f8802f9e7e00be20b802f800200be07e802f853a00be01b802f9daa00be196802f9e6600be20a802f83de00be16b802f802200be0f9802f801600be23d802f811a00be61e802f8c7e00be7ff802f88ba00be61d802f893e00be6fc802f985600be1c9802f838200be40a802f89ae00be125802fa23600be895802f840600be22c802f965a00be032802f989200be1d1802f883600be1e7802f845600be022802f809200be08e802f873600be0b6802f83d200be7b3802f90be00be013802f805e00ce02b8033885200ce7138033872a00ce0d28033818600ce3468033840a00ce0b580339c1600ce01c80339d2200ce0198095827a02561e280959d5202560d7815a811b00040524039a17200e612580399f4600e661e8039a05e00e631f8039845600e67ff8039823a00e61cd803983d200e67b38039804e00e62138039872a00e63418039985200e614f80f8806f11ec01bc23f006f079401bc1f7006f311401bcc2b006f205401bc85b006f195401bc279006f0df401bc273006f046401bc21f006f2cb401bc13f006f1e8401bc065006f312401bc181006f047c01bc3db006f180c01bcb5509a5007e312801f868e155a002c005003f07c46184005800a007e2a5801f9412007e125801f940a007e61e801f86c2007e614801f9402007e4fa801f83fe007e622801f8ffa007e615801f93aa007e1b2801f8aaa007e0e28072800b001400fc1f1186100160ff8005988a00163fe8005801e001603a80058aae0016596800596560016125800580020016615800583e200160d080058ca2001600280078c9e001e08f8176800b0004002c24b000b003c002c1ff000b3114002c075000b30ac002c9d5000b07dc002c557000b2cac002c1f1000b0684002c2ad000b3e8c002cf27000b3a84002c38d000b0094002c68b000b3b1c002c1bd000b3cdc002c011000b3cfc002c417000b07cc002c00b000b0e4c002cdf9000b0704002c7fd000b2cb4002d11b000b44ac002c203000b216c002c85f000b3b54002ce27000b0cb4002c205000b3ccc002ce91000b1054002cea9000b07bc002cec3000b0b5c002c685000b3cbc002c3c5000b07b4002c68d000b3fdc002c423000b00e4002c093000b0244002c095000b0234002c1d9000b07ec002cc29000b029c002c60d000b077c002c555000b007c002cc3d000b40bc002cf67000b0a8c002c033000b0bc4002c427000b176c002c365000b075c002c683000b1924002c005000f119c003c1ab000f3fcc003c113000f10ec003c1bf000f4044003c2d3000f052c003d027000f3fb4003c0b9000f0c0c003d00d000f4094003d01f000f00dc003c691000f113c003c1f5000f4304003c145000f001c06fcb4d0133196462440079e7e001e1c9800783fe001e622800793aa001e3fe8007871a001e88d80079d42001e0078007a256001e2588007800e0c9a01ccfa300733c9c01ccea100730e3401cc0250073003c01cc1ff0073311401cc0750073155c01ccb2b007330ac01cc9d5007307dc01cc68b00733b1c01cc1bd00733cdc01cc1f100733cfc01cc4170073216c01cced500730cb401ccf330073105401cc1ef00730b5c01cc011007307cc01cc00b00730e4c01ccdf90073070401cc85f0073389c01cc20500733a4401ccea900733b0c01cc68500733cbc01cc3c5007307b401cc68d00733fdc01cc4230073092c01cc0010073068401cc65100730ab401ccb2d0073446c01cd12b0073080c01cc0fb00732d3401ccb550073312401cc3a30073026401cc2650073106c01cc01f00733d9c01cc3cf007300cc01cc4270073075c01cc683007306ac01ccff3007306fc01cd0110073052c01cc1cb007302e401cd00d007305e401cc0df00730dcc01cd0b9007300e407041798ffa05e661e8179a05e05e616d817988ce05e61f9817784e60c9207dc00f01f7217c07dce2701f7216c07dced501f7068407dcf3f01f707fc07dcc4501f7155c07dcb2b01f730ac07dc9d501f707dc07dc68b01f70e4c07dcdf901f71ff407dc38d01f72cb407dc45901f7092c07dcfa301f7446c07dcea101f744ac07dc00101f712c407dc32701f70f6407dcaa501f70dbc07dc26501f730ec07dcc3d01f740bc07dcf6701f7001c07dc36501f70c9407dc0fb02ef1b9c1a84007954a001e7ff80079e4e001e01280079d8e001e19680079e66001e20a80078382)) (q (ReplayFast.packedGroup 6 0x2054004c28500130e64004c4b1001330a4004c07f001301a4004c1e900130cc4004c1910013006c004c02700130064004c71b00130674004c1c9001305a4004c1610013002402ec20f03c900e66248039801e00e60fe8039985600e640a803993aa00e6002803984b200e601c805d89ae01760d0805d8a920176614805d80ba01b61c3805280bb0a1402ec4cf00bb07fc02ecc3100bb01742584039801e00e66158039902a00e64ea8039800a00e612c8039800200e607e80398d1200e634380398cf200e6281803983e200e6079803984ca00e60d08039869a00e62a48039986200e66198039985200e601c806d953601b61a4806d89fa01b61b7806d89d201b661e806d89c201b62a5806d81fe01b60a0806d86b201b606a806d89ba0c9201cc1fd007330ac01cc1a10073152401ccc29007300e4036c55500db2754036c00500db0964036c0fd00db07c4036cc3100db07fc036c1f700db0d34036c67900db1a1c036c00f00db2054036c00100db0cac036c4b100db0dec036c3d700db01fc036c51700db0e84036c3e100db2f14036c46300db1b34036c6c900db01ac036c15f00db08fc0254039902a00e64ea8039987600e61788039954a00e61bd8c3c801f30ac007c9d5001f2054007c005001f096c007c453001f1164007c06d001f00e4007c0fd001f003c039cc3b00e72a84039c3bb00e70bfc039c213025101b60f88c30807300e4036cc2b00db0014036c45300db1164036c00f00db30ec036c9d500db2054036c25b00db2a84036c29700db0eec036c45b00db0964036c00100db0ff4036c2ff00db0684036c1f100db076c036c4fd00db0c6c036c2ad00db30c4036cc3d00db2d34036cb5500db3124036c50700db0994036c13f00db30cc036c24700db015c036c85b00db2e5c0504057987a015e1a680578a92015e17c80579852015e03880578aaa015e0a38057875e015e15180578bb6015e1b2805780da13b201cc0010073001401ccc2b007300e402bc68900af114c02bc45900af003c02bcc3b00af205402bc9d500af0eec02bc25b00af0ff402bcaa100af0bfc02bc1a100af08fc02bc31b00af178402bc30500af088402bcc3d00af0d7c02bc9f300af068c614405387fa014e5508053902a014e17f80538342014e2a48053847e014e61480538aaa119201cc0010073152c01ccc2b0073275401cc8150073001401cc25b00731a2401cc4c70073142c1504037986200de62480378ac600de0a180378f420c3a019cc310067166c08c402f986200be3be802f987a00be2aa802f8e0600be2f6802f8d9a00be2fa802f8b7200be1d7802f80da021a012c377004b0fec270401f8a96007e1bb8354803b12fc00eca050235003e5528030800b00140fe400790b6001e39884c0800b30ac002c24b000b07fc002cc45000b0014003c811000f003c003c84f000f1a24003c9d5000f07ec003c01d000f06e4003c78d000f2a84003c459000f2334003c285000f221c0424005881e00160ff8005988a001600280079542001e1258007801e001e003801f81fa007e278801f83aa007e615801f8962007e195801f987a007e596801f839e007e1a8801f8b3e007e232801f819e007e4bf801f92de007e154801f822a007e24f801f9732007e510801f84fe007e14e801f83e2007e618801f8fb2007e2d2801f9856007e0e7801f86a2007e039801f988a007e550801f8656007e22c801f8962007e0fd801f8766007e3ec801f833e007e3e6801f8bca007e057801f8efa007e626801f83d2007e0c7801f8e4e007e10c84bc800f0014003c007003f2b6c1a640079856001e0ff8007988a001e00280079542001e0188007965a001e4ea80078496001e003801f8a96007e4fa801f940a007e2b3801f842e007e61e801f8192007e0e7801f838a007e1b280f0800f07fc003cc45000f0014003caa1000f00c4003cb2d000f2cac003c24b000f003c003c001000f0684003c2ad000f07c4003c0f3000f30c4003c007003f092c00fc1a1003f07fc00fcc45003f275400fc005003f2a8400fc1f1003f30c400fc00f003f00c400fcb2d003f12c400fc85b003f007c012c093004b0244012c1d9004b05bc012c37f004b01fc012c14f004b30a4012c687004b1df4012c555004b0a8c012c365004b1834043401f8002007e125801f8342007e0f8801f801e007e0ff801f988a007e002801f9542007e018801f9656007e4ea801f9862007e0fb801f965a007e258801f90b6007e42f801f9a1e007e156801f8326007e624801f88b2007e00f8025801e009642f802590b600960ff8025988a00964ea8025800a0096550802580020096125802583e200966188025832600966248025855a009601880259656009622c802589620096012802f985200be2aa802f88ca00be593805c804b092c012c12b004b00940f4401f8cf2007e343801f84ca007e618801f81e6007e550801f8496007e00f802f825e00be306802f83d200be61e802f92e600be012802f985200be2aa802f87c200be029802f86b200be36d802f92420c92012c265004b09b4012c24b004b01a4012c077004b0e54012c331004b11e4012c3ef004b0534012c027004b0064012c161004b006c012c167004b071c170401f8cf2007e343801f9862007e5aa801f93aa007e00f8025964e009658a8025805e) (q (ReplayFast.packedGroup 6 0x2ec400cc3b300331f4c00cc6510033104400cc1cf003305fc00ccc3d0033019c00cc0bd003313fc268400d902a00360d6800d84b2003603b800d985200362aa800d83e20036618800d86a200362f6800d870e014a003cc49000f0024003c1ad000f003c003c1fd000f30ac003c815000f2754003c005000f0964003c001000f03f4003c8bf000f018c003c00d000f07c4003c2ad000f30c4003c019000f1de4003c007003f024c00fc091003f30a400fc555003f0a8c00fc5ed003f2a9400fc349003f0f7c00fc4fd003f30ec00fc4e9003f0c6c00fc4e1003f30f400fc0ff003f050406840078012001e62480078032001e6158007800a001e12c8007917e001e07e800783e2001e0d680078002001e1568007801a001e33c800780c6001e0fe80078012001e3bc80079866001e07980079862001e0d68007801e001e6158007902a001e4ea8007800a001e12c80078002001e3a180078e8e001e3988007803a001e37180078692001e27e80078b0a001e274800783d2001e27080078362001e00f800781fe001e003802f895600be030802f81360daa00ec4b1003b0cac00ecbb1003b12b400ec1b1003b1f2c00ec1e9003b0e9c2d24019800a006612c80198012006645f801981fa00660f88019986200660d6801980020066156801998560066007801983fa006640a801993aa006603b8019985200662aa801980320076049801d83b20076151801d85f200762f6801d81b600761a4801d89d2138200cc0050033096400cc009003306b400cc077003330a400cc001003303f400cc8bf00330ab400cc0f3003307c400ccc310033003c00cc00d003330ac00cc679003319f400cc063003307f400cc8150033275400cc2010033006400ec6e3003b0d2400ec4fd003b16fc00ec585003b07a400ec057003b06c418b401993aa006661e801985e200662aa8019986200660d68019902a006625880198656006638180198bda00665aa8019978a006604480198d9a00663e580198bea00660178019875e0066025801989b602c2004c00500130ff4004c1ff00130014004cc2b0013002400cc8150033275400cc019003b07c400ecc31003b0d7400ecbc5003b2cb4032401983fe006600e8019803200e65528039987600e65508039985600e6344803981fa00e60048039902a00e64ea8039800a00e612c8039800200e60d080398c3a00e6156803983e200e607980398072017661981de807330c401ccb4d00732a6c01cca91007300cc01ccb0902ad007600c801d954a007661d801d95420076615801d8d12007607e801d80120076002801d84b20076000801b8342006e281801b89e6187200cc009003307fc00ccc2b0033275400cc193003307c4618400980020026002800984b200266158009801e002600d8009954200261c3800980320026004801d93aa007601c801d89c2007602e801d853a007202ecaa500bb30ec02ec00100bb30f402ec31b00bb0a741ef4039800200e62a58039853a165200dc1ff0037001400dc2590037003c00dcc2b0037275400dc1fd0037205400dc32b00372f1400dc0090037006400dc47b003700e400dc399003730a400dc4d70037312400dc2850037025c00dc0690037068400dc1e9003730c400dc19f0037064400dcc3d0037009c00dc20704550066615801993aa00660048019989200660078019800a006612c80198002006600d80198032017624d805d89c201762a5805d8b2a068200cc005003330ac00cc815003330cc00cc00d003300e400cc01b00332a6c00cca91003309e400ccaa5003330ec00cc9d50033002400cc4d70033096400cc0010033017400cc85b00330064036cc2900db0a24036ca0500db06842ca405d9856017600d805d93aa0176004805d800201762a5805d8b2a068200dcc2b003707f400dc8150037275400dc0090037135c00dc0390037312400dc00f0037001400dc2590037000400dc399003730a400dc01b00bb126c02ec3dd00bb138402ec54b00bb13d402ec22300bb11ec02ecc3b00bb099402ec23f00bb08a402ec1eb00bb0b3c02ec22f00bb112c02ec3cd0961006e0ff801b800a006e007801b83fa006e615801b9866006e4ea801b8012006e01c801b9892006e40a801b8962006e195801b8732006e614801b89ae006e12c801b8002006e142801b812e006e034801b83d2006e618801b8362006e0fb801b8342006e328801b8322006e0ba801b804e006e61d801b8892006e194801b89c2006e595801b978e17ca006c07517910026002800984b2002607e80099892002661580098d1200260f880099862002633e800980720026007800993aa002600080098a0600260d0800984da0026132800984de00260ff8009986600260fb800980120036550800d95360036552800d869200361ef800d86de003613c800d9876003620c800d89d2003618e800d987a0036270800d8bd2003642d800d801a006e048801b83b2006e0e6801b81b6006e614801b8906006e0c8801b8b1a171a006c259001b0004006c019001b30a4006c12b001b01a4006c449001b003419840198d5600661358766801307f4004cc2b00132754004c00500130964004c0fd00133124004c689001307c4004cc31001307fc004c1f70013140c004c265001330cc004c26d00130684004c67d001300e4004c00f0013) (ReplayFast.packedGroup 6 0x30ac01bc689006f000401bc021006f306401bc869006f014c01bcc3b006f00dc02cc51b00b3311402cc62500b306ec02cc9d500b31bcc02cc55500b30a5c02cc15500b31f1402ccc2900b301ec02cc4d700b301a402cc1b700b304ac02cc31305bd00de61f8037800200de60c8037806e01664348059805e01661e680598ae6016661e8059880a0d3202bc00100af2cbc02bcc4503fd014e615805393a20e7a025c665052d00de01b804b987e012e0ff804b837230aa01cc18500730fe40c34037800200de5978037988a07fa019c49b09c100be000802f83c200be000802f985600be010802f988a00be0178033849e00ce4068033965e00ce0d08033855a00ce0f8803381e600ce1048033986200ce619803390ae00ce3cb80338f8a00ce13a80338d4200ce35980338d6200ce2018033823200ce614803387f200ce290803388d20e52017c02f00673114019c037006700e4019c0010067304c019c86900672cbc019c255006700cc61f4039988a00e6609834c806f30ac01bcc45006f304c01bc001006f201401bc869006f2cbc01bc54b006f00dc01ccbcf007330fc01cc37700731a2401cc6250073275401ccc3d007311ec01cc38702e500de622803798260d32019c56700672f3c019cbdb00670ff4019c21d09c100be0f18001800230fa006c099001900962f680259a420f4200fc7d90a99006622180198032110200ec44b003b3234221401b850e006e1ad801b89c6006e0c6801b827e006e1e4805880330fe4167400f825e003e091800f8256003e1f88c28801b080c006c10305c5002674880d2800f216c003cb9917a10016618800581de14c2000c001000b3044002cc4503fd00060008005988a07fa000c1ff00030064000c00d00030024000cc2b00032054000c9d500030014000c001000f07c4003cc31000f001c007c35d001f062c007c6f7001f0074007c47f001f167c007c3fb001f02f4007c4eb1879001e615800793aa001e00080078012001e0d68007800e003e0f8800f9862003e0fb800f800a003e3bc800f8f02003e3c1800f902a003e006800f89ae003e007801b84b2006e624801b8936006e132801b804a006e61e801b89a2006e00d801f850e007e1fa801f87d6007e00f802f896200be14b802f870e00be54d802f954a00be37b802f987600be23f802f8b3e00be1a8802f88ca00be05e802f8bca00be2ef802f847e00be045802f84d200be626802f888600be1b6802f81ae00be06a802f848600be20e802f827e00be24c8246803f08bc00fc3ad003f07ac00fca23003f0f7400fc1a31851006e132801b8936006e00e801b89c2006e258801b8656006e596801b86ea006e00183ac803330ac00cc9d50033003400cc009003306b400cc0050033000400cc3fd0033006400dcc490037006c00fcc3d003f281400fc595003f064c00fcc3103e1006e006801b8032006e624801a8033001400cc2590033002400cc1ad00330ff400cc077003330a400ccc2b0033205400cc9d50033135c00cc0070033003c00cc0010033126c00cc0250033138400ccc3d003313d400cc33505e10036003800d801200360d6800d9856003640a800d93aa0036002800d84b20036000800d81fa0036344800d855a00360f881de800f07fc003c005000f0964003c009000f06b4003c007001b33bc006c12f001b1834006cc3d001b30ac006c9d5001b0ff4006c077001b30a4006c2f1001b0004006c00f001b2814006c6ed001b1bbc006c815001b12c4006c00d0033135c00cc2130033133c00ccc3100332d3400ccb550033312400cc04b003311fc00cc3510033038c00ccb1f00331e4400cc77d00330ebc00cc5df010d0036000800d800a003612c800d801200360fe800d800e0036677800d87fa0036377800d9856003640a800d93aa0036195800d9762003636d800d835a003603b800d9852003635b800d825e0036306800d987a0036178800d831a0036502800d88c60036376800d9866003607e800d80c60036344800d8cf200360068019855a00660f88019989200660798019869a006661880198b7e00660fb801987c2006627b80198032007e30e801f883a007e24c801f8282007e49084fa80331bb400ccb2700331df400cc06b003311cc00cc5e5003314e4151400783fe001e00380199866006200dcc2b0037002400dc1ad0037205400dc9d50037000400dc36f0037062c00dc1f1186100660008019800a006612c8019985600660048019801a006640a801993aa00660f88019986200665a68019914200660c9801986ba00661ec80198dee006600e8019858e00661fd8019817a00662758c3c801b2054006c9d5001b0d5c006c1ad001b03f4006c689001b0ab4006c1f1001b03cc006cc31001b2d34006c193001b0d74006c387001b2a84006ca9b001b1b8c006c033001b2e74006c00d003302cc00cc0370033050c00cc10b0033043c00cc0b7003302ec00cc2830033041400cca43091d0036552800d98760036550801a800f07fc003c005000f0ff4003c009000f003c003c1fd000f30ac003c815000f2754003c005000f0004003c007001b003400cc1f1003330c400cc01d003306b400cc74300331cc400c401d835a007637b801d89fa119200cc8150033135c00ccc330033096400cc001003312c400cc32b0033007400ccb550033)))) (q (q (ReplayFast.packedGroup 6 0x186616806199d6018661580618cfa01864ea806188f6018611f806183e2018661880618a5601866148061850e01865df806180c2031e2ea80c7870e00c2062cc2b018b0314063c1a7018f26f402240c583a630aa015cc2d005730cc015c1510057063c015c0710057045c015c39b005706cc015c093005700ac062c0a7018b14742424089866e022200fc01f0e0102fe61580bf8abe02fe4ed80bf8e0202fe243854c81771c1405dccd50e0d02e63fd832e816f217c05bc85700fd02d643c80b590ea01fa059cc11187d02c661680b1985602c62c380b1897202c627380b18c5a148a057cc2b015f205419c40a9985602a640a80a993b602a655280a98abe02a624680a9818e1532053cc2b014f1ffc2f140a58146029604f80a598560296022847e81430cec050c3110219026e23f809b85020d4204cc53501330e9408c4097863230f204acc2d012b1644046cc3f011b30b4046ca07067d02265eb808999d62f62043cb2d010f28445e74081965a02065088bd480d727f4158405f9fea017e7f6805fa01e06d202ed00d00bb402c02ec5751fd901562ea8055879201561e0821a80a700dc029c87118590076209801d87820072027c12b009f01bc18a400f988a003e027800f801e014e62480539856014e01b8053985a014e33d8053881e014e0f880539862014e0468870809f3114027c00f009f3124027cc07009f0224027cc2b009f00dc027cc2d009f19ec027c40f009f06b4027cc95009f013c029ca9100a72a94029ca9b00a71b8c029c6ef00a71bdc029cc3b00a7014c02ac1f100ab0a9c02ac8b500ab30c402ac5bf00ab198c02acb4d00ab30f402ac50900ab12a402ac06b00ab0a2c02ac1b100ab04ac02ac08700ab188402ac27b00ab0a1c02ac07900ab020402acb2d179d014e6228053980e014e6158053806e014e61680538cf6014e61f805393aa014e0dd80538a9a014e2cf80538482014e2e280538cae014e2c58320809f103c027c00f009f3124027cc2b009f3114027cc07009f0154027c037009f30b4027c67b009f30fc027c9d5009f00c4027c241009f0114027c155009f21c4027cb2d038501162db85a88037157c2f7400f801e006e61881f0801f30ac007cc45001f304c007c037001f30b4007cc3f001f2824007c9d5001f0424007c23f001f21c4007c05f001f0224007c67b001f103c007c00f0037068400dc29b00370a9c00dc04f003707dc00dc4b90037079400dcc3b003730a400dc299003704ac00dc661003730f400dc01b008b0c7c022c13f008b0114029c11900a730cc029c15d00a71884029c39700a7009c043400f881e003e01b800f985a003e622800f9826003e615800f987e003e4ea800f812a003e1c0800f85d6003e61e800f9856003e01b800f985a003e504800f90e2003e02e800f988a003e007805393aa014e6098053881e014e14d80538542014e1478053854e014e1bc8053830a014e25180538962014e20580538812014e5e9805380a6025e1178097876a025e28981ea812b30ac04acc45012b304c04ac037012b30b404acc3f012b282404ac9d5012b042404ac871012b19ec04ac5c5012b01cc04acb2d012b11bc04ac071012b24fc04acc3d012b0a9c04ac1b902490216616808581ae021607380858b5e02163a282ca80bf311402fc05f010b307c61f405f881e017e042805f8efe017e615805f806e017e616805f8cf6017e622805f919a017e150805f83e2017e153805f9862017e448805f9126017e61f805f93aa017e504805f8aee017e2d3805f847e017e045805f812a017e165805f80e6017e2be805f81ce017e1b3805f898a017e1f2805f870e017e550805f8de6017e02f809789c61d9a04acc2b012b15e404ac3070b650236603817081133114044c089011b304c046c037011b30b4046c871011b07c4046cc31011b1164046cc2b011b19ec046c40f011b0854046c2a1011b30fc046cc45011b2754046ca0906f9022622c8089806e02266168089985602262078089988a022661f8089983e02264ea8089811a02261fe808985420222046c1f1011b30c4046c459011b3114046cc3f011b307c046cc2b011b0d74046c5051891014e6158053806e014e61680538cf6014e426805281133114044c32b011317841ef407780e614ea022c049008b011403bc03700ef30b403bca1300ef00dc03bcc2d00ef08ec03bc077011306cc0434029805200b2043cc2b010f00dc043cc2d010f19ec043c489010f173432d4079850e01e61fe839c80d730b4035cc2b00d730a4035c5c100d71624035c06b00f30c4403cc32f00f311fc03cc0b500f3031403c408590d60216432807f800230b203bc07100ef16440c3402b805608b203acc3d00eb284c2444073985a01ce50880738b8a1222036cc2d00db27f4172406b985a01ae2c484e480cf28441f440658b0e01962e0833a80c730a4031c09300c704ac2804061850e018656d806195b215ba02ec06f00bb30a402ec67b0a81016605f8059819a055202bc55500af00f46144053910e18d201bc40f006d012e0988680806f0a9401bc2a1006f30fc01bcc2b006f07fc01bcc45006f275401bc001006f2cbc01bc03700971a24025c02100973064025c86900971aa4025c7c5009707c4025c04b186100de01b80538a2a014e01781fe806f015c01bcc3f006f) (q (ReplayFast.packedGroup 6 0x3114000c001006f00dc024c65d009100060008055965e015662281fe806f07c401bc1ff006f00dc02ac055010b08d4042cc31010b0a1c042c001010b3114042c7f3010b0824042c0db010b30ac042c021010b0684042c2ad010b1974042c0fd010b13c4042cc3f010b0654042c0a7010b0844042c2a90a15001661880058ffa0012032c065185901fe0d0861c80f72754315406190a6018642c807e80b30e1c02cc3cd0655012602c80498002012661580499016012661f804998fe012602480619412018606c806181a6018603480618a2a01861da806183c6018627083fc80b3068402cc03700b3000402cc24b00b307c402cc0db00b3197c02a4049985a01260008049805e012607e804989e201260308049987e01266158049841a012661d804980420126614804982fe0126042804981860126066804980d2012624f8049816a012602c804981ae01263e280498122012603d8049822a012602480bc81870004061cc2b01870084061cc3f018727d4061ca010187030c076c1f11861039661580e5814e11aa071c28701c71004071c529019903860d483d281bf0f2416240db9862036e00080db965e036e10a8c2a81870004061c7f3018703f4061c4f10c0502f6095831280ab015405ecc4503fd0156017805580aa02f600080bd986202f661980bd8f2e02f63f980bd965e02f63e280bd804230aa02ac0db00ab02d402ac0bd00ab030c02acc3d00ab0a1c02ac65d00ab000402acb2f00ab015406640db83fe311202ecff300b9021607e808589e211fa00ec01d0109034e50480cc81a300bc5e840cf805e2f52066c02f179d03260178bd2817f02fc62240c7805e17f2012c0251889010e684804280ef2a842ce404b805e01da01cc04b0071018e2e08062810300bc040406b805e01aa002c0ed000901ce017807280db00bc03640c38c8a000205ec647000102de0178610816b09840004089805e0b2a034c02f17b5010e615804396aa010e02286028057103c015c069005707fc015cc450057303c015c001005730b4015c043005730ac015cb2d005700ac044c02f011330fc044c9d5011319f42fe4069808601a6597806983fe311202aca05187d014e01080538002014e61680538b6e014e6228053808a014e4e184c480570084015c001005730b4015c5c1005730a4015c1ff00573114015cc0f005716dc015ccdf005707c4015cc3100570de4015c043005702f4015c0930057103c015cc3f00570154015c02b00a72754029ca0900a730f4029cc4900a71314029c5a700a711ec029c29100a7035c029c0e700a704ac029c02f00a70004029c2cb00a701c4029c40f00a707fc029cc4500a7303c029c37900a72754029c4b100a707c4029cc3100a730b4029cc9500a7010c029c1fd00a71164029c1e900a7006c029c1b100a70ecc029c35100a7007c029c2cd00a717b4029c1ad00a71e0c029cb1d00a70994029c13300a716bc029c4bf0759010e0ff80428043170c0104049805e0126038804980d2011e616804794121762010c0211859010e6158043988a010e60780439542010e0188c3e805f00bc021c0490087011c021c04300a7103c029c0b700a730cc029c01d00a70004029c0530113031c044c2090113341c044c0b5011308e4044c1ff011307c4044c1dd01130324044cc2b011330c4044c1a101130854044c60d01131974044c2ad011330f4044c55d011330fc044c0fd011313c4044ca05011330ec044c35d0113084c044c36d189100be061802f816e00be619802f803a00be000802f80a600be063802f841200be683802f816a00be11c802f83e200be01780899856022661880898342022610a80898112033615680cd9852033627880cd8aaa0e42044c0690111030e00e80c38002030e0108c2a805f02dc017cc33005f02d4017c151005f0074017c001005f031c017c209005f341c017c239005f07fc017c1f1005f0744017c1dd005f30ac017cc31005f08b4017c187005f0854017c0c3005d032661580c983fe032600e80c98002032668380c9837230fa063c1ff18890226098847880c30004297401d985600760ff801d985a007600e80619892018661f80618cfa01865ff8061988a01864ea8061848201866758061893e01865138061808a018603080898112031e5bc80c7965a031e0f880c78c0630c2044c01d01133124044cc3f01132ffc044c35d011307c46184061987e018600e8061989201865ff8061988a01864ea8061832601860f88c3080ab30fc02ac67d00ab275416e402b969a00ae61f802b97fe00ae615802b93aa00ae0838380803b068400ec0b5003b30b400ec1f1003b30c400ecc2b003b30fc00ec1ff003b311400ec9d5003b19f400ec52b003b30a400ec12b003b304400ec239003b0074015c2dd0057198461e401d83fe0076622801d8472007605b801d816a0076616801d90ee007661f801d98220076675801d9856007633e801d93aa007623d801d847e0076030801d81120076596801d88b200760f8801d98620076295801d98520076095801d98660076286801d8cc2007661e801d8556007661d801d80aa007600e802b853200ae1f7802a811307c4044cc31011330ac044cc3301130994044c183011300c4044c38701130854044c01901130bfc044c0890a25018661f806183fe018662280619822) (ReplayFast.packedGroup 6 0x14020c7df008302cc5c5401b81de006e615801b800e006e0fe801b8096006e624801b8ffe006e566801b95c6006e139801b803601060f8832480372ba400dcc3d00370acc00dc31b00372b3400dcae3003709cc00dc16300370a1c00dc50d003730ac00dc7ff003701cc00dc10500372cb400dc9cd003701c400dc7450037038400dc751003702bc00dc0590037025c00dc3090037015c00dc0bb003700fc00dc0410037023c00d40078096001e62480079856001e28680078ffe001e0038051815601460d080518162014661480518192014605b8051815e01460538051987a014661d805186360146159805181a201461ef805180a2039607680e58266039607280f5965a03d60aa80f58fa603d60b18b8a80d301a406fcc11187d034661e80d1850e03461fd80d181a2037e0848c3e81a30474068c82f0099033e02280cf96aa033e4e180cf8ffe033e24680cf9a42014a064cc2b01931ffc064c007019305a4064c0450193270c064c151019302ac064c3bd019330ec064c55b01931544064c89d01930324067c0cf01a330f4068c10b01a3036c068c2fd0261033e61580cf808a033e4e180cf82a2033e02b8062819330ac064c7ff0193001c064c16901930114064c9c301930544064c0ab01930ef4064cc3b0193015c064c119019330f403140b9985602e605c80c9939a0b1a05fc9c302a102ae61580ab81fe30fa026c0d1009b3484064401b954a006e61d801b8ffe006e143801b959a006e09b801b80ee006e00d804d809a037a003cc2b000f001c055c0ff187d020669080be800f0434003c0a3000f02ac003c89f000f340c003c1fd000f012c003cc49000f30ac003c50d000f01b4003c049000f051c003cc29000f001c040c24d01030ff4040c081019f0274067cc11187d0276036809d8232027661e809d81560276086809d814602760a3809d80420276049809d80920276614809d8246027608f809d80e20276077809d97320276286809d8ffe0276034809d96560276067809d813a03d62d280f581ea04862af8121803604860d681218f06048661d81218242049e09a8480813b03bc04ec6cf013b0e2c04ec273013b09e404ec92d013b127404ec09d093103d638080f5824e006a067c459019f0e1c067caa5019f2ddc067caa1019f2a44067c2c5019f30ec067c279019f084c067c411019f112c067c3dd059d02061fe80818232020661e80818126020603880818ffe02065dd808195b60206566808195c602063a280818ea202061398081826e02061a280818176020630780818036020661d8081870e02060908081826a020610982f2800f02ac003c10d000f028c003c147000f01b4003c7ff000f001c040c16301032b34040cae301031d14040c7510103033c040c273010304dc040c0bb01031804040cb6d010307c42534007800e02066908166800f0434003404b9856012e025808181fe30fa025c13d009730ac025cbfd00972e44025cb4d00972284025c7ff009705b4025c0a7009711fc025c1550097019c025c04b0103051c040c07101032cb4040c46f0103020407ac21501eb0a5c07ac06901eb2e2c07ac90901eb14cc07ac94701eb03d40b7c3fd02df114c0b7c38702df2c640b7cc3b02df30a40b7cc3d02df05ac0b7c30102df14b40b7c21302df2b340b7c17b02df01dc1b4416d985605b65fe816d827a05b63ff816d820a0572070c07101c30a1c070c0e102d7068423b40e1850e038608c80e195b603863a280e1987a03860708136827b30ac09ec9d5187d012609e8049809205ae08981328143126c1054051823a01462a580a0804f009c02840cf821a033e5cc80ce806f312401bc495006f097401b407b987e01ee087807a80cb2cbc032cc4503fd011e0f88606800b001410f40018002011a024c00100c9010e0218048803f007c02440a5814a0122062c0c50091019e0338048815302a402440bf817e0122058c0010161012e000804a818f000406340a180020282069c0d3009102560008094811b00040464045808a01220b4c17d009101ce000807280c7018c02440818102012203cc0790091021e043804880db0004036401d80020072035c06b0091015602a8204827304e4024416783ce01220b0c293009102de00080b682bf0004176415d870201220adc6210091037606e804882b300042ec4157860e012202dc05b009105462a68048829f101c024414b88be01220a3c0010a49051625c80488287103402441418002115a09fc197009104f600084e682670f540244131861a0122096c00105d1022600080888253000416841238b02012208fc5790091047600084b482331644024411584820122089ca110091043e5038048821b27f4024410b94260122084ca090091041e2c38048820b1714024410390aa012207fc67d009103f666f804881f716dc02440f98b820122078c643009103be317804881db189c02440e399ce012206dc001091503660008488817330ac05cc3650171035e02480d7987e035e2e280d78b6e035e1608044805301c4014c029018503360248a0881870124061c071018716440c740bd81ae0a0205ac649187d0246024809187fa038a03ac00100eb012403ac07100eb01bc03a400f83fe003a042c049010b30ac042c9d5081901560008e24809330b4000403784e212ca000c1ff0003))) (q (ReplayFast.packedGroup 6 0x2a4401dc5d7004500de0fc832a80532b34014cae3005300bc014c137005300a401bc5a1041d00a63798022804b034c61f401d9892007613280a0802f00a400bcc3f002f30ac00bc9d5002f127c00bccf9002f00dc00bc025002f026c00bc0d5002f16c400bc351002f02f400bc27f002f167c00bc27d002f2a9400bcc3b002f084c00bca91002f005c00ec01d007704e401dc5d70075005e67c8017987e005e6158017810a005e614801783fa005e62480178a1a005e55280179876005e11480178112005e67c8017802e00f6550803d870e00f61fe803d889600f603b803d8bba00f620e803d8e1200f639a803d8ea2126201dccf9007700bc01140378dee00de379803799f200de011802e805330fc08440238052008e54d80239522008e01680238492008e0118037850e00de1fe80378ece00de2e38037810e00de13c8037880200de0488037986600de61e803783e200de5b6803780f200de0858037876a00de0888037985600de1238037810600de01b803b87b600ee113803b81d600ee094803b81fa057a011ca9b00472a44011c02d004700a4011c023007707f401dc709007730fc01dc10f007700f401dc5150077143401dcc4900772ba401dc09900771d9c01dc083007500f661f803d804600f6016803d834200f60a5803d89fa023201dcc3f0077043c01dc1f1007730ac01dcc310077275401dc0ff0077056401dc4d10077036c01dc6010077041401dc0e70077010c253403781e600de1f1803784c60302011caa5004730ec011caa1004730f4011c31b004700a4011c387004730ac011c023006f1c2401bc1a9006f175401bcc49006f30fc01bc9d5006f03fc01bc109006f167c01bc0a505cd008e6158023987a008e2aa80239852008e0148023804601ba016c029005b041c016c119005b01c4011caa5004730ec011cc29004730f4011c2b300470c6c011c387004700b4011c03f0047008c01bc08f006f100401bc5ab012d008e55280239876008e6148023987a008e1598023805a008e011812a805b00f4016c03b0e1100a600b8029988a07fa00bc017005d00964e680a4803730ac00dc0ff0375005e61f80179822005e55080178036005e28a8017870e005e17f8017802e009611f80258296009604a8c3c80371b9c00dcc3f0037042400dcc11003730ac00dc0ff0037275400dc47f0037029400dc47b0037127c00dc151003702f400dc27f0037022c00dc07d0037013400dc13f01b5001661580058ffe00160fe8005800a006e61d801b93b6006e2af801b954a006e0a8801b80ce006e61f801b9822006e07f801b810a006e062801b825a006e23d801b9852006e5cc801b80e2006e4b6801b805a006e0ab801b8d921692003cc2b000f1ffc003c9db000f157c003c151000f2a94003c025000f02a4003ccef010100166158005800a001e07f8c3e800b0014003c109187d00160038005814e001661580058ffe001608e800581b200160a3800581de00160b2800580e2001659680058aaa00166148005800a006e0b5801b81660242002cc2b000b1ffc002c007000b0474002c0ef000b0594002c555000b30a4002c0a7000b051c002c01b0009005e0d0836e800f001c00bc109187d001e00b80079856001e07c80079852001e07e80078052001e5cc800780da001e0388007800e00de01680378ea20132003cc2b000f03f4003c06d000f01c4003c0ef000f2e64003c017000f04bc003c0f9000f30a4003c021000f024c003c3fd000f0934003c15b000f0be4003c097000f001c01bc735006f132c01bc333108d00a600b8029985600a601480378de600de0ff80ce802f30ac00bc0fd002f041400bc04b002f312400bc50d002f1ffc00bc041002f005c01bc06d006f036c01bc365006f011401bc029006f270c01bcb55006f068401bc1ff006f033c01bc6e7006f012401bc03700a30a1c028c04d00a320dc028c82f0fd901260d0804987fa00de06f8594805b0684016c12b005b11dc016c2f9005b0a1c02640179856005e07c80179852005e020801781fa005e0fe80178096005e62480178a1a005e3ff801780e2005e0788017802e00b6070802d805200b65cc802d809a00b6126802d87fa00b60b5802d800e00b6034802d9a4200b661f802d813a00b62ef802d944204ea014cc2b00530414014c7ff00530d94014c0bf0089005e03880179856005e07c80179852005e020801781fa005e08280178126005e02580179892005e28680178ffe005e307801780ae005e30080178256005e124801780c6005e0d080178046005e0168017987a005e01480178572005e15d8017829e005e0ad80178186005e1678017850e005e1f78017809a005e08b8017876a005e5cb80179732005e1e080178086005e0ff8017819e005e54d80179542005e3738017848e005e0a680178886005e01b80178f42005e24b801781d2005e00b81008083042461f400598560016003800583fa001602580059892001628680058ffe001604f8005814600160398005820a00160898005965a00164e680058092001605c8005823a0016034800582aa001602d8005985200165cb8005906e001600280418166010608c8041987a010618d804182460106043804187fa0106114804188f6010624f804180ee0106045804185ea04c2002cc2b000b1ffc002c6f3000b) (q (ReplayFast.packedGroup 6 0xac001c00500073254001c1f10007031c001c04d000730cc001cc310007024c001cc2900070f74001c15d00073124001c1a1003100061c180018002000e61f800393aa000e07f80038a2a000e40a800387fa000e0018015802a005e02c8017978a005e0d0850a802b30fc60840038002000e61f80038a2a000e1fe800396da009a000cc3f00033044000c015000330fc000c9d5000303fc000c8150003017c000c25b00030174000cbc5000311ec000c49f000308fc000c00100070134614400181960006117800181fe000628a80018002000e6198003902a000e1fe800383e2000e6188003969a000e6248003803a000e01980039446000e0178003965a000e02280038062000e06e80038006005e00b801f806a0a5200acc3f002b275400ac0ff002b145400ac001002b30cc00ac815002b0ff400acaa1002b306c00ac03d002b014c00ac05f002b096c00acc3d002b2f1400ac3e3002b127c00ac1f1002b30c400acb4d002b312400ac49b002b00cc00ac3ad002b2cb400ac371000500061268001802a000661d8001870600065528001987e000620780018042000607f80018002007e1c1801f802a007e61d801f93b6007e01d801f87fa007e0fe801f83e2007e057801f9862007e2af801f8286007e049801f877a007e614801f9762007e01c801f8256007e030801f83d2007e5a9801f803e01263e680498fb201263e98049835a012638180498696012607b804989ee012610c805080430e0c025400187fa00060008c3e802b008400ac03b002b0ff400ac049002b30a400ac135002901261c18049809a30fa010c383004330fc010c021009301346144027902a009e4ea802781fe009e0d080279822009e06680278b2a012a002c1f1000b001461840218a2a00860108027849a009e1c180278076009e1fe80278092009e0958027809e009e03f802782d6009e3308027872e009e0388027987a009e61f802781fe009e4ea8027821e009e60880278282009e10980278126009e17f8027804e07a2027c383009f0124027c24d009f04ac027c04f00c7198461e404f807a0e0a010c10300430e0c010c3fd00430944010c04900430684010c04f004304ac010cc3f004330f4010c14f0041014e4ea80539836017201dc03b00a70ff4029c51500a70684029cc3f00a703fc029405180a212b2029c45900a72054029cc3f00a72754029cc1100a7012c029c3bb00a72a84029c36f00a7014c08d404b93aa012e608805c802f005c1c14021821e012a006c0210019003e0078682802f30fc00bc01700c701a4031c10f00c7052c031c52700c730ec031c22900c70134614401780d2005e61f801783e2005e61880178ffa005e0318017969a005e00b806580be01964ea8c2a802f01a400b406380d6018e0348063987e018e28a806383e2018e61880638ffa018e031806580ca019e11b8067987e019e624806784ca019e033806d893601b63fe806d80c601b6615806d809a01b622c806d93aa01b6614806d89a201b602f806d845e01b61d6806d83d601b61c2806d871201b604783dc80d701a400bc017187d01a661f8c1080cf03fc615406380ba018e4ea8c2a80c32754030cc1100bf07fc258405d83fe0caa02cc1ff052d006e05a801a8033016400c400783fe001a02dc02f0009002e007800b8862002a02ac1c100a900fe00780ac806f003c347402183fe446a00dcc3d003740bc01b400183fe00060178001985600060108001988a000602680019852000600d8000805b304401f4001988a00064ea800180420006403800185f60006000802d8dee00b6379802d80e200b6016816a801f003c7d14059879215fa02bcc3300af3da402bc15303310106596804080a7043c61e405181c612f2026cc2b009b2754026c0ff0289005e00b804d81fe30aa019c2370065012e010815880930184024c1f1009330c4002403d987e00f607f803c808730fc021c9d5008703fc021cc3f0087301408a404197fa008a01fcb2f004500f661f803d983601ea01dc453188900e601c803b83e230c201cc061007307fc01ccc45000900de02e803780be00de2f382b4806308cc018c1a100630d2c018c14900630e3c018c44100630f1c018c03900630e1c018c05300e90096211802588ba00962ba8ff4804730ac011c1ff00473114011c025004700bc011cc3f00470424011c0d30047008c018c0ff00632754018c47b006300c401bc001006f01c401bc941006f30f401bc1b9024900c661f8031821200c607f803183fe00c6622803193aa00c60178031820a00c607d803185be14da012cca1004900a661f802981fe035a012cc45004b0094014c815185500962868025989200966158025988a009661f8025821200960178025848a009607f802593aa11f2011c023004b034c61f4023804600960ff8c44804700a4011c40f00472b6c011cacd00470a1c011c025004700bc011c03100470e1c011ca9100471754011c21f00473124011c023006f30fc01bc06b006f1d1401bc109006f30ac01bc0ff006f035c0004031985600c661f803183fe00c2014c23f00530584014cc3d00530c6c014cc3f005330ec014c1090053273c014c47b005303fc6154025804a00a662281fe804b06a4012c1ad004b00bc012c025005330fc014cc2b00532054014c9d5005300a401bc0370077) (ReplayFast.packedGroup 4 0x600060008c2a80070e0c001c003000b30ac002c9d5187d000e0018005870600160f8800580b630c2001c0070007001400140078706001e0168c3e800b0e0c002cb2d000b008c002cc11187d000e61f800380060016793800583e200167b480059daa0016619800582a6001600980059e6e001679f8005882e001601f8005986200161c680059bf2001661580058726001602a8005801200167638005865a00167998005882a001601b8005802200160058005804a00167488005846200160fe80059d420016754800580ae001600780058706001602680059852001609580059856001607f8005902a00166088005a256001685c800582ba0016063800581f600160038005800a0036015800d987600367fe800d801a0056330801a800f143400a40038706000e60880038046000e22c8003802a000e615800383e2000e618800383fa000e00380039876000e2868002802b312400acc2b002b0e0c00acc3f002b301400ac001002b205400ac043002b275400ac0ff002b010400ac109002b00a4023400580020016001800588b200160118005870600166088c3e80070004001c02f000730fc001c0ff00070424001c383000700b4001cc1100072754001c023000711ec001cb2d000708fc001c8150007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000000002000000000000020001000000020220200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000002000000000000020001000000020220200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000000002000000000000020001000000020220200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 53, 57, 65, 96, 113, 169, 253] 0x2000000000000000000002000000000000020001000000020220200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
