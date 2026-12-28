import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11718f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11d80a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf3de0258)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e638c59873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdbdb035e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10ce12266)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcd593242)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe65c5250)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x116e2626c)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2644a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x1622a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da394568a5)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x11161b434)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x114a27)) (.fork (leaf 0x1b22644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd4da2246)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x106e06262)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12a8a4)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xb5563234)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x11e635270)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11e88c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf85e925a)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744a88d) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12689c)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3545a895)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x134838)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3945686d)) (.fork (leaf 0x10d197) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd159b244)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e00260)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x129822)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xb155b2b4)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x11a62d26e)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744a815) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x107151) (leaf 0x120890)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xfedf625e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xe35bf37c)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x11462126a)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62744d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd85a9248)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec59893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x108175) (leaf 0x109e0c416)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7c881)) (.fork (leaf 0x1c629451883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12b8a6)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb956b236)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x12263d272)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc05792f0)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x5d03a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xf5de4258)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdcdb2362)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3345688d)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x10de14266)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcf597242)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1422741081d)) (.fork (leaf 0x1822c456891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe75c7250)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1d239c728e3)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x13623445883) (leaf 0x11862926c)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758730c)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021c436851) (leaf 0xfcdf23e2)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe25bd24e)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc5a8b3)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x1358ba)) (leaf 0x1141dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd65a5348)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda19426845)) (.fork (leaf 0x1e62d459893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x108e0a264)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x102169) (leaf 0xee5d5254)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11b806)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x11218d) (leaf 0x139842)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 17 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(bitC h 5 1 2 (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2402803004003004)) (.fork (leaf 0x1111a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12e8ac)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xdfdb824c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c4e89b)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x110619430)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722644b889) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd2d9e33a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105603262)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xea5cd252)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xb355f2bc)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x11c63126e)) (leaf 0x3c43c8750e61c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩,(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239c72869)) (.fork (leaf 0x111195) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xcb58f240)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61d439833) (leaf 0xffdf825e)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe45c1380)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x11562326a)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d81b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12581a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x10ae0e41a)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf1ddc256)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xbc5712e0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x10d18f) (leaf 0x13a8c4)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 7 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbf57723a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5a034)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf4de2258)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdc5b1360)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2e45b897) (leaf 0x63e))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613266)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xce595242)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x1025fd260)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x11762744c)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfc5f13e0)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12781e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x111e1c436)) (leaf 0x10f1dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1181ef)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd5da4246)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x132834)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1422744c821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xed5d3254)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xb6565234)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x10e18d) (leaf 0x11f637270)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 7 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc357f23c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf95eb25a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdf5b724c)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b897)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x10fe18268)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd1d9c336)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x10e1b1) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x131832)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4c821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe95cb252)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xb255d2b8)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x11b62f26e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee1d439853) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe3dc037e)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x114e2226a)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10815f) (leaf 0xd95ab248)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10a60d418)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x5)) (.fork (leaf 0x1c62ac51883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xf0dda256)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0xba56d236)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x12363f272)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c63867)) (.fork (leaf 0x16224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc157b2f4)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x72064)) (.fork (leaf 0x1ca2d452825) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf75e725a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x143856))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdd5b3364)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2d44e895)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x10e615266)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122894)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xda19416825)) (.fork (leaf 0x1e22c456891) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1035ff260)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14227c4e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x1ee3cc738e3)) (leaf 0x10e1b9)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13783e)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc8589310)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150870))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x12f8ae)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x20220430841) (leaf 0x113e2026a)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141852))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x124898)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xde19c27847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x10960b414)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc778bf)) (.fork (leaf 0x340380600a113826048020) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x107169) (leaf 0xeedd63aa)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8569236)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x12163b272)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef25c)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144858))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe05b924c)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c5d89b)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x102a03) (leaf 0x110e1a432)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10d1ef)) (.fork (leaf 0x1422644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123896)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d459893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04406)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822844f821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xeb5cf252)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xb4561234)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1388c0)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2644b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x121812)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1005f93f0)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14685c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1288a0)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba36c668cb)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13683c)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdb5af24a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1338b6)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12c828)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbd5732e4)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x11218f) (leaf 0x125643274)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(bitC h 6 1 2 (by decide)),(inc h 33 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11d88a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5702e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf45e1258)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdc5b124a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x10ce12422)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcdd94242)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x152874))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x101dfc260)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ba36c6a8d3)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x19226444809) (leaf 0x11762726c)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc658523e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12620c09803)) (.fork (leaf 0x1722a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xfbdf03de)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba372)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3945a8a5)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c268)) (leaf 0x3b83f0700dd1a83304e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161ef)) (.fork (leaf 0x1722844c889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd55a3246)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d459893) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x107607262)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xecdd2254)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb5d64234)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11ee36270)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 7 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc2d7e23c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x79072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf8dea25a)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744681d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdedb624c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1be35c4f897)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1348b8)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x115197) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd1d9c244)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xde19c17827)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x154878))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e003fe)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e821) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1298a2)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x109151) (leaf 0xc9d8c240)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xfedf63ea)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xe3dc024e)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668c5)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x114621440)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xd8daa248)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10c175) (leaf 0x10a60d264)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023e470881)) (.fork (leaf 0x1c629c51883) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf05d9256)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x122e3e272)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3a473867)) (.fork (leaf 0x14224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc0d7a2f2)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x6a054)) (.fork (leaf 0x16a2b452825) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12d8aa)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdd5b324a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be33c4f88f)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x10de14426)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122814)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c456831) (leaf 0x153876))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe75c738c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc728e3)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0x19623445883) (leaf 0x118e2a26c)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2844f897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe24e)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2ec5a8b3)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x20220438841) (leaf 0x11361f26a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023c4768e9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x124818)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc598a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x10960b264)) (leaf 0x1be3746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x105169) (leaf 0xee5d53a8)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xb7d68236)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x11318d) (leaf 0x1398c2)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(bitC h 5 1 3 (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce38c53867)) (.fork (leaf 0x13625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdfdb836e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x17e2ec4f89b)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x110e1a268)) (leaf 0x1ba36c4e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1b22644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x123816)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04262)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xeadce252)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x11a804)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x138840)) (leaf 0x1111e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩,(bitC h 48 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2644b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcbd9031e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf83ee)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128820)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x13224444809) (leaf 0x115623444)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17627c4d893) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12589a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x133836)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x87)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf25dd256)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbcd722e2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x11018f) (leaf 0x124e42274)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(inc h 33 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3a473867)) (.fork (leaf 0x16224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbfd782ee)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xf55e3258)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdcdb224a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba3344e88d)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x106a0b) (leaf 0x10d613424)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xced96242)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622b454831) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1025fd3f8)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe6dc638a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x117e2826c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xfcdf225c)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12789e)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x13583a)) (leaf 0x1121dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd5da4346)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba15426845)) (.fork (leaf 0x1762d459833) (leaf 0x1568fc))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1328b4)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xeddd4254)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xb6d66234)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x10f18d) (leaf 0x11fe38270)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 28 0 (by decide))⟩,(bitC h 45 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x12e82c)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdf5b736c)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x14227c4e89b)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x110619268)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd259d338)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x620bc1682b)) (.fork (leaf 0x1101b1) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1318b2)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe9dcc252)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x11be3026e)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x10e195) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x151872))) (.fork (.fork (leaf 0xf61d439853) (leaf 0xff5f73ec)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe45c124e)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be35c678c7)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x114e22442)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x10915f) (leaf 0xd9dac248)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10ae0e264)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xf15db256)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0xbbd702de)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13a844)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c53867)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x11e80c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x73066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf7de825a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744d895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12681c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ba3544e895)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da394668ad)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd0d9a244)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x15a29416825)) (.fork (leaf 0x1622b448831) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023e4748b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe7dc838e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xb0d5a2b2)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1378be)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x106151) (leaf 0x120810)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfe5f525e)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4781f) (leaf 0x14585a))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe35bf24e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x113e2043e)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762744d893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd7da8248)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x109e0c264)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1101a1) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10a169) (leaf 0x12b826)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xba1442684b) (leaf 0xb8d6a236)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x121e3c272)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef3dc)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe05b9370)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2d4568a5)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x10c17b) (leaf 0x11161b268)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1121ef)) (.fork (leaf 0x1722644a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd45a1246)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459833) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x106605262)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12a824)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xb4d62234)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x11de34270)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(bitC h 60 0 5 (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x121892)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x130830)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe5dc4250)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be36c678cb)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1368bc)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdbdb024a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2bb))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x10c611266)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12c8a8)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbdd742e6)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x11518f) (leaf 0x125643484)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(bitC h 6 1 4 (by decide)),(prev h 33 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c121e4c32916050f1e1948b0081eb03d457d43c581ea2be21e1c0f515ed0f0607a8af4877f03d4579433186622b721dec33115b50eee1988ad887730cc456b43b786622b521dac00b15990ece1af8a7487630d7c53943af86be29c21d6c35f14dd0eae19d8a5286930d2452143a9869229021a5c34b14690dde1a58a32866b28941bb8335142d0e9e1bb8a12874b23ec22743a391ee10d21d0c8fb07ed0e7e47b83e2839323e40e440df91ea037a0dcc1b90c9e24321cdc42f0b010e3e0f182fc871b135c26c891e8717243432488350ff902b605688fe87132fa40008bea87072b7c2858ae086c7017402b434d9202150429f86a903fa0f8401588fc804707fc01182068687240429f89850a790d065258a4d066f10c4482433195a20bdc56940f595de2bc4079c90301e603d44838515121d0cb656f894f15c10cae5858115822a240a194cafd06062bfa044c47901122422053cabd15762a3c4a48a9081472a940518aa68017002c55b8aa5154e0534005834f06be2adc0538a6514ea2a1c005835f06762adc0538ab9153a2a7c5478a91150629cc1c18a62829b29e44a38a7a814f2a9c5528a5b12822972005c389014e0d7c53b834f14d20d3452c834914920534195832d06620cdc194800b1b0636044ec400b8016279a194c32913e90cde1a089fe86630cdc506432d86622872195c32b145905361a18a3a814f0d7c1a7833b06920d2c5458a8d14f229ec53a8a6514ce296c52e8a55148628d40538335065a285450b8a11140a053450140a7944a287c51080a706c50e261af834f06762a845518a8f15220de45438a7514ce0e0e5298a4b127a29321bcca91151e29e44a28a7a86ef0ddc50082e314050dde1968a0486c712c447f435f94d60bfc536434f86760d3452b433b869e0d7c19d8335065a289c5148a21142a285c5088a050296280a1afc34b146d0d3e1a48a44869b0d341a5834314710d361a48a46869728bc0018a30869328f41728a3e86870cac19d8a2a86570cc41958a1a86630cdc1988a0a866f0d0419b89fc86830d041a18d811afe275a1a1c00b13c90d0619489f286770cac19a8a1886570cc41958a0886630cdc19889fa866f0cdc19d8d7f1afa275219dc00b13c50cde19489f0866b0cac1968a0686570cc419589f886630cc419a8d7d1af6274a19ac00b13c10cc619489ee865b0cac4fb832d066235e46bb89ce8663002c4ee432d865227aa195c32b065a35ec6bc89d0865b002c4ef432b93da0ca647c89e8801723d44ed40098012260c0054327801226040054313801225fc0054311801225f4005430f801225d40054007801225940054005800a24bc0034303800a24b400342ff800a24ac0034003800a24a400340018002249c00142f78002249400142e58002248c00142e38002248400142e191f623dc48d42df91f223d448c42dd91ee23ec48b42d791ea23e448a42d5801623cc00442d391d6002a168c8e900150b3e472800a8587238c00542c191a2002a15dc8cf00150ade466800a856b232c00542b390e2002a156c86f00150aa6436800a854f21a400542a190ce002a14fc7c500150a163e1800a84ff19f4003427d8cf6001a13dc679000d09b633b800684d719d400342698ce6001a12dc671000d0956337800684a719b400342458cd6001a11ec63b0005088e31c8002842b18dc00542138c6a002a106c6330015082e317800a841318b400541f78a56001a0f4c529000d077e293800683bb149400341db8a46001a0ecc521000d075e28f800683ab147400341d38a36001a0e8c4f30005073e2338006839b119400341c788c6001a0e2c461000d06ee22f80068367117400341b188b6001a0d6c459000d06ae22b8006834f115400341a1883a000a0cfc41b0005067620c80028337105c0014199882a001a0cbc413000d065620880068327103c0034187881a001a0bdc40b000d05d6204800682df101c003416d880a001a0b5c403000d05961e8800282c70f3c0014151879a000a0a7c3cb000505361e4800282970f1c0014135800e0f140024131800e0f0c002412d800e0f04002412b800e0efc002411b800e0ef4002410d800e0eec002410780060ee4000410580060edc000410380060ed4000410180060ecc00040ff80060ec400040fd80060ebc00040fb80120e9c00540f9874a002207bc3a1001103be1c6800881db0e2c00440e587120022070c32d0011036e194800881b30c9c00440d784fe002206ac27d0011034e13d8008819b077c00240b183ba0012052c1db0009027e0ec800481370754002409983a60012049c1d1000902460e78004811f067c000408d8336000203fc199000101f60cb800080f7065400040798326002203bc105000901d6081800480e703fc002407181f20012037c0db000101b606c800080b3035c000405580fa0012029c07b0009014603b8004809f01d4002404d80e60012025c071000901260378004808f01b4002404380aa0002020c053000100fe0288000807b013c000403b809a000201cc04b000100ce02480008063011c000402580860012011c03d000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b145638abd1576029c2d0814d158a029c55d8abd158e134c47f8aa715562a541a58a79011229ea2d0c8fd017a23fc5528aab152a0d2c1d7ca79090e29ea0a6c5a1075e2a9c552814d075e2a9433b85a10cea0d2c54b8a7d075a12a419583a906ee18841d38a0f126a284233bc3af154a168447e8a91152a19d41a5414d951e2a540a6834a8ceb29e40428a7a8ce732742e58c9e83db07ac0f682d68ce3153c209466f8222240a31ec7b90d061b22057c0af11fd18863378a22875f0ebc55743b18762352230fc3b11a8d16861d78ab086570cac52744a98c7a297a247cc59043e316a218cb910b6a2e4a1facc9d0eaa327a1f2c00505bd0f4e5e7818517990ed65cf8ba117222e4c5c2896316f90eae62c86d718b50de62d08906863f216418f890e86bf03c415f434f840e24cc1014341836a091a01bc03707ea23fa19dc7510e9a247a151c4311225063e48681b506ce0a8a0c4c8df07c906160c28189031e240a0c4c61f11fd061648481850312241c31088fe828705140a182d68663112425f432d84ae1d544854329921a0a1c18282a281eb0b8c1e940a3920a15fc4d1857a814314042bb408b920e14442d785a480170cb4338832901ea0d24576833107560d04005833b069e0d7c5668abb159e29e41bc80a114f629e455e8abb14962934045848f11f902865298a67014629ec53c8abd1576296c52e80a1095223fa051ca7514c629cc5448a9d01462aca1a0c34115060ed40538a9887570ed405383ab153a2ad40058ace8ce3043c58a432d96522c9c3388b17065a2c62338c34915d20f141e683bd821e2c4a1a4c3bd0ce20ebc55a834907562a7a338cacb075e2abc5528aa715922af44a58aba875f0d2454d8a9906f20d2e19a8a7e86930cd41a08a84866b0ebc338867306920d2c33783348ce70cac52846718c7a2982337c66f11fe287c1fa8a208cdf287c01b8a208cdb2f6c0038bdc8a6730540028c1689af308c3478c24876733243da8cc6862b0c541d9890d1a32214468d43159202346418a8d1a876734641838d1a87630ec46a285f31a850ec648683b11a8a0da46a143b189ae244a193cd65064e359a004cd6d001235ba1d5c34115120ecc31e834f14c90d061d8834106560eaa1a0c63d14c50cae5258905149a0d0421988fc821f043c19589090a662c2a087c9011616043c488466b980e19a4604415582aa241a32ac905112e193e28485768c7b296c0358a5c8c772aec55e84eb09ca0b8231ccc5318ca319c62c8c5b189a25c4622463787ae127231ac2e105fe0b7a319c90d04b609143fb46318f3e1e7448f462f86d221cc1ad462d8b6216bc22a462b88521602313c57d12091896284857c8c1f1b7c170446988d20f5c1e9459f81e601ac2cf81548c1324343fe89b50ffd181647f81b1039a13022fec5fb0b7a12122bac575120917ee2e085c508a917de115822105bd057e0af8906871f244418d838e86d30da42f9890c86af0d5c489453b8a7624022fac90d000a21141734115822a14cc48445f3915224122f8c8ff098606ac2f7c4cf05c117ae18083091239179633387488947128c47e4037806e240a165c2c905960b7a2efc297052a0b5a0d5c8ff098606ac25f44e98e5a242a273c7f91219119e3a484670e7d138e27384e9123d138641b8833106220d417084e109c6247a2eecd011072340a2ecc78113390c1e18389108baf1eb43db891e8ba331ec38b8c7c8b9f15342a4891e8b9b152c2a8891e8b731a1c16e44d79a86351426b889b121516de2dc85b7123d172e3b2875f05c116a65a28b5a8b231d244c987428b1f1cd448544f5888a067422e4283850613d22c5c749132a1d1a2b9c829137220b2278c4f1120115c6297856d89fe13da2b4c75d123d14d669683111a5d119e0d884668a570a1c1ad4239847214a634187808a4f3404681883b107a0b82059c0b311fd112e3d9845c80d701ac22588fe8a4b31dc644452399a20c3c669451b9a9e146a290c97306b1147e2d489068a3b0a1c1a944b18962356228dc4b11aad14564198831123d13d61b3835a89e720ac48744f183be076c29b44d98a0a0b82240c1c509010b3668082cd1a05135e6a1836d1a8912f63b0891e8963354c1898d54894b129447f44ab936217e2252c4bf132e1302250c471093912363d78746890b1b44369891e890309ac170446784fe0b82226c8fd0c0e119a20ac415121501ae035844d120d0d561aa891288cf23f43cb84770939119617084550cb61b22219c0630866242a207c1e7081d095639f82550e89118e07882b888c3150c2a4841288bf199439f445d8e8e26ec3a2445b8282241a22cc5bb08a9115e36289b90d91115636a86cf05c1113e25088fc886b0a2c218c37f06a110763d587b1123d106e1c088c3120d106646c841688271d3c20944178f1e1e1c48f441588061cc4209c75305c1104625288fc881f079416b405f80be15da206c90706fe101e034815485330a2c48782870532243445384068817241c4898351007a055205bc0b5016e0b7a204c8ab11320d62203c64b106a1fea202c6f10dea0b72201c90b0e5a09ac398436b86d615da04bc8fd04ca017404b4401846e08d416b43ff842e087416f43f79aea36121c4c38917e90f8e1c48bf287bb0e245f843d187122fba1e7c38917d90ca61948b08879b0ca458343cb8652) (ReplayFast.packedGroup 6 0x187428a477b83560d2c0cb875c8ae715cc48747798a6214bc16e477787b203d23b8c52f09c11db624188fd0f2210ac2668607089d1dae48685f90cea192428382e084db19d413684e68747141c2bc40639216018c1d147698f961f3416e47678c861b1a3b0c1130216240430081150775147e28f89a50b4d1bae3e586ea8ebb20d441b82e080c7018c376c33711f91bae322856c8dab256c17e45f38352068a141c28312250a4e0a0813f05ad049e149829105ad0496092812705bd0db62f9836d12191b4e23d841e84cf1e4c133890a8cdb0c144888281071d19ae63f8c928ca731fc647463f98ba31c21d4c3a9189118d661a8c488a6730d462743d387a614ca310cb97175915c65cb8bb28adf0efc5c0455796d62e022aacb6b170d0d8e1b18b5a810f021c59b4535963a2cda28cc0871661135e58e8b30879f0f043368c5e87830ea43358c4a8753135c1d483c1079e2ffa26bc4d7186d0ea628683a90daa2f12286c4ef0da62eba277c3c70c7e2e621e3c3bf0c422e0a1dfc3bf0a6a2db21dfc3630a1a2d721b1c139078e2d1a09cc087077e2cca087c2e5002210041b140878762043c58f405785ca021c02e813900ad09ce3de8272895308ac36e86e7044218d217bc2f70fa615bc2b844538f82114a1f5c86107d510e646287da886f231428c43fb918a10e21fbc8e10aad0f1647084ee876f23841fd439d91c21bb21c3c8df0ca50c9646f855484f3237c21b419191be1baa0bec19102f909de13c8276846709e411942ed864a0bb2118c32504610bae1c382ea82930e1c0a442e9873a0ba219ac33507890dde19a8aab06ee12a456143b1866a0edc1fb8aac862b0c541d846d7862a1b5a291c5230dad1d5667f8d0c8e7b33f4686473b99fe342a39bccfd1a151cd66718cf08e67338c677473199720f72397cc9b19591cb664c8cac8e57326c6554725993232aa38fcc7719151c7663c8c888e373154634470f98ae31a2386cc5718d51c2e1e58c4087132ee41c4470997760e22383cb8f17451bee5c78ba48de72d8c5bb400b80162d4a1e6c00b16a10f1655583b6866b0f1419a8a80878b29f454b40099ab600221decd5b1ac105360a68b3a874f053459c400b829a002c59e4349874e2c820a6c6f3077a0f341e2814d06922baa379c3a716491bc61d38b228013357c00444b19aa212c21d8cd4107611b5e69f83b08c3f34ec30f43159a2e0c52291cd1506290f8e68983e287bb33141ee43d199860f421d9ccc10a460ecc66545238a463352336cc470cd7135c61943cb980a0f2a1e4cc0307910f0e60083c28a672ff41e044d7879e135c2998bfb0cd6302a299c5331831135e26b8c2687132f2c1c443b997920ee21d6cbc707590f4e5e183a8879f1b541e7866d17820f4c5e8466d8cda2f7a36acbab0da72e5431fcb7f0c432da429acb590a1b2d0c1e3cb2f077f043c58d43b795820dda087c4a9021e0f1c1df8ae3157e0eda087c10f161912a655483f794fa2a4a195ca1106550c9e507832a80130fdc00483271ad500260048d7287ef0fdc25483271ad112a60048d70862b12a469583151a4112a629a8d3487c70f8c69483151a3d0f8e29a8d3287bb0f741d98cce87bb148c66c43d187a20ecc66643d18a46335a1e5c3cb07a219ac60943d18a6630821e5c4d7185d0f261e483cb0cd630421e5c533183d0f2626b8c2c87870f0c1e4866b181d0f262998c1c8787135c61543c187820f0c3358c0c878714cc60d43c189ae30a21c4c38907820f4c5ec43c18cda2f9a1dcc3e307720f4c5eb43b98cda2f921d6c3dd075a0f4c5ea43ad8cda2f8a1d4c3d107520f4c5e943a98cda2f821d3c3a70796053457383c2874f043c588437786ee0f241e083b915c90dde0878b0e86570eb4254832b07520ddc1d3862087c31434482428f87c200ac47e4289851e243c14487cf1219188e691831f1a4915fe65f8cbd0afe32f41338cbe8aff1e4c485438186fe0e042f2890e8adb000434586630c7d14ae172808100d2015a271c91306ce14aa234c2e308d1138617b856c893f20c441984e309c1116e0c2862286a322d448988c1117e116c1a84435886a244a208c8fd093e263c208457d920a15fc4c8857c895712ac484435986b2244a368c35112250d6e1ad891285730ae448745a58b4a241a2bdc57b120915e62bc89048d9f15fc48245a78b4e241a2d1c5a3120d15062a08900848f091c48546c7800218fa362c7fb12191af6413890e8d7720bc48746b19052243a189c31311a519fe002867e8d53209448746a5905a243a24ec49d11f91a8624f88fc8cfb1cbc48543a580d60e9228bc0f311f6145a0d1c001034519ee398890a8cf30c3c3e342498492242a125c24b1215093e127890a849b0934485452d860614b2197c2e500ad025604a88fc813b027447e42ab85562432152c2a512190afe15f890e857b0af4487431186220cba091c12312050116001804489ef0bdc27b415982b2241a0adc15b120d055e0ab890682bb057448342fd85fa244233bc7fd121919d63ff890c8a7b14f448045378a6e240229fc53f120114e629c89008bf3200448645a18aee2412264c7f7121902ae05588fe815302a447f435386a6244a262c4c511fd107e172841e898f132447f44bf897e23fa261c4c711fd130626088fe877717e4484434b898623fa0a6c3bb029a))) (q (ReplayFast.packedGroup 6 0x7c00e8abd15761f5c05f88fd019223fa3e3cc950f8e0f42114cc590452316a112cc5b044a3162344cc5912e2316a2dcc6890b711ede3d787b6872f0e5c46e890889cb23fc3dc84be817b02f427288fc86db0db4482447188e210942ae88c691a726a42ba40a5814a0b7a468c90716f610c4467cb85173521ae48083df10d51cc647e8a910e611ed644787b4919b341c1f1482d905a242a465c2b901360afa464c6ff0e060b72463c703088e107a462c23503c306a40f0860490e7243444b8872876b2e841da8b7b1709142e1eb80f486832e444438b928407080c4b3820081bb099c3c883411215020e06e850b12010206040808305ad22ee6538d07196a33e41e888b7911e33aa459c967049522b621582e09157243c18e82b89073243c18e82be85b30b6441c890e9153122c24482dc914b02a44a180aa913b18042d0489b8f5e1cfa44cc64505b9225630c83789003200448646ed8c0610bc24e443388661bb2438c83d00060b7a187c30f1239200636289a10bf11eb633286c6890f121c10047938d0e1d9a32ac6e5107917be13287ac81b7035c06d891c8bcb1ebc2f24487804e0b7a1f0c3e11209113647e83df08990f862b2865481bb03741f0890c810b021424388fe8abf31146308c63075630c431a447d88fa1e4a09ec55f027a241a266c4cd0bdd1eb60da830503fd081e0d78206817302e405d891c8eef2404182890d0a12214429c451d92260d9c28e4731814e0ec413d8aa48b1f11fc29883f30eed07f60fe896f040911e618182e082e705cc1dd8479010a23f21c1c90b0b1e19f2195c383065620021c1c90d065633ec3aa88710f590d261c18b2d1206240458c87f706922cd45a442c786560b1a378c32b0f5915fe2bf8730876715fc1d944ef87061bc21e9c7c507a50f0e3e283c2864f0e0c19384ef17650f263e283c88e171f1438543a787060e9a449c3830691021e1938383010d05361c1814c87830e0c3e2832707810ea619383830f8a0ea22b7c383064e15ba1e3c383064e0f1a1e7c32707061f141e78c708a330c9c1c185188a1b0e0c193850c8e6b0c9c1c184ef17590d8e1c1832706c504e61c1832702710ec61c183270761029e1c18327014d0efe1c18327077e2e1a379c00b0de5148e1958522862b0cac18a46d786561b5a1f1c32b07c5188e31187348e67188c39943d18afe0f421eec57f19760f72448c62319bd223e3118ce088df11bc23982dc911b03c40ae488b92ba0bf2444c3b516ca2dba443c5c70b860b82442c9050ab216c4051453b920215044d0853a9107256c091487d98b212a462d4879822e2442416c791105921de10e8027040910ce219890481932af42698aba818f032406385ea90e71f243ae867490e3341c68485dd19ea33da437c64b05c121b648083d710d7183429c48699a0220f46814867864e0e0c59683628437099c3c042198432086c48e43ed87da0f5407a486582162442431cb3f0fee152c4804861921e15cc333851510ae1aa22afc55f1209214e41c82db121d0f36300890480170e0c1e6886116562164429800a90c30e9c00548598fee2c5a311c91119b60a2466e438395be188c56f8ae110b20e0c482485981ba2402311c90d07c22b82195c62312210c9e42c832b051e0c9a42cc901064e00b4195485386920532425c26b048a1d1a41ec847108a0b823c1c783121909ee55e80bd1575094e13d82530e811e7e3cf8906866f0cdc217824c905f2634350482d885e13a22c7c98f0b1d20ae413898d074520a647f82e107e217c21d1c9050b5e0e8a413c9050b5e141c313457b860e24320edc5a103b615ea302c1c10345069e0d38604904b11242d547bf8e7e1efc3a481b105c1208e224873e900333ec3aa87ad0fff341c68482cd19e633da0d3c1b3034e1302305cb3f026e2d022d6cb2d09ad15e648285b1085a0cd21bbc9050c1616b42be4335920a15e44cf857a814f0cd405383768ffb30e462647fb967e151c5a047f99a02211c68147f7967e04a45a047f58826164422e865f08820b823f9c9010a06151c29f467b96ce2dba0ddc1cf037619ea2d3c5a703ae0de23f7c1c30e7d1fae0178122858f243c67a82cd0e6e33e468387ac858b0b1c16247e58e9206c439f47e19722170c5c944f989f213da3e8c5ad0fa11816302867a8fb7142448047d7957a2aec06580d105bd07760ee86268fab196c3a547d3822a24023e8c5b3123d1f3e64a8ca68f8f329c65a47c597ee06dc5fc47c3822624223e0c31b05f9070e0e181a28f7f196c3a4827b0d951ede32d86ca830f14e40c3853e8f6b33ac3d8ccf91a0d0cb619682de8f5b148c1f184b10c3e0ef428d80088f57142429b42c5858a24723d3c5b105c11e865b78b848dab1b54488479f8b62110c2d3479d88260b8432d87488f37131c4c9834a898b23fc266844109891e5608989108f27111420f476b91fa10bc306849c84fb044c488426985c209f413484c886db22ac1b6890a8327065c0c986a08dcb16840dd86268dc71b94370891e8c1f24343ae876a8373243418589010a12214433a41b7837206dc48545c98f161e6428a45bf8b7e170c2e386e28b7f16fc2e385c90b86183c48f46e38dc60b823c4c31f06421b02323c6470ad91e160ac895102b51e0e283884709911dfe47e849f0eba0f6c20846578c82195c363477d8c2e) (q (ReplayFast.packedGroup 6 0x231a0bdc17b089d028621788a7014125fe2da82de927f2434325893e87070e0c20a497d9326131a4bbc90f0eba1aec2b9865d12eb144417049738c8a222a4b8c5110ae5253e17f82e08377100c0dd82e087530ea431f494b8dba0b824a2c6ef0f5e1e0230fc6670c3d1b6e2d885af0fa21b6c170461f8f76112445f88748a37187c28d49198f221bbc3aac46d0f661e0238ec94b129e1c72195c94f0ea90b1e4a783cb06560b1c48c43899296253c1c44867929e0caa042c945010a219a378c94f0de118fe4a5863e864f02144a283268e3f252c38f452592961492043c085010d0ea60428945075115be04289450add0f1e0428945078d146604285188a1b02144a2850c8e6b02144a2873486c702144a283628273021409c40a7810a029a2d4c9450b510efe4a28085077d1bce4a286f2801725140058b6316f112c64a784b08a37253c28d496d929631ca4b5c94516c1259e4a28b5e92cb252c63a49638f7617f61f986c088b317f422c848492bb244c1ad896106a5255e23584cd094d1e9e2d787a6905316c436743cf91fe11ac3dd84c5105107de0eb81f709e50f064a2894b010a0f0431f8951079d255642982ff1079254e4a280850a3216a442c83628ae315c41d649518d1231124a7c94f121e352c4608d4c929f352c1c28d4c929731b43828c6e92932e2c1da494784161d8448141dd83ee07722dac5b502d2241a4a2cb55027a2d5a4a1c91106161b52444c90716fa2e24444492d922624b43684941916e33e248dc68b0d1a0b7241dc13102561d7441d890d060a246a49fc90d106a17e2194c90d036a0ca249ec635127718841e94939921a06d449c402d851e00b4480493986ce0aaa49bc90d106a200248dc367036a0a1c15547439722059c5c94731810a23fc553827b02711b1e3a189c50e810ec616e88c90d8d0ebe04283b10e61021653c8a7b075e021447f447f96e22e1448d413d827a11fc48449358c223142499c367050e14744b0835a92631c1428e492f975217b45d3445184f21142496c97706ad222e2b0856305b90ec61d880a701922a9a352c4f313761a923e2cc590bee316a1dcc3ad17362ec2127cc5908f2316a028c24700a2093a1d6c88b07590e2644586fb17160e245cf870b176a1c6c1dc85250c221c9462888eb18ca1cdc63a87c50de10f4e44583d29257222c1dc470991161c22494c88b07110f0644583c08753222c1d443cf91160f3a493c30512211d56679890f079633e4195875519d21bc467385dd1a0d1ed61ef89008e3b30e462986390e1a31d438e8c850e4a32544758ca70e6e23d43da86f0924b244c46d467b973e0ed4218867a90a70b6442982de85130a244884887910e2412491c30d060a1822490cb3f0a9e2d023a7c65b0e9e162a3f0c7e112091b9e62c86e718b5246e5ce8b650aad24666728ce8922f0c3418284c890e3214c43848e1830e238429f46a9921e1aa44e486bc922b1e3434185d891f724444ac87c091ef15044c4853e8107020c48248f3909214f220ac4151215231600282e0915b243420982e1107a18ce32586330cfd21c616c887080e72434194830500e60aaa20ac8ad08290e0e485874f0705230e48780f1115522463d78528911f144c27b4323921e0c8c231488b977e05dc5de414d829a2cb459a44d5921a142432681bd899203364e484e68133135426d82e08123024404c824c813f033404f824c834706f40d14463921e0dfc23147c185161f02441c0810019159e48686c5136619d223fc567120911ee23d847f05b921d639f89c10e811f166428d070eb3325467c8ca711ea22da383c90107b61c1a25ec75909790e0e32583828efb104c170865f0e911c1e0b7853a8df71c1c37d8b9117262e245be896316f51a8648288970dc906ce35081b309391dee255839712250ad627382b50ced1cce47f877d0ef5188e4868515123e22843624307860e24322bfc57f0c450f761ee862287870f7439943ad875a0f0a1d3c3a7169905360a68b4e8c47223c31143cb911e33b21d9c3b3194232ca1e4c3c90f8a0f2c6214613879230fa308c3c918790ece1d9889087a332dc1e8438591860e1448341778c222414309817711f918464808611120909a6482890d1202142442886e50a7e189c0cc81df04d120ae00988f288fb1bbc213847c8eef0c2c3bb46d390562412268c46b0c2e13441a546478f96191a1b7c10b122106e618281b886bf158c21386d2821f243c1bf835e801b0034087428d86da0dba0f5c1eb05190a4614888c48def1c0c23e44798dba17dc37384788abb220c481443d91162442211c55d084610f420f44fd8ac213f429784f68877158c21d84230da51bae37b86ea8cdb19b44884369872e0da443a83568ca306dc47b865090c7218c5a0453589de14d21ccc399122102262ae808891f303e413946058bbe068a146c28d0c0923d665a83d091e7049c30248f1851e0f5c04e48ef87be0a3c0ff48ed8a0213da469c90f106a197c3584307854a0aac04183070a71231e48288d30b41022621388c6810b021404488fc91d715fc39948e9986230e2112c2250452247246fc8df07ea242a057c8ff015e24e405948e7994623964488cb1076521064208d028b9b2cfc2e68b408f0b1e1448348e391fa113c4c284a28ce32cfc5a087fb0ce123860f482e091bf327412e8c9e91ab) (ReplayFast.packedGroup 6 0x223c4d8841d1a721c7463d872712361762244c0a70b5a09ec0098c7b105a11fc548808484b7096c46e4089891202221dec57d0a7e061c1de425b8642096c4b482fc8cfb061c29f877d03d2077c2a2833b0626247a202c4830ab218643b042bb880a266212dc9050c0206dc190890d145a229c28484c909ce272408a810b1452061c20986ef041a04f444085591466241c33e810f085a20f2106c6ef0a7e0ab40c38905114e1b9431388e1107a0aec106825b021e241c2c5841d11ad1ade2ac8619077518c608b8630817323fc05c891d030202ba356c907031628c2352c5ad0d2721644ea45ff9a1e0f8a2d1c0e9093f04bc2ae441187b610440ca853a88571dfc24f842b11c513fe2d185a5135e241a272c8411a010e36222873e84772a9405384ef029a2c5c2d68b751a1e236446b87b307ea243c4ca8c8d121a17746728cf3195e34e40db89150cce30c411d890f121a1bac46c88d70f66120c34686b70d5a1ae4272834b088a273c48d84ff10021a94424889f071a26da11dc5d9123208ec5488c7b08fe021455e8905139e229c40044ff921a1de416e84ff0cee20d43ae89cf11c20fc42e9834a8a9b24344278a2f0d2614bc27f82b50c1214e429e875d0bfe1532120c75d037108ee120823b0e2e0d5c20d8590946b15643b049cf906220cc4e74a33848208ec1a94a31920e0dfc0788154911b241c1bf888c945f1e342dc8780919f233c4d845ad8a6a16b449943318c320cc2516c85105f913e628784f8945721e4318476d91fa11dc303876d0fb21d72514c90d025a04d428288e1099118c608882d68a9b15342e7819503320cec3184a0796ca2dbc5038904944f2e6c49549a58b6218aa279c6bb134a13ca4f7c907117e27ba4fcc61113f10ede1db83a08a3f147c483431f863e2442512c8fd15221cc2511cc650e3d27a664889e8944324ec2188904943b24142b78a1c943f0eac6184a1d886224ea50dc6d90db528665b788d091771cdc64086f1192e22ea50bc13d0aca1b424bfc57112fe0c9a50acca307a1284e3098c50942332941e84a0f96de0e22506c1410a55282e3b4879305b91f1e3e389de93c71cac4f149e191d62782504c5590f4e15f2503c55512991dce06b8772940b050421a4a038916122445487690c8a1eb2500c5590f4e160227dc4fb09ed0ef60ef841280130ef4004493d8b5224f2441c68b1106246a49ec557127927fe3558c5a93d3329c65188f513d127f646889b081332af404c8aba92f325e41a940a1920a158430180a093f7029c26b49f998a227de632896693eb323432949f3914e0e0a4d6cc970cd626b2373c9d312da1b9c31a8341127527c61e883dc93d3239416349898f5e2452318c6310cf125960a0840c910722a404447478ea61d1a206c90703161032438c63512d91c2668088711a05004e008801311050f2638483c8925324a41e4470b8e121c2a258c9290e150ef625883bc8e3f259438f496b92ca321a4b3c96519090e9e1d3896a829b05344b5492b976e24aa499cb4b12cd0c1e1528306905727a448947d9931223f23e0c93312251a163e08910801f003c4154147827a051a0bcc2890fb105de0bb81788ab71f342ad458f8d0a163a4edc1111205134626888fe8ad715ac3e685130ee1072633481c881bf020c06f43d393b60f4a4e6c8af0e9111fe5be888908fe2ed45d8892b139926b66538ca3135927be2898895920e112444a46a5921e20dc28786a48a2b127c33c85148e6b1cd41e9415d974e26c2024c155009205724a5c94b136d27b65cd8570929b253423f49eb838e15d24eccc8d192126de209875d13b20b821d6cc8d136d0c9e19383ac8ddb1bb447e49e986ce10044ae49e78eba1aea4e3cca7138d279619d874a92fb110c3a545f191fe13344be85f08d7b07a435e49e391d6329c4f0c8f513bf33cc487890d19ca17744d547b18e6e1ec24eec5a90aa927066488ca713812656096899493b72d9439a49d98cbe192c33f43498692259a4b6cc6312d9274661c89d8929b25fc5cd477381da2472061cabd01862aea155cabd157627443eb41a7834e1dcc0d542a5921a0aac4a682a492ff10c45be45fb8bf60f4a370c1d70ae9059e5c88b9302ce25fa32ec90f106a197435d416997222e4c1a0816902ce0f92344cb91172605a40b383fe87970f2c67c43a1806e0e82310cc590dc2316a2fdc9bf0c41156e2ad85fa893b316462d86e7129505ee0bd849c8abf25b4344855e93b331344e949d791ce0b1a052cbb51255009601280a493ab2d244b34207842e081a4e9cc6112d927461818098939f0e343ae49cd8c220eb438e49c191ea328c4e049cb8a2220dc28385af0a59271e47a89aa938b3194392896511d632144dbc737192a26da4e1c5a916e12706472832a937f16a42ab493d927a18fa4dec635049e18fa4ddcc6112da32024dcc75d09e526de45d86f0936b001431d49b399d2324447349b197620eb2286c50d07a526b61e183d113571cdc45b87b18f621bc24d4cd0112aa340a4cfc6dd0f6d17ee28988ec88f711ec16e83f301e911662fd8458876f0edc1f3499985ba0d7e222835e932f18d431f4995821a104c220844a9323192c40148a5914a23fa327c905114e193a4c7cb910b6a2e4a4c6cc590dc6316a4c4c3db099e10424c3c65f0b212616457891e9307241445389818a12)))) (q (q (ReplayFast.packedGroup 6 0x1cc4067892f010e1c2c499847e812b1bbc1fa8c8d16ca1bcc46e88db1226003c145890f120a0a1c48688a709aa042c58b8893029a2dcc37d848f1862142414c80c716fa241c67282891a1e34e4657807d11fe2a944ca835f014e16b44448b6f0e162e1404a830d069e044c3448ba7173602944d8861118721c3c31c871f0e4a23ac4ef88f5194e2cb464a84d712d6274c299893b0aae16a407bc7fb12420b8204ac90d120a229c28484e7012a131a077c6010a1214fa06cc8bf082625f44db40c78dde236c489800f050e2434145890f11b2235c063884913422414300855904b60ddc2be833b0b66161420e845c818f236c489800f050e2434144810b120a180428488a70112175427380958c8a1de2007c1e3001e2374190830505f9003e0f18095001e339448686ef07ea323468788db1a72244c46c88d7195e23741908115111e09f443c8ba70216044458b8401112631ec0a6800b120a2d943008509114e08ec26a8b73030e192c61886fb14120d0424784b116fa2e245cf80a50c221c3c292872511d6031c48286010fea10bc2b1864e818f23f454883af0b5a2dbc5c28b9b136230e431c8967192a329c47a88b710ce33a44728ca3192232044e987af0a660364482890d0a1218040c38a09120e229c26a8c310bba1bbc1fa8c8d1a7226541af84d905c21da459687fb10a624fc09e80c719e5036649d8557019f2a9c47f8b170dde1e3413d80850b522a443fd87910829031e486891306fe0d641b684d9102e20642c8409583c6243c007890d0dde236c48988dd0642045444782fd04fa21e447d81110802241430085090a720a3c04a8187121a2414453855904190256483837f021e0c8c07880d9011a06fc51582e5007a010c01c840b0fea05641ac818d02fe23f403b80ef01ee2474146837106e60bb40be82e702ee09840638094801f078c0a7890d11ba0c8408a888f021618cc00788fd120a142411d842f10da191433e400f8c66033c55380a709de053400588dd0642042c58b85ad16ea1bec13e8ba7111e0454486814f0bba23fc67283f5191a343c46d8d39122632bc03e890516ca1424453823b09aa2dbc0c385390a7e192c6188b8b076a0a3c5048341096202944838b7d0c22003c4ae8b8519e62e6c4d8871d18f608fc12187190e5207f4506864f0aea087c5158a1703be070c20d89b7035a1b1a319c6011209053e0f1807d11ba243c46d89130642003c48388fb05fa223c08a890d029e241428488a70ab2061c106c3bd04d2282410686328f1b2c5c55380a7165a135a2eac90d120a260c28488a7085a18242a6c26d11c1053e3008904819f1bbc46d891311ba0c840f1888f113e042c487899510de106c03e88dd11b624343d986ef03c6227c487878d0bba26546798321021609f45d382fd111e04541fa8c8d1a1e34e44ce88d911ae32bc06787ef0a9a30c44aa85d512d21da430f8b2d127e31ec482823b0eee1c8c0a749698216243426c81870a1224124aac8d711b226743d988dd06421bbc0f1810b113e243c4ca807d0fde153461880cf121a1774679827d174e223c08a83f5191a343c46d8d39195e25543b489690c0224124b4c3bb0c322cb449f8c7b120a193c394823a92ab237419086ef03c6042c44f890f132a24343c6888f022a13644aa8601120925560c38509120921be08a890d0da2241409e86010a1208ec429818710dd053e0a785d8927f2c5c449814d166a27545ba888900161bec3858ce5121a11fc2d484d7120a0ebc284886d15211e3645389048a9b2434377878d0c9a28bc2ec87cd0a991fbe17284450fde28aa44fc8dd03c6236c489807d001e241c202890491332af426e8aba898f23fc48689050c02142426347f5920a028428488a710da2264416467d9116193a2c8c5910fea1d34282853f0a8619f2447c30d05f92206209898705c1131e29c8905121a229c30484e704da191447084410dca10b42ed85e9111615d40a581c7098d214e48285030a7e077c2be4841830e2552007c00f140a18c23bfc51309f91db6217864e89b324343ae8675127e13623a2c86d05b91356486884f09a91306261899b09811c9e48780f110711b7e09782de80fb01f446d8912880f062c20340cf8ff624843be40c7818e033c429448986761d1203ec1e300f9033606689168433058410c425b933a1d8211dc90d145a229c28481bc80fb2d943798905036e32341fa825b051201f4145828712f6243c679890d19ca229c28484e71002213c4268d0f0226042c08a863118622e9c58b82e5112605345b986fb096232bc377848904b60a2c4878287121a0a240db8905114e200437789950eba248403e897b0a12139c3188405120e05043b68caf109e30c40898ba716ca1bcc0858b17112605345b986fb0962343c2ee8ce519e60fd464688db1a7208ec034801318f620b454883af0b5a11fc2d48b2d09ad08ee487890d0dde26540db88a710021424273884d11b2273c46d875d0f6620cc424823b0c2e188c20c833b0dbe19e2244c8ff154e029c2d68b6f17160ed405286110e4e05040348489121a241428486010ab215f44ce85891469122645385dd0c0223644ce88db1a72122447e879108551c9e3778caf121a241428481b7114e139c4278c31121e20044198d0f109221342ee8ce519e60fd4300890711a215644c1837711b6) (q (ReplayFast.packedGroup 6 0x5ce18f885a82bf244c29086d0829308dc34440ad830a02b20a3c4c111fd02ae37a835e811f02ac64e401b8036005c060401d80420074060407f80fe023c15c4133884208fa090c91112b20bf207dc41b0c5d03861e88ca3194a0fd463e865281b7241444585910b41035e45f882281a70c0c33940bf8d1e249c36a40558d1e250a025c0550096055a058c1b7048d02ae64f88df0659027e47f84cd05c21104261409382162402048c9010c0e23bc29c4061805a0802029c09f01220af2027c2df024a04dc1a1404d835207aa023c1bf121d009655380251222045c0898909008e013403285df12490136488810b12022cfc55380250242047c08e81170222011c026890f0512044c484811512421fec17f82e1009e24440898060809f244c35284010bbe20ec486805b120a1424300829900a6016c48782890666106c1a3804f04920cbc0af825d0ab205cc32f88d30b261b1a029c05306da0cf449b8155065e09142ac81730c4e161c2c186b080a70d5c124803f00a602ca030c90911b5013614589130226242446d40479222044c484811702222cfc08e811f0242042c48089210ff62a9c01282ff05c22d04099837301c2182c36a81f303ea0c241828047060a243418481f503e6044c484811105fe0b8400f8901009a014c02a804b04b2035c12e80db015602cc32f87bd04e203e40ab84a91296162c45f822d0e021c14363822f0da201440a48905027a00fc1b681470a121804058404d860a243441a89010af6044c4848111022e013448688350226242408881171202045417f860700c210044828509066e21b44398093121a0db41b5826d0f96222a049c05112ba260c4834061921a244c3e486391209013647e8061009a0c14486840104a20934482836d0c96024a026c91311b5011e023801f00a6012c12c80d701b602ac13880f9057e12a42fa822d04660bba023c04d00d60194023818108021814126866908261bbc246404d8226242408e811f0242045c00f837301c2034c02680b7017e23f423b86070c8609341bb890481a702ac069801f042212a4116822f04620bac13a83b50bea03ec13943b591f220e20c0c91311b502c62c686268127142448b40259222042c4808b2d167e2d041b987fb014e13bc0a6800b162e16b45ba86fb07fe030401285f7188a00140d780b1012634040c089110216240449087fb018200141708093035e2cfc5a08373004a099408b83b50dae10043028689120a01744838251049a0db42bc85590f850ed6488810b120224843fd80c1000a0b8448983b51222042c48089210ff6030400282e112261a8433d43b5921a0c1436a82810c8a243a0c0c8fd151e18ec4a981811222044c33e890883032dc45c583b51222316c08b86d71222042c48089210ff60b8420086050f8623f423b86a519ca243464e891102162404687890516ca281c30683410852142449583c90e3611343508885186234e44838b7d0c2228142ab8c5119e615c46328c390e3e31344e98181022624420c0cba7127618d431f8c83030231f41bb88a713d5056e482836d066615d42e3815a8daf044448846a592220c1414386d48d4324142b289050a12180435046058c0a0b5a344c05d141919f648988da8cf7244408989088c8b1ebc45a86670e021f921f0c43307c1190e08881130802242448988da8c73142444b8674887b0bf421e863391ba24220dfc1bf064517566838cf9116e23d42d4c9d91951025604a89048af721442bd459186da225c4ae417d850e0a2c0be890c89cf1d6c3b1891e89ab190c3d644c787ea31f20d2c4130e91068e0d281a2893f0dc44d8447f8f5e162a22fc433079a1682227c433048d10fe48681b500e510ae3d9845e884f03cc2d241dd8dca0774170420d841a244a20fc7170e91092648588b30491013e48580551166013a20ac4ef12062cb459a86a4877f2dbc4448b8b0cf50df6482860d13010dde47e842f0f22113a027c055009e09221b9c12f12050dc61d784ef166a27545b883bf129a2412121cd0707c6090a176ca9107a50b2e1e3897e858b2df439a428f8f7611043a5428d92ea16aa130c8ff154e09ec28c42438dae146c46e8008847f10fc20f423b8cc61d9a0c0c9670e5626b2060cb3f1682240c30586de815b01ac25c80a880e301dc0388156805f23fc16582c5005e060406080ac841b0dfc1aa41c38ab2241c1c9837d142d02be47f80b705be0194057418d8dde26220bfc503140105f62b5890e82ef023431840e781ce127a0acc18709b1053e48688410c11033e486864b126d031e26688e281431494392407d80220054515400f83c6236c489800f050e2434145890f0512267446c88d7120a1804453807d11fa1e4421786ed0856193c1eb897310010256213864e80fb031c5be8b6511ba236c489800f0516243c4828287121a229c26a810b162e224c0a68b7317121bcc37d8c310a120a6448385dd19ca33cc1448d0f1a7232bc03e8c8d07ea025408b827b0bbe0b940a08069002631ec067830d069e044c3448ba7173e12c405286110e3a26c45cd8b8516de16b405383af154e2a44050891b1231033e63d86ef07ea32345be8b65162e224c0a68b7317121bcc37d8905121a229c26a8c310a1218042ee8ce51a1e236c69c88dd0c12139c3228779030e23843fa8341132a1b945488b9f154e) (ReplayFast.packedGroup 6 0x1054488811705d51056487828b0dae101408a89070eee060444342eb91ba26742578911082a0ebc2948a910e0a1dbc47c82eb031a242a175c7b90d06244c3e08149121a177c284884f0b2206f41758696895f2a94053841485d70f7c2c7860307e212bc17587350852109448587c1121a213c3b4860e91f3241c4888405120523de4818113122114a605383af154e2a443cb852891c714243ae864d114e200a343c68703e71bfc0f946978d2e115a2fbc9010c0217da468c8d11212236a468c9110226240a3a9c6fb0ea5230605289288ea71d4c49448b991722cb416548b980162d945b986fb09622e9c4888113120522d605384ee91672a9c05384148ec7241c5bd84310ec51a6e4c7801b12421a6a44fc00b16ea1bea44dc8ff154e09ec043453d8a7a24023dac8dd10f220aa049c00f01250f1e4e9832310fa00741e94317862e0bf2162c3c705891a7e6228c4d03d1137e55e84df15750c1e47b8900854b0a943da83068d231a4434f85d88f7f05d43df480d8c62240a162ca210589105e20b841d0bb10f9646a80c307ca18ea1f0ccf319ea0f8440686ca910f103c36a4501921a23b428088090ce921ce34787808fd7240c09b87ea90df044c48147eb9206062c3f548458f661762014c02b005214e241fc83f122518d64ce83ba86bf31f4335835e82eb05d436042d99a02340c42282d909aa24042afc7f7120507a62af89d283b307640f4860886bb0e5c145835c8647274c4b689510c69070648781c10645175667a8c950e5e32a447588f5058e22dc47287b119461fe4339453d8baa14f2435c897068d219e0858910905f339467488dd10cd14a63dc85288dc71b8c2428202889b23f4214844c894720bc251485b8292177a429c00f0dae100448548519202040407e884f07b20cda3d5c327116a057a05ecabd1576235405e824e86170c34182830b121a240430687aa908704d44434625920a183431248419222078c47d483f851613ea121c8b704851d4e1df80a48e631cc4487428f8ea60a3a41dc6e50eb90d561ab897b06a920e6035848c863306b41d242a385260a8a18bc317063224723edc90d111e04843ed81bc81a7034c047482592020f5c29d46df8dbe3272411c14b0c151c3e333889a8e1b1c34387895118a1198e3dc866312361b0226bc3af09ad200622487bb09951fd60f281e702b91fbe308871b18a214944e247d393de23222fcc90d0c9220d415b44bf91921c720aec14302ba0a4c25f44c1966a2752167c0a5125613045d342b78bf224320a2c145028223440ae4285859e0a1415b891e8f7b0c7c1a547ad8c361f423d1c1d503d215ca0dec1bd12191e6e3e886ce8f1b1ebc330873e8beb14cc2fa46598cb219041d847678f2225123b1cb89173d1b9e41f8843123d17d62fa86e68eb7244c09d84fa8737229c1cd44d5924213523a5c24f13a51cd63c884a7885e129a398c75d09991a8630389051116142421285a084831f2448286a1112e09020ccc1990a751c763cb88908ae315c4480417582ea1b2a38cc4490f66095238bc60307dd169e48386190892169a385c7cd0f5e199c1c687691236258a1c6c703071916e630c882489f7244c1bf815e865f143c27d41298252151c480421785ba16e419741af842e06ba2fcc5f9134619da37bc5df0deb244c46d46f18eba1ac213acb6504e91bb63cd88fe8dbf139c64f469b8e860f941a046998a82125c367468992021de433ec84f0a1221aa33dc69b0d3214e232fc797031a224448588db1261192e46a86458ff626d40604643884a1bda2b8c3df0a7109160428b650aae0ebc2d68a07120a15c4122898f06820014060463f9206042c08a89008c73213c264462f920a180404a460b81fa03fc48d87af0d81075e0c580f10ab9074e0e981d68c0b07640ef8580869704843e941d783ae189a0d5c1ab0696065c17045f78a120cda075c0eb057d17d64a889d28bd331341bbc9d306ee316a001c98f0005090e67c873b048506be0d782048bab269c29b42a18d820a8436445c7822e240a2c6c8ff0f7607aa2bcc8ff09061ee40d54521864e22d449640cd8af60332001c4310682241c001874305bd13ce22187530e9510ae22488bf085513563fd894f01811336279890e898304ec25fc90516ca2862254c2dd0cc20ec224fc13d0aca0a8a210c6730006023a20dc4130cb61bbc23f4411864e22e40af432f919207ca02dc05b00ca0cba1f7c905085222121f0ccf3100e33d21eac5db0bd212fa1e6c3d507de03d21dac00f021624021d3c01d10f90e7e6728c970e5e16a44f043859902087e64b872f11d61cdc2ea86f080c31b0436680f5043e01821bbc9d30dce1b7462c4371888612f43a5436391ca0d7e4fa8ca4868f244c4bc835686870cec2738248867b103c352433792021de429c4333922206fc198c00f12010cb609f814103d90c9e1c288c1121d0bbe098812d04f6026447f42eb87be181c25341cd839a06c40a342cb874e2cfc0a6889316322c5c4af8b40857b242c47e82650f450a6647e802b073d056e19e815a82b3056448042758596241212cc411120109463778a02848b0c9c11fc36306e108ee1b1849e8467214c480423194562442117ca09120908b61e683e083eb1f2c11d41f38f96135203ec07d1221039e073890283d70cc447f41bf821624420c0ca051225))) (q (ReplayFast.packedGroup 6 0x1084651425391fe2a9406485188363275442c80a6834326fc42c8556824b049416f812f060d067e220874682eb33943664151920a004648181751206094c00887c912260a24432890102a20e5a0bac27d12110546488819b03420b944898631088e241c1bf876d0c5e08d4485401192061da40088015103220543e5828902a21f24489839682a3208c090c9110daa0dbc13e830d0bee2422008c7c9122200444858121120e244c1cb883f027e0504207412184a6111c3b48819002a205434787af0d8205440a589030f96241409089090ab2219c48085f70fba01ba090c113122102e648382930d590046008891103ca079c34787c91226206440b88150dde1ebc0ba85e50fca1df41cb8819002a20543d786c104a624443e482890546241c223876902a2251448187150e261f0c48285590745004640a881904a6005448881e703ca02e4382868f0f92244c40b85e50f5e05d44a281b10e2a1c4c3be878f002204f414983a3120d004640b8253002a17940d88911102a20640ba87af0efa004403587c91226206c4e489030d5a219c3e184471202046446c87690a0a208c2db854511e502e60cf876902a2182a00ac01503c6244200ac015121617f4488831b0512048448080b904fa240a05cc909001e240a00ac2530632241c3e4891300d6004422387690bfa244418d8289002a24140f18841071e0a441a58901061a142443688fd002608c44814015920a005409e82530632241c3e48913088e1da417185fd0f9a1f2c42082911202050c48488a900df242428486010ef20eec2c28626802b1f2448985fd065a24440f187e30fba0db409e82530632241c3e4891300d60044223876905c617f400a891106361f343e5828902420d2c17e806f08020d6c1bd8375017209f448140b9920a21b447e8911121222a43008903077600d43f0818506120c04452808104de02e2196c84112010c662fe801512220c6c12987c912261f343e582890e1624043a685a5107e242409e813f065a22a4482834b05fa28b430083bb0b360c6448286010a1224444e488a70c9e1ca448b4319863216442e384008633240448286010a120de431386e50b42066c031845106311d3648589031222024c3a6470b9082244a2fec7c912260e5a198c91110ca0cc200ac7c912260e5c3ed890904a6244418d87c912260a2448187e10c620b9442187688023206440b88ff00220e343b440118f9200444898396802323fc1298993002220543e6881911fe17f4488878d0fb6242412987c90512210c3854011802a004448886311205210e48881e305c6244448981211202240c42981810892241a2fec0fd123617f2385c81505c61f6c48487c91226205c16b89030e161f86199829112151f6e13e890287b3240442783d88f1b0c74481476d86b624141b68509113918de23786070c6d1d3613e890881df03bc48047358b1e2222366cca30e99169648983950eb50ed645a814d19ca31f45be80a70a6a155c4448b850b5a02945098c3913ee313464a89d30e5e320447585a9192223d445b882f11ca0d7c65189970ce61f8449d4379920a14243e5886d01d61da2129c25312122444089890284a7205c38786ef12161f343a9891b11921ebc40c890306f21f2c45487c91036205414482530f92244c1cb4253922220fc48384ff120a1564129876086f3241440d813d102e0ed42d287af0f9a1cd448d876906f2241c3e588a90f92244c1cb89031032205c40a828904a50f661ec85f68ba7286c3d342539222042c08c89010ba60f343d382530d961b341c7814b0eed1cd640b8752876b240c39a89110f92244c40b8141027e171c4828293081e1d4c144886512221f244898819102a1f2c3b48397111e17dc4118291076a242a3a9c7030e1d1d3645b88e5105d1cd6488831d12051c7e223870e86fb241421788a706f905d634781e30f5e05d22dbc74d067616dc2a1852c8de72e145134679986227dc386887d189a00743a18c391386233a175c903122206fc58b8679014e2a9c379891111a2244c17588dd037e240458b8679014e2a9408b885303c60ccc48588b918621a94486884f0a12180403e814905ae177c2c881c1022a06f435185388de7101448340a7814e24cc59689fa8cf306fc58b889311ee2e9c2c78b650bad157e29a89c30abe2c5a2ebc6f30ea517162aa858f0df6222446045bd8fb624420e3c5bd038e073c2e2891f0bae19e2043c8b5010d1c3663389668d43319c4b5469798ce1c7a340cc6512d5184e309870c8cc7184c62946118c221c3232cc61118a5183e5ce892a8b5b2e744d842cb85962dd2005c2cb001505360a68b728b1f05345ba4555829a002a042c0850aa9155e04285568a6b02145b843af875e14d2277c3af09dd029e0538534804b009447f4529909e238a13ac65905b908fe11f8274819b033448642a38546244a083c1070cc503ae07e86a080e3241c487807101d50cf619e89108953246c254425984b223f2257c76d1209128e37f878c83af075c481441b826a106a20ac4a311f90d561aa8912865f1f34197438d8f660e320fac68103e90d2608d884285d70bac59682ca85d70bac47b8ba706922d945b74349913e2dd4494894901490bae1a489030c0224444ce88dd11a2244c45c8c3105d6042c48842eb962e16b405383af0a522a9c548870507be) (q (ReplayFast.packedGroup 6 0x103c43983510f16179434c82ad0b220a14483885504410ab648085a1055a125c4248538855b1a641608626834b244446d81170222076420080fb121e02a408589010a12180c2d6870712b61a9417e8a2d0eee03bc43681a50866164448384710ed20ab22b6c8370fce1fb4233886d0ada2024302c7db05b917f648388bf0b261ac22d8c831107116564838615117e164c1b886f08a6f33945b2862716de0efc1048589014a1b7c5be8611170a149422d8725187223ac44f87c685830b0448f443392021424301837901f1076607d89110152242c45386030b5a042c3838901016614dc41687df01dd03ee488828b0152042c48085090c0616b43838117022211dc3d788d911ae236c07d868f03c6079443987670f16242c20082a30d32241c1f78343109203bc153854505661edc17040fb9222236c46b88d90f5e32bc14580a9021624042848113174e180c2d68707022e04444ad8d0f191a234459688b5166a06c40c2803705fa1a94447877701de082c29b840103b205440d28c7d01f61ebc23b86030cd21acc32d84630f02241c24b87a7014503ee15a89070b1616541b680fb0e7e161412484330d9d1656488828b111e07820ecc911022e044430180a90b5a042c383828b12b6223c077853708020bf43bb86a511b6240428485950f5e11dc284842f0ece248c0ec876d0d661aaa2cac2ad120e1644411883b080224441458591104619540874387883628021a1c91f0f5a1f8a124c343049215142e541e19202142430186270bfa0dd42c381e086eb235c46c85090c06189c2fe85870b6216bc17087af0ba6196c12a86c70eea1d5c1ba87b6856b33d42008ce51a720a2c480850918622cb4165800b06fe03c42c882a316ca1b9409188cb04d201345b788690fe604dc0b38c5b188a19cc1c441a58f5e11dc301842f114e1d9c3b686050d660c9c0d242ad8c0602a448885ad02161c1c077820b1202142443688d711b21ebc23b861908e20e841fc83870b2a1ebc35986610cb61e04328878b056a0adc156891e8b2b164c3b8891b04ea1e043d384970d9d164e2c985950e7d1aae19384668a6f242c3c885368b3314cc191455192021de43a24537921614dc21788a70c0914de4f9890a844b34e468789110f8225740b48ce506ca0d845b28225141d07de48786670f5e1b2c6728d3918fa17746798c31120e2df439a80a50c2214940fb44e38aa212f2246cd3918fa343c4888c31120e2df439a87c1014a3394308852503ed0dde2a286de8443243c33388bf0b321c3a0fbcc4518fa32bc6188b6516de2e1422d8c39113e31341c289d306ee31644df899f044213520d6cb85119d05b648787e513cd03e633a826d03b903560b7816b0a6d02ce23b879102da1bbc453842f121e180c28485810cce1d9c35a86ab03ee26dc20981ad091902a646e803700e7244408b811102162434182818508ee1bd436a88db0d1e078c20789130ece242c0da840110560d9c0c7807309c61474483803f007600cc06f8619016602a43e180e301aa03e413b827291a32a9c25d8aa4919f26fc63e832d1872227c2f48384918331f461c8c4d113e0e140f483c70ff60f4a44fc663075d22765b287a108b5221e61c88868e63243c3b483ef0e61221e626886b93a60e12421cb7d170a241c513860f0d3621065b289be88b70cb434d83b88737243c2ee8cf3165a002c16586fb09621c6c5be873508b602941048863126a2e4c4e18a23170a0ee461c8c4d13a61a041cd838598fa0e1241cc8490ce9011609b8044904724442c881b90da90d6e1ad89008d3308241058698903730c455388ff162e24044e9837718b2316c05e856f1033088436e84d48b3316642c986a8894f30c455380a711fe0ebc4fb8c39017a14d44fe435b8a120d6a0b6c16d02d6129a40bc9db081d205662d8c4513f11f8e45086248fc3103c4a147dd8f9a23b23edc7cd0ee11f0e48581b506ce091a05ac0c302d1019e47f8067016a02ca3c9c557127630c44cb83a7078118de07f81010c6d1e36143828b137224323becc8d07ea32446538ca313e11d364cb8743131e1f123a3c90b18f60fd464089c08e73104c41c426f84de33a238bc48f13ed1c365c2832c848732543958ca711d623d41214407880e241a37ac2870de9134e46a80c081a3134c06888fc8cb330e432c44a78c06129a385c71712091be616e88c90cca1e4a31cc639121902e648185c701711b4626b89bf127631144cb80bd07811b3649d869b07a51aee61d85328bd71bf437c86d0862f24442f583168bfb24142ac89110c4a240c2c2825a84cf099c3c045b786da21aa2d6c1191205042613d8087036202945138ba7170a042458b85348b07288c1d186968a0b27ec4df445189aa26fa1d7c9f70e1a0e8e4a88c4c84ff16440de426b96ca2dba0f0c8db133a235c46c88dd0b5e16c417085591202180412a86ff0dde1c1438187790746242c48889130b6216bc17089010e72172c135827f0eae1f440f180830a7e0a9c48186a5121a19dc264828906da1e541a98249077600cc2c1863103c21aa21d1c65b0e81020e0418509121a0d9c1944375854e1f421b7c65b0e810d6e480884f0ae10d5e1d78933165a135a196cb65120a0ee42d6843116fa26fa18dc36d112e0d5a18cc7af0f7d0c06193837f0d7509f611986e505c21d744c8426f91ca) (ReplayFast.packedGroup 6 0xa242ac88d711b234e46878083174e243c333803701220a24301890d0e0e243c2ee8ce50ab22df458b8893166a242c480808318fa32bc6188cf30d5e1afc62d8c4505e6008c1f988ff154e052405389fb151e1cd42e281a5014a1c6c5c283510a4a09ac4434091812203cc1aa857b02b6052c1f9882511fe062c0a484070aba0c042a5875d0b9206ca1aac90d121e21b421b88c902d9088611a82370c61056e07985610ac6246c2ac813d1202243c33387af08ee180c44588c904ea191c133816d11de0c9c29d840703aa0f3a048c289121e1aa43c68327085213141aa818b00d2056a011c5610ac6246c23b87af1192099c487888b0c8e09d44808667191a180c011881d11de1f94110853a8047243c2ee85610ac6246c58b88930aaa24043d78c7d08ee32bc6188cf31116232413a84a90c8e099c3c08341004602443c580d316ca1fa40a68573071222bc5b785cd13a908860ea82e080b71afc62286af18b62df44498c7d121630c447f8aa70292016c05389fb16ca2a3c110858f077e171412488430e3630e41a8852507f908f6352890d1202020c48786670f561b542c8857b019a03bc2a883790cea08f43d1846688a7044c4884437921a0c9c404831b0ce910ce3ae81b8865b270c196407380e6176a1fec17507090ebe1d288c085a70b4c4c243a790620ada1d2cb8504d501ce03988dc8737110c27f43778a2e10dc1fe40739222042c03943758fea284a039c00b08ee1c7438186ff0d1200dc03940b1856e0db4058436f8eae15a21a8c6af0d7e20521a1cc3902e90b1e6188c7d190216a464888f507ba0b1c4728ca306be237c4de432d96fa2e14420860e85830ddc33942b59216099402e87c2855b284c38b426b87721a6c196424996fa227448342219386191429a417d920e2df40be89008417313440d4175986205d20f0cc39113d071e5be8907186224d433c83af0ff60cb461c41a59386192c29a417d98f630c46468b6516de2e1422d8c39113e32543a3817582ea17a43fd89be82eb30c462685e913a60e9c4df40fb87e60aea059c27505c1002e00588dc8153270c386406f951e0ed2005c2b5016603ec3828c31165a002c46888b5166a06c416586fb1222044c5d384b102162c5c4fd80a91202142430185ad0e0e045c0888d0f191a1c0437786ff0e06236446b87751a7231f4657817d03c6079417c840f188a2d945b783bf014a1844292806f06da22842c88353120e27f401986151872263444f8c4d192a274c3978c810b52324447a83dd034a21243f886df02e906960778551049215ac64f89d680df32bc63e88d711b21ebc4808509174e343c61886030dca21a40d2860312021424313820911ae236423b82a3120e01bc1ba85870f4e16cc0778849083a247c3ab836e834b243c679866706a20694424885510da1cc424686ca834b14245d38c8d0c06069469c882b0a6d069648386d303c105f60598911195e1dbc46b88d90e061bfc37787af0e0203ec3828c31165a002c46888b5166a06c416586fb02262e9c258810b162e27ec05489010a12180c2d68707022e256c35281a51142071c144828b052a0bcc48785dd02fa2444145890f0cce17746798295051222843528ce518fa34e446b88d918622cb400588d1116a2cd40d882cb0df612c458b89fb0c061c1c4808d0f191a21243f382ad120e10c430a84cd131a1b7c35f8c4504d60e220bec0ef0a721544105802d02fa1b8c48382ad0eba20c425e8514838f22843528ce518fa34e46188b2d00160b2c37d84b1120214246878c8d145a16440778551120e2dec3b1820b0862156c052898d19ea18442928b650e162dbc43489fd1872227c64a83850e5e274c47585330f6224ec45b8221137d069635280b3122232bc3b788d711b21c0c37f86ef0e0203ec6188b2d0016234445a8b3503620b2c37d8113174e12c40858b1713f602a448085090c0616b438381170222256c01b81a505120a2c179890f038e2444145890f0cce0a2438186ff174e180c383890110920b0442486ef18fa1c0469c85091a1e30c464685368583241c0be88bf05ba20943d181e0838f03bc29c855104da19d4280820b0f4600b4170883110661b8c0e341a58d4a1ebc48085091222180c17e8a2d10da06944878769037209b40ee42b59226236a156c90f0cce33cc6728c7d1a72343c64688d1116a0a4c1b4832706021ac435786bf0b2e316c62287350e360294292893513ee32541c2872f13a623ac62689df187223d465380d300362d9422d828593862772110c8f50036034c65341c7838e18aa0f0c61508ee1c2c037834305c21d5c36341d984ae03020d2c901145a03bc48882fd0d4a31f42848ba71a1e32340c2860303c21b94313890703be0ad4170815104d903ee05986ef121502ce48881170222076420080fb121e199c6188b2d0016234445a8b3503620b2c37d8113174e12c40858b1713f602a448085090c0616b43838d0f195e1ebc46c88d711b634e40d282890dea0a542ef80b319ca0b94110856d0f5e243c33385fd0f5e243c33388d1165a22d459a81b105260da419383010fca1c3c35786bf096a166c1d28c5b188a114c314839a8443243c28485b10f5e243c333859518fa34e42848c31191a14da0d2c91111ae23643d78477022e04440ec840101f6243c054810b120214242d68603034a))))) (q (q (q (ReplayFast.packedGroup 6 0x242c46d8911107e33cc69c8d0f0bba31f461887c119ca2d941df8b6f10862e14308852502262e9c13581c7187205d4657838481170e2433383b712021804284891111fa242c13289070ab222fc2b5828d11fe045c1a98289050e0a5c2ef840100ba004c035808b0d8e172c126824b036e0db441d86c486a731f447e819d05d630c45bd8a9109de0edc58b83570b1e1d8c1c489010a121804483856b051a23fc2188aa702121844292827b12160f3c6228935188a241c5bd88db122232341a98237046a18c21a9c3570a6a2e142ac84311a72343c488851d06a633941b68b650dca209c2ab849d0ce627b44fb8725187232546268ca713a60f0c6408c9119460f4445b882f195e23921e7c91112021424300832103c618fc51682550a710a36483855909060fcc30c828c876f042c48843b5821624420d6cb65138606b2146c8c9089222fc2158719047a1e9c1464389922216b408589010c020ed4488890f12160eb463e88fd033a0bac6188911121e044c5d38a9109de042c58b83570b1e242c1c488ff04f62a9c29a8949014a184429289010a12180408b86d7080216dc2d6828b1a1e09944838b7b13fa156461c81e108be2cb43e18ce504aa1ddc1c78c45189a32bc40d8c8d190232442ea8d3911b50ed60b7816b0a750eb641f88da87131014483883f11b509560a583b7053106760ce8910839f05b45c241c58ed214a20cec18d04aa242c47e88db038a23fc0a4819d0a3a08d4318419d821623f40e288ff04aa242c0a489010a1218040ce884f01aa073c08b85de839f23f447f8149120214243008851121e074c44588db109e1eac0e782350c61073e2c8895d06d60d443b4819b0ea5071608589010a1218040ce890b04aa213c06a88db038a147411b82350c610716487890b12021424300885103a6199c3d78389052a071411b8630838b213c14485f911161424300831b064e0e3437c877909f20b8422086c7038a073c36743899116236c284884f0c021eac1c687690df21de42fc84f905c211043f286c70e0a07141b5895c86370c6c1a842798c02213c284835084ab241c0ce890f0216240430085090ad6214448387af0cce074c45f88c905ba111c39f423d919208f20c1c1830c690676488819d120e0dfc1458255120e20fc46d4255921617ac3d78914833b06340ce41d18dde21120cec90b11b6244441f890b0712240442785090c0203544288559033a04441d6419d8516242c20887af1202142430080d50ab207441d083f904f2044408b825b080216dc3728627118e209c170858500c6067412a43ad822e10042db851d06a10e26085891086f334e41d641d18ab218642d388950f3e0b840e888c90e310d9654888fd04f62dec12243558c9a229c23187270cd220f43c1841305c2115433f43518ace09b40ee417f823604d40bf416580e611dc0b2855904b90596483847700e60594039800706a20dfc488828b08ee057c09e825c82cb242c3b381650d16222c12e435188ee159412e434d92022c5c3fd8504864724ec2fa430b8b86140c2ba42f988ee01cc185890b000e236c17c813d107e2442185c9070ab2097217cc47700e609763b08910847b108c16e42278b5a042c1ad4225864632020eac1d50d7907d6679890f0ce6149c4e341d38dfe07d2003c8dd000e244430181d3121a08942f3810b06b50896039825b1221074e003891108ee01cc32f813d04b502a65be80a8838714442d541b388ba0e042cf416d8a6a21644e1415b916a1cd419687f712022c5c29a884282531cd42e280a50fdd03160f083fc816b210449d40918ed209d2028c1d30dca0b82016c90d0eba06e433b836d036e190402882e1060604a41ff830b005a07f2003c0071226236a003c911000e11dc3b381650d16222c039825a80df201415b400780e6244400389070ab2096a018c11710b5008e48686e50865001e488810b11ba24442d68006801b325406989e2800f242c488802303ca001c11b8630800f180c23b891108a62e9c0398901165a12ac1dd813d0ab215842b1802301221c1c0f18b1700de2444301845300e611dc2558ba7165a0eec011809103c631144b788d711b21b5c20782f90d5e316c487885512161f0430187070bba158c2ac813d1a72343c58b88930aaa24040418c8d18fa32bc6188cf30f56070c1a98b65029a1bec258871b0a4a003401880070ed20fcc47f8aa70292029c54783b5157a2aec06180c501a60892003cc7d18622c5c4498555029a1bec258871b0a4a242c1b28ce50c061c1c48785dd0ab2323423b8caf19e6001c1f9882511fe2a9c3d18149014e19cc5478b6f076a02d41c440078ac2158c48d890f0cce1ebc485888b119209d432382670e921f94170824d06061e8c12e84e704ae0d3400382df044e1dca037c2f90f5e243c333891b0d9617744498555121630c467987ab16ca053437d84b100b60fcc55380a713f6123202dc90f11921da40b6400d98fa1abc62d8c31112615540a686fb09621c6c2928ce50ab204f4646890b195e016c06483f31116128c03584b7001a2a94037409183ce242c48682870dae20aa011c9111216008c11b82350c61008e301807308ee114c352890d0e0e0eec2b08563027a1ebc4858911047a0a543188b2d1222242c3d7807308ee114c480860309560eec09e85610ac61a944868707047a) (q (ReplayFast.packedGroup 6 0x18044b0881702d609940d481a30daa28b412687770a7e012c12a87eb0249013601e803b027e05044888117035900ee488805b152213bc55388fd113606c42c787630aaa1bec01e82cf0792241c2188b7b11fe09ec687848f03c60ccc0df86a518fa240458b8ce5195e2d9430085090a6a02142ab89ed0c2614943ca8ba7127630ec44f814b037e23f4199890b04ca23fc48881170dae100404581e3007a04f401b828b009a0e3c12d83cf0c6202040fd830903f2061401d8033012e027412688a5048e01e405d80ed04e20c5a0a5c90f19e6177446d8d39070a274c2998c3110a2050e3d7856b0cce22fc464873f088e282a02dc19d030614243008c45152213bc55388fd113606c42c787630aaa1bec01e82cf0792241c2188b7b11fe09ec488811703922c5c5128535170a050c47e88ff04f62a9c54884ef113606c40e48b170a6a06744858911022e31f40c1858f0ec6155437d803d059e0f24483843116f6343c09e86d702d605c42d68401174e27f45b286130aae149449d8c3b0d3e227c6408c970b521cbc6468c9100b6052c12a86a70396339434187af195e236c2ec8d391192156c2ea405b8c02244412d86150c3616b414585091a1e016c3bb853905521b5442686df102e328c65782b507a2239467283dd116e20bc69c88da8287243c2ee856b11b622fc5968d39191a2d940a1868310a207cc464871f05b9050e63e8c310c2214946578c3119e631f468789110aae27b40f08c3902fa3254672872f0d4a07940a18ba7127605d464085a9192223d41ee832b11ca328c1af8c9d193e237c4cb8765049d05f663e81e1187231341c289d303d2316462d881902f907de6728c910baa17740a8821f07c20ada0eac33f045a091a0e5c2b5067907260858910833b241c0c1819d0dde1ebc28486010e9e05ac117416f8d4609520b5c16f02d6016a0d6c5df0fc10676085891083072444085890082fb2d9428641638b961d0207dcc8d113e320464a877d13d1039e29281e10e5623ac45d40d991ea34e44d54093825a0434339406783820a4a01ec03d02d605bc433805b9202180408a853a807b016c01e86eb00ce0fcc445898b0126241c37780d91202180405580fb0ed21de427e84f90826112c0d984b5030503962dd852c81b3042c48840678126241c02d803d033a0ccc3758c451a1e244447e82eb18622a44277803711fe2a9c44d827b022e062c0d88c8d07ea236c69c80d912022c5c3008509144a056c308893501ca0a2c1438295052e00c42ef8ce5010231ec17280670a4a1de439282550a82039c3e289f7192a329c1e189df195e23d2072c19d1862016c1998c4501262a9c47e88ff04f62a44277889b0362036458b8a2502b624d4175861116fa14d45c289010a12180446d8d3907ea32344838d0f122204442d6895b02262e9c1358c390b0631343928b2d04aa206c29c86a1145a32542078ca7195e052403488f50d5a0f740be40d982162442049c05b007a187c0b18559007a244402d88a7033a1bac06c89010c0214242b588a90dde02243d787790126095414485390eee1b54424884d10e61e1c46c87d10c4d036608589108127199c45f84f30eba25dc2b986af0a22036201ecd0f1222016c0ce8c31152213bc4878cf50dae0c7414580930216045c0898c45162e2e9c1ab8163120e0dfc07883ad0dde118c08788cb18f619a401e866912220a2c48386ef01e21b5c356840d00d61ce4318840f0f5e21d4423808d104621ec21a403d91fe262c46d8d39086a0d646578c8d033e023414e80e507ea21a441e82d70392339401e81cb02521e14174822900ee0b9a0b1c911033a042c48085090c02016c08985ad05160c744538559080a18d412a861b0c2a14e4424884d145a1a3c20d86ef0f5e0cec20b87a7140222c4216879d06260b54373408b922205ac0b781bf120218042d6853a80b7244402d816f02d60ed448086010b5a14ea02dc19d07120edc488890b11fa236c333808b107e058c0ce890b07120edc480891111b6022c41f8405191a23f41758a91162e0d5c277858f165a135c02d828719ca33cc2ee8c31044231140898ba703aa1abc62d8caf0359075647e82eb152213bc4858911050e236c41f85dd03ed058e47f814900621eac0b182350c61058e47e88ff12162444018814912021424300859102c61564313858904b5058e0b181e50c61058e48889010a12180436a830d04aa1ddc29e81630f7a14bc0ea83a106ee1aa2062cb7d049230e4062424b962e135c1ab8901186214d41d741f7995e31146468ce519e6343c61881f713fe06b663e871b0a4a1cd45be8d391a1e029409486730ff606b2110ca9109de0edc58b8357033a242c1c489011222236c045883f080a1cd45be8c8d11fa0bac2c78b2d09ae016c1438ce5052a0a2446c83f319e634e468785dd04ca31f4618848f0d72078c08982f30c622e9c10382e50292029455286110a4a32bc125856104ea0d0415584d5015215bc61c81e10441092e0898ba719ca135c679835718fa096c30b84ad11ae2af429a8b8504d630e40f08c95070a1cbc4e988eb0a66277c1e988f516820b04653422186460e1202dc3f311b6244448586670f5e24043d5838d04961da40af8911107e240428486010d7e0c0402d82210eba15842c886e484973114202824b046e08d4318424b96fa) (ReplayFast.packedGroup 6 0x34646d89130d4a339458b805715220d5c449858f02b223fc241858d11122df44838aa519e6343c3d78c451a72177461888b9195e2e9c0528b2d0c22041c381843b08fa111463e81470a4a092c55d88d501a2136c1278c8d01a604a2083cb17154a23fc2418b2d13f6015c54883571126163c0ac858d11122e9c05288db12261a946728cf31a1e34e41108769186222e458b805715220d5c449858f02b223fc241858d11122e9c05286110c022cb413288db12261a946728b7d120e23645528cf31a1e142469c877905ba18d446b84f70a1e061430b810711b6244c11b82350c61041e08385090cce1ebc6228caf063e1b0c0dd8849056614fa0ddcc31126a339458b8cf30a1234e42ee82190132013461c8c4d0b060f1c12586a1073e320c5b2857d0f2616fc5c84107822e041c47f84830b1a241c68785dd145a212414a82930465041e0148187020e339447f84830b1a241c46d8d3912261774618829505e60a4c0ff81b7074e08ca083c43d01b71644011405782b2142430080db11fe07ec11486430ed206ec0ac80db11fe07ec1148aa503d2241c23b8b1719e61ebc46d8913020e1a3c0f38767165a1b5c4fd8401081e07cc02b806b094a178a0f9c8db120e244c20087c119ca31f458b8893154a029c2c788891a1e311469c85dd186222e46578ba7014a184429280ba820f044c46d89130c0214240ac81e9120e036c47f8643045a07ec3b486a519ca2c5c4498aa5014e163c444847719e6343c69c8c31174e041c0528117022a1d84596818513f6088416e84f703e61644411888f0dca15320ddc90b114e1bbc21787910dd60aec20185810ef213dc287895707b606ea114c8ff08ee15842b1891b11921d542ed822883e723fc0fd82dd0a1e1da458b8aa5014e1ebc26889071126343c33385dd052a0a4c11988311092215418081f28467323446b88ff11b2241c33387af188a32bc36f82330dbe073419d849d18fa04a2119c1b30eea1bbc3608c7d103a04a43a08441093908b611b82350c6108a624a86ec83e71de416e833709ee124c0f941fb8a621a3423441f38b3e051a083c8ff0c860564333831f020e182c3b4410791fe190c46d89130d4a05643d784d108ee14243008667063e1e24361810712361de427b850f0c6a235c0f982f103f6212410c8199013d07ee014818703f6080a110cc311172184462285dd195e1bac63e8525017506661ed819884331b64169865c83f71b7404f41f383e61b5206dc15903d211dc30080db12161bac3b3868d111612ba06dc9070a12180446d8913006205244ad81150c62000411a805b10da14e424c80da83e718042c880eb0ef209a20f4c4770a12180433387af08e215642b5891b035a1b2436082a11192215c2ec829f09361e643cd41d787e2133c40041c9920e2dec21886f2827302f409c41c588ee1da448d81ad8a62142a0acc00700c5025604a86e50ef21da40ac41a388b218f20cec8ff04f62a9c13081a08337114449d416d965a08ea026c4ef166a013428c816d0749060e185878482fb0b743bc850a82d305ac0b4417184320ffa025c7fb1242012a0b7c68107461a820b5cabd09d62aea0a5c613027614941214103952223f409289d302060f4a05ac167016904ee6228a13007504d63088524824b30ec62681e88243287c1d441038032007c1554097812e08fa076cb650a1903564e880e680432e4c1a48b90803f008400f87c4818b043408d849c803304c409a849c802f005c00c87c4812f2484122408b897612cc3b04063806e00f648988da807727dc50f81e0806f00f401d813f0282258401b8911027a0fc41f9898b00f2243c2d6810b12b6045c31889010bbe016c300850901de018c04b890b0802164431386e503be1d7417086490992200c3e4882a80c7240428486010a7203bc48885df121e0a6419e840f07d2022c36a83fb1216090420085910eda189c0de86e503be018c24084f4817730c463e8b650189025e45386010a1218bc37281c480a3229c30085090c5e033c02886048117229c48889430daa240430085090c5e1da40114079806e0fcc1f8803d007604fc0a08961122204f447e80f105160c742d6810b022e18c448086010a12022c0a8805b00f2242c20085910dca1d740e5867481172404284860100022444231872700fe023436a8a2d0b22036c14d853901de1b943138269107a077c2648675115a0b8443f864905320fa41fd843900c6040c0bc4079920214244538187027a09f202dc1e514590136349835680972314060403b920e00dc2028910806f00dc48788fd007a00ec026804b11b61ebc48589010a12180409f814112c223fc488813d022e0cf420780310526100436a85910eda000418680cd0c4e1b9406a816f066e13c4381819b10960b82025c037121e00f401d813d009a240409f81410c5e1bac3bc89010a12180445386e51222045c19e840f0dee1b54186826901aa08cc4db4037809a24042848601007600f409f813b122204f414581150c6a171c025804d1202142401e813d0c0200ec45386e50c5e050448888ff006e18c400081d7022a0c74145813f12c2205c19e816b0daa28b409082690fe609544db83548097242c20085910c4e162401e813d1202142447e890b12220a2c01d813f11fe171c200859108be05040c580370c62075c08a831d01e2))) (q (ReplayFast.packedGroup 6 0x2943088525012a1de4596824b16fa22fc2238752812b2c5c44983570b1e14d44a48ba7014a236c489868f0d4a33946878601188a34e42ee8caf0c6a2cb41258b7d117e15ac2cd87531235017e48588a700be1b542bd8094812f241c45f856b12362324223873e81131b2459680d1162e18043d788db0132242c63d86ef0dd6176404b856b0111025e37583f50dde229c0c588db12261b5c28486010f5e34e42ee8caf012e339419e82e5028204543b482dd09ee06cc38a857681a3241c2b580d1121630c445c8b1706ae09ec55385351126163c4a481c90c2231f429286d7022e343c65784010396339406a8113174d035663e8c4518622c5c44983570b1e25240e4893516f627f42538c3904160e12068c6eb0113022416e409786ae09ec5be815b1a1e30c445c8097020d0336052826b191a052a065c56b1105017e34586010512177c172891b0ef213dc28980f300bd014628488a7019a1ca432740418072056430086670f5e236c24188d9008214c434683ed0d920a8402888d90906199c3d786ef03a2235c14f80d10ec101464858099120e1864224851f11ae174a020c8d9090600e408b81590a12180433387af11b6244c06a811302b200e40658b171126015c54883570b1e30c445c8b2d09ae01043b4847d18fa2e9c46d89130d1e1a946728cf31a1e18046228d390bba30c4657805116ca18d45b783bf0c32210c09a80ba8083199c3d780d711b6244c34786a50d162c5c02b8a91165a135c5d3803911260d5c2c78c31117200c436a804100a21a2c0208c7d19ca2c5c5488601165a135c5d3889306ae163c6798d0f188a236c69c85dd186232bc31a86191112029430885250175035e48387d301ad035648588a70dde1bac23e82bb0ed21de427b851313de03cc0c5805f019e1b0415081d1103a1e3c3b0861709722792068c61709720b4c4f240cf88fa1da4375868f017e010436a405f852a177c149806900be05541a2852a8197236424186010cce1ebc46d86c90132241c3e9861908922114265851f0586065c2e94099822e244c36b8401006205243e08591081e045413486d480a331f446d89130d1e1a946728cf31a1e199c3d78c451a7217746188caf0a5e23245b283bf014a184429280d7017501062bd85090c02199c45386ef08fa0aec49180cf0ef213dc404828f11c100e601c8113174d00e647f848300a2158c2b0891b0c02056402b86670f5e1b2415080cb0a620fb41718b17154a2cb44fd88db0dae1b0454883571126163c2c6888911b233cc6878509188a177461888b9014a184401c8289102627244088041120e30c449a87af1a7232bc4158ce5049230e42c180bb0dde107c0e8404192161bbc0e8899511021d243c785db06761bb410a82130a5900e60ac88ff090601442b185611236180402b86670f5e1b2415080cb0a6203d41f682e311b6244c36b813d0b1a241c46c8a9119e6142401c8c3111722c5c1ab88930b1e23fc241858d1112029430887af0cce158c2b0891b165a1b245be8907154a343c28488db1a72244c2ee8caf08021f0467281470082229c0e8878f0e461ccc362404199ca30c445c8b1706ae224c2c78889014a18444fd8c4518fa149405d40399216229c37781d104361e3c14f85db07aa1ccc0d386ed00d6034419e80d5008200e447884dd013103563338913125a14841c088810d621c5437040d1920e033c36281ab0e421c441c081828197158c2b0891b11fe120c3b4888b119209d437585e7108a235c2ed829f057a1bb42bc87a50f52065c1ce83c507d61ba414c84790a76032c10a84ec80a3044c02888db0f5e199c0ac868f0dae23fc59682a103ce120c2c6890711b2015c5488601186222e45d380d10a620fb431a88d70c2e035437a882b12161bbc04c40d591fe236433387af0542235c30b86df18622c5c1ab88930b1e120c2c68889014a184455289fb11b6241c3648b7d19e6343c2848d390bba33940a382d3123e22846468601195e1b9412486270296170463e86ef1101034608a805111b6244c3d7866702b21a3c36b840f05ca1da45d388ff165a079c241858d120e079414982a111b2015c54885090c0218d40c2861711ae034446b88ff0c2e06141728769186222e458b83571126163c241858d111202943088aa513f6199c3d782a10d922df44838cf31a1e236c69c89130bba10043e08ce5028e088409482dd0a1e08ca068c90b0dde1bac15d833b036613da04cc33b139a105a028c15911fe120c2c68aa500ae2a4458b8cf31a1e199c3d788db1a72244c65786a500a2236c48986a502b223fc02b8a9119e6199c3d78c311172099404c80ff01fa0404298868d08f61e2401581130f5e2cb4333868d05421b242988ce5162e0d5c449858f11fe120c2c6888916fa241c46c8aa51a1e142430088db1a7217746188ba70c6a029446b86170c22051c48f8733114206ec14482690879026608980d080a3242c63d86eb08fa014434686c90542074446b829f0ec21bbc46c86670f5e185c169833b0e9101463bc83f5114e33945be83570a1231142ee8c3111720aec3b484f70a1e033c596809913f6056c3088051012e031406a41f386ae14d45c289fb188a30c41358c3901ce31341e341bb8c4606dc0dc81fe828f31146188935195e0a7c31084df128a288c125412985a62182083cc8d0295) (q (ReplayFast.packedGroup 6 0x39c4e98533127606744df8a91167e07141f7802d0aa1017e13281e3040e22fc4808509005214fc0c381ff040606dc10e82b7015e20d43ae812f0f4e110c213855c80af045c4858401006216242c886268083003408b800b1202003c48588db12260444200811504ca142430081e3120e00c40a48631035217cc01c88db12260e5a01cc1e312020c845168029041e07f2006cb2d0016078c46d8913120223743528ce51a1e003c63e8c311172044c5d38b17154a029c449858f11fe101444480a50c221494483811712160444200811504ca14243008d39195e27ec01c857b05e6061c2c88c8d037a09240db81e110ee003201cc0390016078c46d891312022374352815911ae23fc46c8405120e045c007890b0222100408a84830f6614243008d390bba32bc2b087cd065e096c30b80410af60bcc0c380da80732c5c55289fb0016078c46d8913120223743528ce502b2235c68788ff11b200e40078c7d186222e40898ba7014e224c2c7840511120294308852516fa241c08a811709061ecc284860119e6123c1908d390bba32bc21e82890bbe015c48087fb10c6010202bc0a900be23fc46c84830f662a9402b84d111320bb202bc2e51216099410389fb00ae06dc43b80b480bf30e40f0853310d5015e33387b3076211a40308a9110aa0f4c26f862280832c5c55289fb03c61a946728d0f18fa30c445c8113174e029c449858f11120294308852516fa240408a890b04ca1424679848f040e09246468c3903c20e1400889d3021a0bfc09882ef0a66027c06082ec8073045c0058901001e242c46d8913022210040898ba711fe101408a87b3154a09942848601162e078c1908caf11b21a3434586b91116096c46e88d70eea2cb40c2861713f601040f1891311ba1a946878667120e24040078c7d0a1218041908d390f9a13841978039111e208c2c88501030e119a020c91b05ca177c16b888f035217cc014820f03f900e661888b9162e2a9405388930b1e222405286110a4a241c48085090c020a541498c8d03660734008824903c100466728901192a1cbc47589df03ea23d40c38ca710921b7a005c00b02162402005c8db12260e5c28486670f5e236c01c8115001604f42b085630ab2246c483883f086a242c37e86eb04a2176444587670f1e0f3446c80630d820a84403881f10421d2419d80950825002e46d89130072042c58b889302262e9c08b86d71a1e180433387af188a34e461888b9195e096c02b827b00be002c02b805f11b6244c14586d70022142433387af0dde17643c880630d82201c49186d503ca103c020890700d202e2005c90b18fa10040e58ce500161b243608099103e20844838b7b165a225421881e9166a2a9c54881b10a6a163c4a481c913fa184461c81e10a4a313440d8c81192e16a439788f5078622dc41788e506be2d94044409588c20392044c6d100f31fec3c9400b801601e202fc8db1226042c08a811705160c7436b85090c02199c3d7868f0d1a02fc51686d5030e017c3008509030e004433387af114e1bbc26c860910161f9202fc90b00be241c45f856b12362324223873e80bf100414580110b22008a02bc60111b6244c12d810b022a045c145831d0dae004428488ff080a185c48388d700ae236c4898601080a241c08a810b022e0a2c18e86d700221424347868d017e28b40678187121610042c880f880af015c47f88d90cce1ebc377891900c61b04150881f06761d2202bc90b080220ac2c882a303ca016c36a8187004500e6085803880a323fc24181ea808315ac33387af0196094436482a111b2017a01cc15919e6343c28486010cce1ebc46d8d391226177461888b9195e2c5c449805715220d5c2c78039022e01042b085630ab2246c4838b7d11121e2436486d7165a135c0448b1700ae2a440ac86670f5e01042b0856312362cb426b88db0f1200e42ac890706ae224c2c7888916fa343c6228d39186222e465788a707ea09444a2892f014a18440288c7b0a4a02545b28b6e812b2e1413581c718721cac6468c95194e23d42bf874716ca05d2044c90b18fa099401881491056103c4068b6519ca04540898a2d03522dbc5d38029030e08145c2822b01a60332028c9130dae045c01881490e4620ac20785bc808300e408b827b162e224c02b8a9106ae163c0ac8d0f0cce1ebc62288db1a72244c61888b9195e010455385351292014424585310d1a0f3430586c90542215c59686d701121ebc0288b2d0cce056430588570d1a1b242458531079a2c5c02b8041144a00e454885090c02236c04c890b128a235c14f80950db615f204ac90b07ea31ec58b835704f62a9c29a8d0f188a34e461888b9195e2df40ad8b850c22149464681130e4a2e9c13581c7187232546268ca7103623d42bf87468113241c5bd81c906ca10c43088935187231342c1805f121631f420081e103960e7c640887113a6007c00c84d501d9017e28486010f5e229c377894511ae0a7c3e885810e2a162a028cb1700ae01045128aa700722a440ac8cf30cce1ebc46d8d391226177404486670f5e025c46d89130d1e1a943458039022e1424300818b00be236c4898057152200e413d8041154e30c445c80310226236c30089130d1e1a9436a805118fa33943458b1711260d5c2c78535129233cc6878c451a7217746188caf174e) (ReplayFast.packedGroup 6 0x19415a82b10f8a236c6728d0113a634e46878384806f18c4088800b121e0a2c08b831d006e0104005890f063a0a2c01b88cb064e004448389010c02156412d81150a1200e2020c90b04ca100402e8052806f18c4088800d188a30c445c8113174e004458b8893120e101455380a70b1e1d8c052861112022cb44fd855904b604545bd800b121e0a2c08b831d19ea32bc0248c45186222e458b8893014e163c3b180a50c2227ec483855916f624042848601121e0a2c67a8caf00821ebc6228c31117218442ac85090c0209ec4878caf0cd20abc016890b18f6229c37783f5006e14942c08c8d08fe164c21787250ce21c545488a1d0bb208ec0928d0f110630e407d82f71a71010615c8041121631f400984010a4a01942db82b50182236c67289c31a7227f45b286e5187204ec0ba8709008d012668082bf064e012448385591202142430080388093242c63e80130802149403282b50182236c67289c31a7227f45b28c39027605d4023cd0f0709010619385591202142430080398dde1ebc30d8615120215f40138585109a212424440378b0a161c39f402d82be236a013c1870f5e1bbc2be83bd045e16142c387d480232404005890f05160034008800f0382242c0a4863080231ebc005890f05160c74231866906fe24042848601001a0444008855904b6166c2c4859d005a009c334814910ea242a013c631011a01ec43a890b006e099419c844f014500460898ba70016003458b8893022e30c445c8027154e029c2c78889014a18441cb8aa7162e029c59689fb188a30c40898ba7162e224c2c78889014a24d40888901022a243c18e828b021e062c07884630a12180467a8caf11b634e400a80111a1e1a9436a8a2d027a0a4c67280ef030e092404687eb187216444d485830dca189c13480bb03be22b201bc35d06da189a016c59d0b36243c145831d08c619a443a8056804f045c1cb8901022a236446d848302221ebc487828b063a118c334810f031603c42848601002a28b40778187002204f40a082930116096c4a3833d11ae10f404684b90b221b94313826903be1b2436182e10eea0a9c425883d06de19fa008c0f1086a10340bb400d804e06fc005890f0516004447f831d12020034483810f008e241c1bf80f1001e242c14882650c02078c2418117022a044c08886310526236c200818106ba0e4c1c882f50ef60d840c28049111a05c403b8486804f244c46d4011804e042c00840279226236a008c00d120e240408a801118f6242c0058aa5162e029c45a858f001a222461888b902262e9c46d8397014a18442928027165a0092013c8d911fe240446d8d390016243c145831d0022242c078837f072e044408b84831a1e02ac4538c7b1196118c334810f001a142430087b3154a33d465780150d4a28b46728539030e009c48086010a12061c29c853f162e2cb44fd8c311172029c45a858f1112044c5d380a50c220fd45be80ff0ac212bc4a38a9105320f9c1fb802d0fe601d409b87d7135207ca016cb7d167e270c5c280cd0ff213942a94027923624640e880630f0e1b2436082a102e6217442f8189032210e414c810102f2053c136822b0dd1009655289fb1a72029c45a858f1112044c5d380a511fe120c68780ab07ea2df46228c31195e061408f8761167e1584054891b187204ec48c8c4d0e56040c07d4015921e0dfc145807f081e0a4c2054011801624040068c31117204545528b17014e22d42c7888916fa343c487831d0516043c1bf80f11202142430088ff090633d46578117022604445d388db080234e45b28b6f170a004448782fb00fe0a8a008c011060a0bd42bd8ce5093e164412e853f030e1b9413486270c2e187459688d710d2077c4fd82c1019a22b463e4011921e0c74145843c801b23fc3d98051072e059401b400b837e002c0068901004a045400a8901004e236c489800f12160a4413281170516078c19081110c62100402e82b5002215ec21e4011920e22fc48085090c02061c0088835101e23843d3839a804f236c4898901001e242c14881490c6100960df800d00162404007802511fe1ecc46d891300a20e5c17c8036804b241c48088ff022a236c489828b1202003c48585a506fe03c414882650a121804241801503c60c8408b8111080a18c4149840103020ad4106839307220bd43bd8361040e061430b861d009222340b88201069e009c0158029036e0b7c29d884d109204bc0b080770c460c44187400d837e0032008c0b10ce9003646d8913072e044c5d3800b0082101445988db122624043008509001e0034088855904b6015c08b890b0802072c0ac8d0f0c2a186c596856b022a33cc0f183211a72267446b802d18fa044c5d38b1711662404284811100ae045c485840103962cb455389fb030a22fc08a803503c60c84144829505e6177c040805f10920b9413282070cce246c01c8c3111722c5c449858f0ec6029430885251a1e061401a89010a1232bc10e8025042202bc4e180ad060627f40f08c8d0d8e12f4008403984020d3c01581b701ea12a2016ca2d05fa14fc0c382c1005a09940f181a9007217ca016c2310016078c4808321145a30c445c8b171126163c3b180a50c222dec6728aa713f615ac218800f1216236c489840104ca31f42848601091e34e42ee8caf05ca2d945b789fd1872)))) (q (q (ReplayFast.packedGroup 6 0x1b6486890b06ce0ca4036890d056a0cf2056c06f012d02ae5bd8b85120e10c447f827b154e27b45b281a0811f023c1bc4037814e216401b407f99d201fa051c7250f9e23ac06c409d80de341c04bc097001102664668068812f0f8c034409591ea022e64089b300ff339c486807f0ffe0f8c0348009062a1cf404082cd19e50226674807e810f311438d8a1f0c21021665183b2810322dc39d407f916e33ea03dcc97195101de64a872c80eb155437d406f9a72148a034cd390a35008e011890480cf029c0d240658c0205fa031c8db12110186124890480bf03f41ec405d820a03aa02bc4730359014e31b88fc80a318d44844049808a0212023c2ad027501161ab85348087186423581d6808311bc0be403d991a1d6201cc24f127900de04389d480631494395402b8e963202014c6730a860b02013c8af0ae5002e488810b0015004e15381728017244408c802b0016240446d88dd00262444007890b0052241c01680270062045c48888db12260a1c480884f0a120a241c58297052a2374300835b00c6061c42886871116241c3d9890b0bbe0a4c20082e506361be4193832f05c211040e686670d8d00c648887b30222237443c89010c02213c284818710a2236c488800f121600b4343888b12261ed4018840103da1644172876906a100ae488811912022444009800f1216236c4898029120e052433781ed004e1ecc005802b00632404300884f0a12061c29c885111b62374488800f121600b4343888b0642244c43c87b5080216442de869104f21f34464402d92262444487828b107e21e40334029804e101448840279222046400589010c02142448888db1226004c007890b11fe009c48380290cde237442785391222003c485884f0a12045c42981cb00621a8c13f40298b8e00a2013c02712021804005850910a2050a015c2950c6100a633781490019009e488863f11fe236c46e89010c02002c1ad884f0a12061c4ce80130ab2243c18385390056244c488828b10f200d4007890b0c021b5c336838f04ca097442986a3052207e40c282310102168c02e809d048e02dc1b6800503ba18e2009c9110016004c0138013080a2442013c907004e04640144027920e063448588db12262374488890f063a0a2c41f886f08c604f433481190d061ebc46e88d9133a2404284860111ae0d6c1dd80630c2e068c36484851142189a009c00b031a242c34187af11b62444013800b0d061ebc46e899d1202180428488510ab2004c45f856b03a6199c25f88c9047a0b740318891088e1b24316867b08aa17840e140138ab2002c0c6890b165a236c48988dd133a244448085090c02243c18e828b002620fc3ad85c701e20dfc09f8293080201fc2c8834b0c4e16241dd4013962e224c55380a70b1e1d8c5bd8cf5121e156421888ff04f6002c0c68c7d12161a0c3d783ab188a236c69c891311ba23644ce8d0f1222240442785090c02235c65782eb0dae045c12e871b022a089c08984010c2a14941838539030e2a441b28ba703960b0434e86a3021204ec6728c8d029607dc16c8012804f241c013811900532404300850910a2074c4458667031a242c34187af11b6244c46e899d109e0d6c29c80630d921b0433d8695047222443e0870311921da403787dc804f244c46e89111202213c2848601121e0c74145883f0b8e03c41bf813d027e0a4c200807f0b220d2c31386e506b60c1c0c381df00c61192009cc81143a0492005c00b1221004648380f112c90036487812703820b5a005c03d0216004448385591202002c487828b001a0c7408a8111080a096c0c2801303c6003c48582910c620204013857b0879004e0098396804f2404007890b04ca00d40f185090c0200a407781af0b4602bc05b821d0089004e0898ba700222c5c4498907080a2a9c053858f0ec602944808b2d13f618042ac825b02220454284800b121e0a2c08b831d195e004c016805b0052009c0f28c45186222e4308890708622dec4858c7d04ca10040d485ef0a4a2d9464681d519ca2dbc69c89fd1a1e30e409d8175007100b60098113174e004458b8893120e101455380a70b1e1d8c0528c31188a24d445c861112022cb44fd855904b604542188b7b0016243c1458117063a32bc0ae86311872010c5b28583189a05d4350802d056a339401b88971a7232346878038806f18c400980430016243c18e828b0022241c48081150c02156412d8117005a0ad46728113174e2c5c4498405154e029c2c78763014a30c4622893502ba30e46268b6516f62cb44fd81750d4222e430885830862142437288db1a722e9c6578c8d1a1e00da01ccc7d190232442ea810d006f31f46408c970e5e311467a82c7043e24ec16c89be805b186c30a85591202142430086ef004e15f44268849145a16cc347841680271ebc48086010022241c2ac825b02220454284800b121e0a2c08b831d0026079402d8187005a240430081150a12241c2ac802704b500b64858265080210442f981a90b6e19a422f88270c4e09342c281628027044c5d38011162e224c4838405154e029c2c78763014a30c462289351172184459689fb0222002c487828b001a045c67a8caf0c6200dc074811d167e270c4fe8c390b0631340098011120e2404300855904b60454284857d0b0e00e2009c90b18fa004c200802d0276) (q (ReplayFast.packedGroup 6 0x3e0f0800f0126005201cc0ff072d00ae67a83c30e6e012c0378653001201a41f18d071282285464e8c9f11be00e200acc39189a003c47588df0056005200dccf511d600546408599127626fc00d82d9011d02c613a82dd05c2110c251402596f627f403680248117243447e89090c062e9c547808b01aa049405882a4811b036c47e4067921623f43c886ef08ee05ec1c1403b9206019c07f8911011a242c47e810b02262404484837d121a00ec3524067922203fc1ca88dd1211005e547806711f9003e64681e10e5633d400780170145003e646893513ee1f3c47a83dd001d0236046890910de2442046c905121e03fc4818011120e242c47e8603085e023409f891111ba042c20786a51202040c486408d91fa242c2178603120e240c48780f101fe00441bf891111ba0a2c08588ab08121b5c480833d0c6224340468509142e15da029c8fd121610bc274805312e5040e09e864e8083246c0204079988a01e207fc91301fe236a06acc31151e30e40458c4d01aa01b205ccc4507a61d3405c407980f202e207fc9031212044c48840eb82d224ea06dc3d70ed500de01b8902812b311404a40b791fa18341ef879701d5027645f80da800b02dc002809c81cf1d0c1dc401d803a1fec1f2406789ae019a007cc39189a274c6408025001d031654788fd11fe2a94064855680ff01ec07288f507ba33d407383cb00fd005e00b80c51351030e55388ff0036030a07ec045170903ee30685090aed03e63fb890081eb239c26380e681db15642d785110b7103ae47e8425094103a633e890081cf19ac1b1407b93b201ea072cc8d00ed036e487883712e1036647f87b30989035e47e846b0c0e1f6206ac13913a502c6058893a816f2c5c54788fd069a02da068c0e901a1034e1cc863281a30dcc09140cf9222078c35240cd951e094c47e403b8d1e00ea060c0c10a1900ee23b8766804331140528935007627dc1dc802110f9032e0928c808187030c16240bb818605ac06940b9988a04841e040b78c76155a05ac2cb1111025650980948007000c0cd40af993a327c46f82570ebe030405740b185920272057c0030bf502b61708547139502ae26a84c0814f02bc1ab409d937e134c0d0407f99ea1cf4487801500de339403f8008804b33d44878c8d008e1f3c47a83dd19023244012409986ce10041a3400f9922003a045c681011605ba04aca230b06022e1d588e8804b00544738ce507960b34012400f91ce003a03fc2cd013101b66188342802b323467a8c9100f623d44a0873d002a02b2025ccf5121e28444a0873d00de002403483e31a0e34246808d030ff233dc16d804a80cb11c43a2404b99d2108404240398eca095c0608038807b012c1d440258e6e027200accf5121e341c6848d011a061fe467b82db04dd003e673807e8017003c488800b02162402007c91311b5002e46e89110016042c58b400b995e002c6738c8d00da0fd4377803d0f6624444868287012a02fc46d81d10d4a079c0f282930162003c17584830ece2a441ab84ef002a187c39a8b2d09ae019419680870a4a1c944758b7d13862e14622818d1a1e2d944df802502262e9a012cc3119ce071c03087cf187223d42f4808a802b002c486891105d60a1c05f806d007a025400787b309061bbc48788db063a03c408b846316ca19a40c687670d4a1b5c055810b014e2a4408980151056004458b84ef06ae2e9c63d814d077e029459680870a4a009204ac405120d00f604a8911007a042c48040959226236a01ec03d11b901963778671017222f42f2403d922200f40858b16807b002c4868caf19ce244447f80b500ca236c646806d07ea003c175827b154e1ebc3778287017e17643c88a91006e28940ad8087022e1a940f282930162149439288eb007a236405c818d188a343c5b280b70bda025205bcb65122201b400782eb11fe09ec55387af001624343778287017e17643c88a91006e0194512815b010e02d408b86a503ca0a4c46d88d90f1e1e1c0c68caf188a00f468783f519ce323405b88af0f56173463d85250e4a23ac089809481731e3c3c386ef0ce2173445785e4816331ec2e8838102bd02565be8045170a30c46738ba70162071c61c87cf02ea025205bc7af0dde17643c7800f0c02199c2f287510e2a1c4c0ed83350f7e215420b820904b5019646e806d007a2444005890d050e019205ac911016e042c48040658dde199c3d7858b001e22fc2ac80bf0bb21e3c38a871300ca0c6442b8855016a0cea05bc91100162434036803d120e1bbc3d7828711ba02fc2ec800f117e156433387af0dde162c3a887150e26019418c8855083202d630a825a807b00f448988da807b00f4005890d121e23fc008839701571b5c19e403d807a002c486891100da243c140831d0f5e1bbc05a84630cd2025c2ac891104b5029e2ac899d04ba025e2cd859d0e7d00f60368b7b1222002c486890f050206341988c4511fe0bac6188caf059a33d46878aa7116a09ec1fa8ce7133a236c46e810b017e044c58b8767174e2cb40538a91144a163c02280ab0ec607243098a131872160c626881b02de1cac475873700de025c01e8d06816b244c46d406d80da236a04bc8dd1a1e025a058cba702d901b64898911121601b411b82350c6101b646e891300162434488890b00da1472057c8590981) (ReplayFast.packedGroup 6 0x32bc02e8027085222140308c8d010d009e02f80d31222078c48186d5006a033c48688fd12020c840318909022a0a24342800111b2235c4ce860d031601f41ed853b032a15242a7841502461e2c2e480f3004e173a03ec9031222078c069811700be1b5414a8293031600d403e8401051224040318909022a1a14067890d010623f4306808f0ab2023402883690b12189a047c9031222078c069805f195e033c48688fd1202018c484811501d230c454784ef162e0d5c2c78075174e12c45b283bf014a18443428cf3000217741998ce5165a135c46d8061191a021a02eca8f09de2c5c1ab858f00ea12c41df80a50c22240c488890716f610c420287a1154e0ee4002808e805b23fc55280c9080a00dc4838b7d00ba32bc016408f927600b2046c327121223f43068911000215640a980510aba165c46980ac80bf017c031890880bf244c46d402d80be27dc35d802d00ef012403d808e80e30f0c03b404d8ffa01344dd88f519220204025800900d201b4044807101e901660c78059080101de39b8a150119002e03b89090016240a047c8eb11ea1cdc046c941009601b403480098012034a043cc7d03c22df4485804511d61cdc025800900d201b4043894080ef01dc481401f9376089400f80c0811718344d2401b8036085a043c8f50f9e01ec057802c80ef044c488407191ce02bc4cb4019962e224c480813b13ee0ee400f801901561e82037c8fd000e07aa035cc4504d61ff400140639222044c481401d954e2cb45478b1709ae2404481801d120901765478aa5018a1b3202ac90500c60152006c8fd0f220172001c00d1376007c00c8002809f30c40274055954e2d944828a8f00aa23f2010c0a50276039c010403b991a00ea026c7cf00f60fd4047403b807601ec64880e0806f00dc5be8907009a03e405440638d3624ea007ca8f165a01bc47e800f0c960a1202ec475011900165968a8f162e135c002890280b7311454784ef06ae163c043871b014a02f401f403d89de00dc2c7803d10b200fa02ac2c5018603aa027c0b90d3601e2022c0450142078464e8c9f11be0764054402d8d76089200ecb7d120e2a3c03788fd01520074026401391fa11b4063400d988a032a000c0ff072e015448780ff12220a2c03b890706fe003447f88fd120621bc18e88c301e2043c36b89090cd2026c2d6810b022e11ac48084010c0e241450b808307760614168861700e6236c016882b05462574486800103ca016c1b6836b0f76189402e86d50bee03bc0c382690922077c36184c3054e004c035885d02ae01c419285b5009e154a02ac0ff072e244402a890d060a242c48780ff0516003447f88fd12061b54347891880ab03fc1cb80931212242c02a83311205015654784ef11fa003447f80c9154a00dc2c780771112024c5d380a51212018c63d890b121e03fc488828b120e0dfc5be807519ea311400b8caf0f7232341fa8919031a1bbc0508903165a230c02a80bf019a19a44808ce50116067c06b88eb038e21a439b87cf009623d403f8008812b045c149409390de2442031c06310de2442047cc7d1375022e01b81ce80933234024407f928201b40344077922201dc089890280ef003447f891111fa242430c89050ab2180c2d6805080df13bc053890280db341c2ff405f9876198a025cd0f00dd012634b8076808b149403b403f808a252201ec9c3129100ee4e98c828073246c058402f8132244a015c09d121d009645f80ec8037040402f400f806e2cb428c855f001e240a00bc3c9010d005605285d7010d003e4ee885900910036488800d10de242446d400d9222243c07f828b001e21bc5d38903151e13bc59680a7016a029401d89070b8e21944808b1709ae01842e286130022003404a8c45120a020c48488fd0c062d941bf88c30e4e026c0788b7d063a343c00a80ff072d005636b84fb067a16b43188401027a32344868ce501d2016c2c884af186201b446b88d901de061c3728c7d03c232043f5802910d203943e78c9102ce00aa006c5c7120619bc006400f801e2a3c2778903165a029c2c78911121e0c7407f828b0072042c4808b17007624140898909080a2a9c00b894900ea2e9c05283c90b5a23f4306855900a2061426b80830862343c199802d03c6033c01a8c7d16f627f4447890d19ca2d9430980ef0ae214940688c31187207840728caf0035003e54784ef12062cb4053858f1222243c07f828b0072042c4808b17007624140898909080a2a9c00b894900ea2e9c05283c911fa16b423b84d70dae045c20084311a1e33d46228087195e00544888903121e03fc14580390216240458b8b2d007624140898909080a2a9c00b85ad11fa18342ac80510dae045c2008ba7001e27f42c885890c49003e62289111206243c07f828b0072044c5d38a8f09de2cb4053858f0216240458b803b120a24242028aa7002e252405288fd0b5a03a461886d7022e135c03a83c9010e32bc04184010862343c04a800f11fa11dc480860d085e229c12c8386801f31f40f080e5001e3394352833d013220ac0198b7b16ca1c2c3e1806d004a07bc64088df0176316401e807e802b24346738367036a0b34352833d060a02644158283017e2d94194843f007e323449c8375006605145bd837b0ece037c04587c3012a038c051826304be09dc46f8273005d))) (q (q (ReplayFast.packedGroup 6 0x7648888fd00e61d8200ac9110d4a079c14386d71055004600988fd08e20004480856b123618343d78911000e010422b86ff0f96195c01582e10b5a0662007c8fd08e20004484856b1236183435b8025008614c400e82e111921da432b400580522c5c0098ba7151e13bc1ab858f00ea2424486801b186212c400a8aa700b6000446d85dd19ca31f459684d7120623f4480860d188a24445b283bf001e02941358021126a1ff40248005025a043417f81310852221431d867306822df400f807900f619ac0388cf30516008a002c015120600a4484890d0036000446d88fd120218340028013188a2424486801b18622e9c5478b17165a135c4808015154e2d94007826b0ffa13bc1ab858f077e029449a802900ea12c402d800111b61774672891118fa0a241458cf3006e00ac24e8caf004d001600285590ad600ec039811500a100160098c4518622e9c54784ef162e0d5c2c78b65077e029449a8c7d165a135c4808aa7001e008403a84b100b609ac3fe8049000224342ee8ce51222020c48188fd0c1a2df4002806b006a015403d80bd132e19ac016801119e500ee47e84710ab21ebc00086671222010437f80970ec10056484890d003630c400088db0bba339463e8a8f162e2cb426b8903174e13bc1ab858f11fa24043068013188a24445b283bf002a029449a803b007a04b4086813108522214339834116fa1e8400c806b006201ec6468c9100e2008c679403d921a242447e89010c1a000401e84710d6e15ac01280430a62246c04882e0807b00ec484890d11b600a448089110106240c47e860d00222424486801b1862000446d85dd19ca2a3c58b8b2d09ae2e9c6798036804720fc1bf86d70b8e04f4200876c802320fc36b85c70022008a01dc013188a2424486801b18622e9c54784ef162e0d5c2c78b65077e029449a80150002236c2ee8ce51202244463e8b2d09ae23f4306828b19e600ec096810d026210a4442867306822df43d0801900d600c403d8071191a324201dc911051633cc1448909121a006c618800111b617746728ba711fa2404306803708e21adc2b580250086246c29880b2806f004c6228a8f09de2c5c1ab858f16ca0efc0528935002a31f44808b7d00c21e8402387fd00d6012403d8c8d192200b403888df015e26f2014c903121200a4488828700ba1a9448388db03ce1b5c4154029951e13bc58b83570b1e01d455288fd11fe032401f8013174e029400b8909120600a463e8b2d09ae311448688db00360174618890716fa00dc32c81e10ffa012401aca8f162e03f46188001121a177467289011222020c63e8b2d09ae240c5d388fd0c1a004c5b2806b009e01ec335802d19e60a2c41f86d7022e0504011c4010b22103c09e8911063a000448681510516240408a86d5111e061c011402d878601c439b88df0096093c004803b00fd00a6098810d025a23f423b80d900e623f447f87b3013d009e4fb89bb00ed007629888fd1116190c3bc401b920223f4074852f0035004e00981bf1205004e0318909008a018c48480d300be23f448180cf121a00d403289110b5a240c01a8911004e0c34069805f019e2434480808300c624244ce800111fa21b43d78667007a004c3bf88bf0886232439f401380c62424069805f1206033c48680351202244447e8027061a03bc46d802d19e62a3c2778b1706ae163c03a8ba7089a30c4258810d025a19cc2148131005200042ee833318fa339459684d711b2235c44480a50c22323465780a111d61cdc025800900d201b44a088f50f9e078400e80a90026110459f88630ede138c22540658e16241a022c90b0666240a01ec00111fa1f2c3e687691116232409940359222009c18680d300be240c06789010106018c47e860d007a2444013830d00be240404188fd0c1a00d42d68186806b24442d6800101a6017c48180cf121a1d74031890911b600b44888027061a240404188fd0c1a21b401a8063174e2a3c58b835716ca240459684d700c2018c5d38a8f09de2c5c1ab858f077e02942eb80d300be240c067890d11fa03a461886110002242446d802d19e617746728b2d09ae0ccc6578c8d010d00f601e85ad030d00f648489071222236446b899d0b5a0004486875d12121564480856b11fa11c4488830d00be020c30680ef10da01940288769119218540dc82b71142190411182e10a8a107448f878b0f01006e4808001016e006a01ac8bf08e215ac2ac80650ed2014433285970d6100a648180631212017448389110b5a2444031890911b623f4480860d133a017c0418027061a240c069802d000e00d46468a8f162e2cb426b88ff01922a9401e84ef06ae163c03a8ba7014a0f243d9806f006e184c00080cf121a33cc2ee833318fa339446c88d701d203bc618802903c201143e783c30e6e012c004806900da250465788f480bb23fc2028910806b23f408d812b030e17842f8402d92220a4404a883e804f0004069805f1206033c48685dd00c624241998c7d19ca2a3c58b8b2d09ae244448088db174e13bc1ab858f00ea23f40f1848f0d0a045467980e9186212c45b283bf014a184401680d300be240c067890d11fa240448880631212078c08a80e918622a3c2778b1706ae163c03a8ba709622d941df80a50c221a1467980010bba0ccc63e8ce5165a135c46d860d091e) (ReplayFast.packedGroup 4 0x343c886ef10e61a9448688a70dd6222c07d4003920224440418c7d151e2c5c59684d712062e9c48484ef06ae163c03a88fd0c1a004c622800311b600544838b7b0ec610c42ac80a5002e001447e8911050e02fc46d8015120e11c400088bf120215ac00387af12220a1c05f88db002a241c2ac88fd08e21a940f281e70dae1d84318802f080201cc01980410f861bfc1334007800e00440208057025a04343e58038800b2d943d083b9008e0074002842910510016009890911b62d941b38911050e339c3d780bf002a241c2ac8b7b0d4a07940f38caf060a31f45d380010cce311447e84570d820a8442b80590ec218c428e861511ae00cc36f87c301ba00c40f881ef032623ac6188c590a4e3234026400380522404488808318fa240c5d38909151e13bc58b83570b1e01d400987af0002199c47e890d19ca00144838b7b0ec622fc23885590ad6029448d80170006022c3cf88a30c3601cc30a804105421bfc1b8400396ca24040078aa700263114484801b186224d447e8471000215ac48d85590862236c2ee8a8f162e2cb426b8903174e0d5c3d7866712221e8400c83b90ffa0124001807b078600440a8876105a201cc30a88d700820a8436f86ff0cae03dc368866b142a0204025800900d201b40448085191a194a00fc91311b5)) (q (ReplayFast.packedGroup 2 0x6000891311b6018c48440018f5e000448586ef11fa1e441cb887312060014001806312110016352890c800723f4000890b085e180c45380670a0e1e4437789030006014c2bb4003837e2402000c0011222042c4814001800223f423b80631211000603180d31202240c48488fd0f5e000400f8003085e) (ReplayFast.packedGroup 0 0x482800b11fa000423b80631211))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008808000000040000000000000000000044020000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008808000000040000000000000000000044020000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008808000000040000000000000000000044020000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 77, 86, 90, 174, 207, 215, 219, 234, 251] 0x800040008808000000040000000000000000000044020000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
