import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xee15c1b817)) (.fork (leaf 0x17627c4d81b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xcf597242)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21e434867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe75c7250)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1d432845) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdcdb2362)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde1ac3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc05792f0)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x16e27c4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xf5de4258)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2744681d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd65a5348)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b43582d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11b806)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2644a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee5d5254)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de33c5788f)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2744688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe25bd24e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc758730c)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfcdf225c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1422741081d)) (.fork (leaf 0x1422744a88d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb355f2bc)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a22c448889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea5cd252)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xee1a433863) (leaf 0x110619430))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e821) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19224444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdfdb824c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c436869) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e82c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae35469853)) (.fork (leaf 0xe619c31823) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4d897) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12581a)) (leaf 0x1762cc49833)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1da1b43584d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbc5712e0)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf1ddc256)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c63857)) (.fork (leaf 0xd219c32849) (leaf 0x115623444))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1622bc568ab)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe45c1380)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcb58f240)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xff5f73ec)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c6384f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xd159b244)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1b43582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb155b2b4)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x129822)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4e899) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63dc79873)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12689c)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11e88c)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x6a054)) (.fork (leaf 0x16e27c4b817) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf7de825a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021e43a839) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd85a9248)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb956b236)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12b8a6)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14227c4e89b)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2444788b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe35bf37c)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120890)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d81b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfe5f525e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xce19431823) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1422744681d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd4da2246)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5563234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1161f7)) (.fork (leaf 0x16625c49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12a8a4)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde1a433827) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023fc4087f)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11f88e)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef3dc)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca19431825) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1942a845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c4768e9)) (.fork (leaf 0x2022043e841) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdbdb035e)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b634c4d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x126645274))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11d80a)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7)) (.fork (leaf 0x1ae2644b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf3de0258)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21a433829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe65c5250)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d42a835) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcd593242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x130830)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be344678cb)) (.fork (leaf 0xbe15c2781f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda17426845) (leaf 0x122894)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21a433829) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe7dc8250)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xba16c2a853)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdd5b3364)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc157b2f4)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12d8aa)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e234467851)) (.fork (leaf 0xe619431823) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a869) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124898)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda1ac3284d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb8569236)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16a2744a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeedd63aa)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17e2dc4f897)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744680d) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x116a2b)) (.fork (leaf 0xf21d439865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12222408809)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12f82e)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619c32863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x1422744a81d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x123896)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23646a859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb4561234)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x12e25449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba35469855)) (.fork (leaf 0xee1bc34867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844f899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f63cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe05b924c)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021c434831) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2402803004003004)) (.fork (leaf 0x1722644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfadee25c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac31823) (leaf 0x1338b6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x20230440841)) (.fork (leaf 0x17e2844f88f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142854))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b634c6585b)) (.fork (leaf 0xda1942682d) (leaf 0x125643484))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbd5732e4)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x5)) (.fork (leaf 0x13e2644b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12c828)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d21a433865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc5b8b3)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1288a0)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x121812)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xffdf83ee)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de37c678cb)) (.fork (leaf 0x1021842f821) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2744d895) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd1d9c336)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3182b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb255d2b8)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe95cb252)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844f89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdf5b724c)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0xde19c2782f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7506a)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1c61ac33863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3945686d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd95ab248)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xba56d236)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf0dda256)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a433865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da394568a5)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4888f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe3dc037e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc32855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfedf63ea)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619431843) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4246)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a859)) (.fork (leaf 0xe21b435865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb6565234)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xed5d3254)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea3646a895)) (.fork (leaf 0xce18c23827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17e2bc4f88f)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e638c698b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12781e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc6d8623e)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x11620c05803)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfbdf03de)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e635469853)) (.fork (leaf 0xda1a432845) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x20220438841) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdc5b1360)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x13b846))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbf57723a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x4e01c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf4de2258)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21a433849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be36c678cb)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xe6dc6250)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da394718c5)) (.fork (leaf 0xfa1d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xce595242)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x101dfc260)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1121cb)) (.fork (leaf 0xfe17c2b84f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ea1d432835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x122814)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21a433849) (leaf 0x13783e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe75c738c)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca19422825) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb215c2a853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdd5b324a)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1de1bc35867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc0d7a2f2)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5702e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12d82a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234467851)) (.fork (leaf 0xe619431843) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a472869)) (.fork (leaf 0x106a0b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x124818)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1b435865) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb7d68236)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2644a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee5d53a8)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ba3544e895)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe2dbe24e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc7d8830e)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d88b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfcdf23e2)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0xd619c32863) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2844e895) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x123816)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11a804)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xeadce252)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ba354698c5)) (.fork (leaf 0xd219c31827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023c440871)) (.fork (leaf 0x1822844f899) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15226444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdfdb836e)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c434851) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc4581300)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x610a212422843084)) (.fork (leaf 0x1422644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12e8ac)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31843) (leaf 0x133836))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2844f897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021fc3783f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12589a)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfa1b43284d) (leaf 0x125643274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbcd722e2)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a815) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf25dd256)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219c32829) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x128820)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e639471863)) (.fork (leaf 0xea1cc2a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcbd9031e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xffdf825e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3446784f)) (.fork (leaf 0x1021842f851) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc2b837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd1d9c244)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3182b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb1d5c2b6)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1298a2)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x20238440861)) (.fork (leaf 0x14227c4e891) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x18628c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdedb624c)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13c848))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc2d7e23c)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x72064)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf85e925a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xd619c31823) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd8daa248)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1b43584d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb9d6c236)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2744c895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf05d9256)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2ec4f89b)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe3dc024e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc9d8c240)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfedf625e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac32863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2f45089d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee19c2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd55a3246)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb5d64234)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16626c49883) (leaf 0x148860))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xecdd2254)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235462895)) (.fork (leaf 0xd219c23827) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17a2b44e88d)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63cc59873)) (.fork (leaf 0x13623445883) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc658523e)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22844c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfbdf025c)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e635469893)) (.fork (leaf 0xea1b434865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe15c27847)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4748d1)) (.fork (leaf 0x2022043c841) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdc5b124a)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f636c6585b)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11d88a)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x87)) (.fork (leaf 0x16e27c4c897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf45e1258)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21c434867) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be35c678c7)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe65c5388)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239471865)) (.fork (leaf 0xfa1d432835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcdd94242)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1308b0)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c6584f)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da3a472865)) (.fork (leaf 0xf21dc33857) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd0d9a244)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe7dc838e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12681c)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11e80c)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf75e725a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c48851)) (.fork (leaf 0xe61ac33863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239454869)) (.fork (leaf 0x1021e43a859) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd7da8248)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63746d89b)) (.fork (leaf 0xda1ac3282d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb8d6a236)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12b826)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be35c4f897)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe35bf24e)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d439835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x120810)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12f8ae)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xce19431843) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2844e88d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd45a1246)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb4d62234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x112a23)) (.fork (leaf 0x16625449883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a824)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1a433847) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023f44087d)) (.fork (leaf 0x14227c4c821) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f63cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe05b9370)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11f80e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22644a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfb5ef25c)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1d432863) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda19426845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023c4778d1)) (.fork (leaf 0x2022043f841) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdbdb024a)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f636c6989b)) (.fork (leaf 0x1da1b42682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbdd742e6)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x85)) (.fork (leaf 0x16e2644b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12c8a8)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c4b857)) (.fork (leaf 0xe21a433849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63cc5d8b3)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe5dc4250)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121892)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1005f93f0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021842c851) (leaf 0x131832))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2744d81d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd259d338)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb2d5e2ba)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a228448889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110619268))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdf5b736c)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc357f2fc)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x79072)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf95eb25a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae35469893)) (.fork (leaf 0xe619c31843) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021f43a83d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd9dac248)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be36c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbbd702de)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf15db256)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21a433865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17e2dc578a7)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4888f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe45c124e)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcad8e240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xff5f725e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd619431823) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xda1ac1682b)) (.fork (leaf 0x13a2544681d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4346)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0xe21b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb6d66234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x13a2644a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeddd4254)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde19c23827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be33c4f88f)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2444688b) (leaf 0x144858))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12789e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc758723e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfc5f13e0)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1a432825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee19c2b847)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x20220430841) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdcdb224a)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0xde1ac3384f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbfd782ee)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf55e3258)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21a433829) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe6dc638a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da39471865)) (.fork (leaf 0xea1942a835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xced96242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1025fd260)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x405e1a98fb0a02b271c25f901385ca0c62808c6f10d021b52807c6590cb6276a806c053009e014431d87b913853aa67548fb0a0173eec2d488370b39402608789bea00f327c7df8ca0a00b06dc4e15003937e042c73d8110a003069c36b4e8386163a0c1894fff93821b5452d86d29ffb2c0c5828ffb8b6602344e44fdb8b92028c4e24fd597123ef45c54fd7974e2ea47f2cfe50d2205ac4e24fe582d2270a7f0cb97142a2e627eecbc3178a3f660c8819d13821abc4e14fe7976a3f145db4ff796ea2dcc5a38a1116913c8e5ae80f716bd3fe67fc8b6f16ba2d7c7f68ff91fe23f8c5b78f23163a2cb459f8ff91fc63fbc5b78f2316e22d545ab8b4716922cec5958ff716353fb65988a0f16653c8e5af8b5d162627fc58a4ff99ff23c8c7f18b2f1fe22c847f68b111fd22c047f38fd91fba3f847f28fd71faa39547298a909fab3f5454f4fd79fae2ab27f2cfe5156d3f867f08ac49fbb3f7456a4fd99fb22b927f3cfe715e53c8e7f18ff11fde3fa47f58b43168a2cc45998b2d163a2c7c5898b15161a2bec5768f231fbe3f6c5668acf15922af47928aba9e472b7456b8ad902023c8a7fccfe31fe23fbc5ac8b5b168e2d247fa8b3f165a2c7c7fbcb0b160627dc5824ff596922d1c5988a0916653fce7f98ab91f722aea7f9cfdb15793c8e31b89be9fc72c8c7e18b249fe33fbc7f68b0e9fdf3fbc7f88fe31fbe3f6c56f8ae115b22b345678ac9157a3c8c55d4ff19fd62bba7f7cfe915f93fb67f68feb1fce2bc27f6cfe915fd3fae5738fc115d13fa657a8fbb15ed3f9e7ec8fe315c53f667ee8fd915a53f767f08fdd15853f867f28fe115693f967f28fe71ca639445474fe79faa2a727f2cfd715553f8e7ec8fdf15a13f667ee8fd915813f767f08fdd15653f867f08fe31ca2393c5464fe39faa2a6a7f0cfd715513f7e7ec8fdb157d3f667ee8fd915613f767ee8fdf1c9e39345454fdf9faa2a627eecfd7154d3f6e7ec8aaf1fb63f747258e49150d3f767ea8a949fb73f5c5514fd99fb23f6c7268e4b15113f6e7ea8a969fb32a947ebc9b915413f564da8a929fa7002452c800a9fa3002452b800a9f9f002452a800a9f9b0024529800a9f970024525800a9f93002451a800a9f8f00144f580069f8b00144f480069f8700144f380069f8300144f280069f7f00044f180029f7b00044f080029f7700044ef80029f7300044ee80029f6f26ec4db89d69f6b26e44da89d49f6726dc4dd89d29f6326d44dc89d09f5f26bc0054fad9342002a7d5c99f00153ea64ce800a9f4f266c0054fa59276002a7d1c93900153e8649b800a9f3f24d40054f9d91d6002a7cdc8e900153e66473800a9f2f1fec0034f958ff2001a7c9c7f7000d3e463fa80069f1f1fcc0034f8d8fe2001a7c5c7ef000d3e263f680069f0f1fac0034f858fd2001a7c1c7cb00053e063e480029eff1f1c0014f7d8f8a000a7bdc7c100153de63df800a9eef1a940034f758d46001a7b9c6a1000d3dc634f80069edf1a740034f6d8d36001a7b5c699000d3da634b80069ecf1a540034f658d26001a7b1c67300053d8633880029ebf19bc0014f5d8cda000a7adc66b00053d6633480029eaf199c0014f558bba001a7a9c5db000d3d462ec80069e9f175c0034f4d8baa001a7a5c5d3000d3d262e880069e8f173c0034f458b9a001a7a1c5cb000d3d062cd80029e7f16640014f3d8b2e000a79dc59500053ce62c880069e6f163c0034f358b1a001a799c58b000d3cc62c480069e5f161c0034f2d8b0a001a795c583000d3ca62c080069e4f15fc0034f258ab6000a791c55900053c86003855700093c7e003855500093c76003855300093c6e003855100093c66003854f00093c5e003854d00093c56001854b00013c4e001854900013c46001854700013c3e001854500013c36001854300013c2e001854100013c26004853f00153c1e004853d00153c16004853b00153c0e004853900153c06004853700153bfe29980089dfb14bc0044efb8a56002277cc52900113bde29380089deb14940044ef389aa0022778c4d300113bbe26880089ddb133c0044eeb881e0022774c40d00113b9e20580089dcb0bec0024ee385f20012770c2f700093b7e17a80049dbb0bcc0024edb85e2001276cc2ef00093b5e17680049dab0bac0024ed385d20012768c2bb00013b3e15c80009d9b0adc0004ecb856a0002764c2b100113b1e15780089d8b0ab40044ec385560022760c2a900113afe0c180049d7b06040024ebb82fe001275cc17d00093ade0bd80049d6b05e40024eb382ee0012758c17500093abe0b980049d5b05c40024eab82820002754c13f00013a9e09e80009d4b04ec0004ea382720002750c0b700093a7e05a80049d3b02cc0024e9b8162001274cc0af00093a5e05680049d2b02ac0024e9381520012748c0a700093a3e05280049d1b01d40004e8b80e60002744c07100013a1e03780049d0b01b40024e8380d60012740c069000939fe03380049cfb01940024e7b80c6001273cc061000939de01580009ceb00a40004e73804e0002738c025000139be0028023000d39b60028021000d39ae002801f000d39a6002801d000d399e002801b000d39960028019000d398e00080170005398600080150005397e00080130005397600080110005396e000800f00053966000800d0005) (ReplayFast.packedGroup 6 0x158c36b51e993963e2c7c2890ca3cf3efc16282bca3cb16ac39a514d937a0f7c1eb914d2125478e4e58f951f1a24428f0c5e30ac215728efc83b0b4e16728eec6332125476e4e589c70faa245c7c58f95102d476647287e6a3af3f947ed8751044547564df919f23a717842f18fb2a3a327144df85bb0c7a3d443ac51cf9ba611ec6ea4f3993861ba47b38f391f6d47364e491c914fe219a8e5c9cb122629e448a4f53937e3d247a9863ca393217c4e44f679386456c7b386e8a38f0cf41998fb4a38b270c3dc868f22b5470e4e2851b237a47064e29169237f025c7da51bd938a057c8b551bb9abe3584892889d139146e64e7896314fe25aa80bc34f202d46de11689c4a36b3a8474d8216a367273425f8498a36313c48d7d1a1139546b626e89cea3571ed431d51a9938e41947da8049217d469e1c48ed7071d469636889c0a347271c202804f06313db64e18f651eda1b9a8d0c97d09ea273a8cfc9bf0c7e45cc8cec64b1f6d466e1188233046e3ed4197918513b146660e981d51f6146561898e83139611342228ee32329465e83f803701d5465675c8fb4a32703641e4519192f2272a8c7c49f095627628c6c62b1379462e0f181a1052a09928c4c4f9046e08628c3c1650445461624f83310625460e0ea8076a30308cc0e98145043945668ac805713853ebe23884731f693dee7cc8f7b1f5e276a8bfc0c501923ec28bec43508663ec28bdc4a1095a27628bcc9c7063a0c844f89111137d45de4bc916ea2eb27244328a7910cd45ce4df863f1e8a18ea8b8ceb11d7e119a8b7c861139145b648789caa2d708cc1155169844608a47589167846a3ed28b2c7990f3a26f41f3808901d1458e842838b22c3226444f8fb6a2bf085c4f9821aa2bb12a44e6515b8dca270a8acc0590afa271a8abc2dd07520e2a874c51321d141be8378490a2ab169c31251538e121c344ed50c190964302877ce171c3243bc4c089c8a28712fc8a15151911e22347db514f89fe0db28a6c5ad1391452e18d89c6a2932ffc60a5147989208e4625514591b623028a1c2e50645450652f8644a27f044c4df513d939a109c89dc4bf225544e643489c8a26f3cf47ac8fb2a26b27342139133898244aa86ec98d21b9427e2cf90c6a1ab270c86a8a1b213d44c6358912f8cfa19d2896c9cd091e29342495103939a12fc881512b891e2732894ce031f9a3812851c7990f52428c893ca2f04cd44966af839f1ac1448e08a89bea24326fc4fd810ea23f259c53b896ca23b0f2452283c49fb702847ed89bea23734cc6a351199b363f2c6ce51139c46444a88bc8db222b0d441e25105884e1362883c60d0c26441c88250e7a1ce38b2889d0e71c5543de87b89c8a223238c20389c6a21f179c313510d89c228b426c510ba20e1902884c26914560992883ca5d0c85441630686130c81440e209848ea20327043688f6d0d9d43fe471857721c143f62f0859ca1f7106c4e550f989e6137287bc36f14720dc287ac9c10de219dc36b50f38de61bdc4ed50f19ba611d46ea50ef9c2e140470c50ed9266123a875c81f14c22072874c1d709c5439e7138fcf1c51438687089bea1cb26fc2bb90dea1c71cbc3968fb2a1c318ec534863ca1bf26fc3da85e50c7543764c889daa1b71cac3948fb2a1a343444de50d9948e0f1a86bc1e704c943560df89c2a1a71b9453886e6a1a318945348622a1471ea485150cf93821b3c53886cca19b262c4c789daa1971f8c40a50c99f2e3eda843d0871391431e425872b0bda1672862c467147e11a2861c6bf0d8e4072860c8491f6542fe4e390bf147a0c6a85fc31f138d42f639389cea1773f3c29650b982a61a244e550b7939611142268eb908e23ed285ac9c302ce130480250b38982130c37250b1938a264c3ab50af9f7a1c7c33d8674a15b059c23050ab939e1c7c854c97f12c9429e4de827900fa03b2852c27903ba09aa851c1d104dd42861ce83991f69427e0dc89c2a13b1dbc38487c2a1371e7c3d289daa133273c4b58a8312cd425e4de808904f203b284ac41509c5424e31489bca123109c847c51109b142164429084a11b231446189daa1170f741e3908986b60d747d850879f1e2194842c8891f6d420e31689bca103270c37484270986126283fc11702323ed283ec9c50a260274111507b94621cd283cc98912fe137a83bc51309b141d6415882f1f6541ce1ac83571f6141c64e2822d143a08a2837c42111e6272a836c3dd137941ae40d89c69f1f27244308f8f10c941a680f906786960d1c7d85065864a0cac7da50639c8e395a803d007195541868038ca8a0bf401c653505da00e329282dd00719453f9e7f38bc0a0b33f9c5df50579fce2ef282acfe71775414e7f38bb89faf3f5c5d950519fae2ec2827cfd7175d41367eb8baca0973f5c5d54fd59faa2e52824cfd51725411e7ea8b90a08b3f545c750439faa2e32820cff9170940fe7f18b2ca07b3f8c595503b9fc62ca281ccfe3164d40de7f78b0a9fd33fa457d50359fd22be27f5cfeb15d93f7e7f58aea9fe72b747f98fdf159d40ce7f98acaa06326ec3f2502f937205b2816c9b502a940ae4dc805ca05326d401f502785a61f5c4e5502592fe16c439a5023937e027c202810aa04320d441e83fb0789407e1eb83c6a03b270c3778a610dd9406e2ff89ad0f1d40664de803b01d1)) (q (ReplayFast.packedGroup 6 0x76c8fc534d8c0a1c64805534b872627f41c65349937a189c5319082a68f099c510826a9fa30f6c7e884ab0a613f4e3de8fd3126223844d9534589be273a890d121227d43ae87589c6a6873f0c05c53418dd2270a99fc6ef13854cf626f89cea67713644e753398eb6271299bc75913894cd637589c2a6671bb44e153318dae2702997c36d13914cb67df87cca65724444e553299f9e268a993c815138d4c967e88530a64703b44de53218c4a26f298fc62713794c767e185dea637219c4e4531990c62722817cfe5205d4c5e7df82bca62b21944e453139f82164a988cfcb11d94c3e40f89c6a61b20744e3530b902e271a984c819138d4c1e22289caa60b3ef40a1530386d62722980c36f13914bfe1b989c8a5fb3f2c20852fb86e2272297ccfc50d4d4bde7dd8076a5eb039c4de52f381e226f2978c0e913794bbe07589bca5db03bc4de52eb9f7200b2974c1bb13854b9e22689caa5cb11244e552e3888e272a970c44b13954b7e7e28184a5bb06b44e052db8352270296cc49713994b5e24889cca5ab12544e652d389262732968cfbd0ce94b3e11389c4a59b08a44e252cb844a2712964cfc905654b1e11589c4a58b12644e652c39226272a960c91513954afe36989c0a57b1b344e052bb8daa270295cc6cf13814ade48b89caa56b3f444d852b38642271a958c319138d4abe4b389cea55b25ac4e752ab92c6273a954c90d13954a9e4b689cea54b25a44e752a392ca273a950c10d137d4a7e08589bea53b136c4e7529b8c8226fa94ccfbb0b394a5e32289bea52b18ec4df52918c8626fa949c63d137d485631f89be9fdb3f4c29a526f88ee11f44ec5047a08e49bc5be8b7f16ea2dcc7fb8fed24de2df47fb8b7316ea2dfc32889bf16be2d8c5a692151662036c5994fed937a047c5ae8b63169a48547f4cb31019e2cca937d26f1fd22d7c5ae8fed1fd22d74949926f252248545a78b35207247fc7fe90351fbe484c8198ac713de2b22949cfe916ba49bc4de8b49169a4a4490a4fed968e2d347f69214a5232cc40618b32a51f074414a8270a51b357c8a88d60a51706ac4e0528981ae034c7d85287937a1e5c2d89092a50b270c0cb816120094a0e4d683c4a5032fe437c8bfaa4ff0cfc8508374a4fb107c7d8527b9fa614d293cc111137d49de4de80c1023a03aa93ac8931136276a939c4971399484e9098ada9fd33fa45b350efa1de3872938d0ef1c3549be7f48b689ffb3ff458351ffa3fe2c5a8cdc23504663ed4165919b062549b64e2809f0546480a935c6e71385499606e81db24c949a610c8a170439499e687832d1a2149967dd834b23f1498e6248765189549866af888b1ac1497e6248767189549768018fb4a4b70c2c76d830ca4b3270c3da856b0ddd495e38281cf1f6e49567e38fb4a4a7321490b8c82a4a3315c62c8c49189630f45198c34a49f22544ed524d8eae2712925c3c5140e0f3a924c9bd01d2280c073524785ca11aa922c16708d1490e18989ed061d406683689bd019a4062920d08909c548fe4e2851b012e480a91ed1590af626fa91dc9cd085648e6260848ea46f272485089c9067e0f5c1b9523588d228fc233523381b209c2918c1bd138548be0b28163138a1ec44e1522d867e0f2a915c9c707fe46a2914c9cb059e13fc2225227910e220c4ed5225905a20c4847d08f139d488e4e582cb08e21122910c9bd01e227b4076521f938a027c90ec51b2405486e4e28231045548664e285c72161485e14c82a1138a1eec4df4ff384fa099a820c1eb03d23ec2791c5c70c75443688689ce9feb063c1334fe3a172457a7f8c3b5111627227f7c5770af23fe618e89c6a07b272c20d84a5088940fe7dc855ca173054485c89c09fab0e1c6a54fd7892627327f3c83710663eca804c9bf201227f408a4fe187360e5c4ec5211a4223f847f38fd720922e947ea903f207a3fe47f78ff11fc62e145b98b8716623fd47918b3316622dd45b98b03160a038c30489bc9e472c2c58f8f2316662cc45ba8b7316262c5407a8631137d3c8e5968b1b16562d045aa8f2316d540f681e8b3b20823fdc5a8503fa0823fdc81f8b5516da3fe45c34fe19fba2f3a908cbe317c248445e88fe117a548468248ba120a241647f5cfdd179941268248feb1fd22db4908903f16ad3fae5c18fe916ce2d745af8b8116ea284c5b94fe9a4222d4c5a88ff5242b40ec59b5211a07640f459e503ba076484490a8fe91fd6484c7f952159ffa2c22908d1ff1631484e9099211137e2b5c2bd8ad8a427271c9099211137e2b642bc8ad6a427270c56c805b15ad484656b915915b1483e6488fc9192548366658fc71999482690489bf1b2210246c752099b1e44446c8520ba41648244e58def125a37c2905c9c11bde12dc6f852099bde45746f850efa1de38648d08e16a1df272c8778e192362385a877d0ef139d40de71b8fd11c71481e71f8fd31c8140fe81e8b41207e47fc7f88b1ca07b40f49038ffd206d481e8ff8b1a9ffb2c0c7fe89bd01162c12902ccbf05ce32f2901c22313894806624824f189547fe5898fdb162947f65b98b750cca19847db51fb9a12347468f8d0f1a22340c5208cf8a3f3020403b51f78ac218928fac9cf12d625b442490da9d5f270c0db8eaf037147ce7db8fc31f6947c64e7897b0e2a25aa8f7c2df057947b63ea8868a3d7) (q (ReplayFast.packedGroup 6 0x50ee9ff89c328731ae496b5437831a3ec2a1acfdb013e4a52a19c7d10fba4cb2a18c3fb01820f42a17c9c3125e1bdc9a0542d852609c2a15d32726123e1c79c54298d661ac47d954278832105c7d85425a42e508e7ed9294a843058c982535b86a6031c9ad541f861a28dc188541d938a08d404b92cea7df4a249f7541b9e8e3d4494d54198d6244baa0bc9bd0b5a19248495415a5823e448b65413894a4ffaa08c5130a424aaaa07c279019a0744138540d8b6a4d92a05c42d0826109c4e5940992f64a8aa03cffb137948de4e489cb059e4c1c9738eb9246d50164e292c7140246daa01c4f323434684951540181964faa9ffd2d714464b1293ec41d24f94ff61619316a7f70b8c98b53f98f6627129fbc2c7262d4fd6218842f1f614fce044932ea7e303649f7c3fb07a14d6e04e807d26b546868d0850113954fb64e0828302924a2a9f5c033033e4baa9f4c42b27a94f9e2fb9298a7cb23bc4788fb2a7c723bc9f0c7e326594f7e46483e913914f766b58d6d224a354c9edcd351a7d4f661268212a7af12944e6841323654bce4de92f313ea4bba9eac51b02ca11829e9c9bd025a021499153d19b6e371a7fecdab1b0e3ff29e7cd631ae94f369be8d54a79734ec6aa53c99a76353a9e3cd151a554f169298cfea78733a467f520d99d23412907d20f24194f066278c62a77f313c6345371a6de30e29bccc231871416e6118c3ea087410c60a4fdd9fba2fc282bcbd717e141767ee8beaa6ff2f5c5f55383a7024e0c6b25381a6fa4e046a8537da6fa4dfc69e537da6f64df4696537ba40a4dec68b5205a4a648146805253a4a6417482b905b1969494e9298ceaa0bb4ddc82e937918f54dde9ba937718c94dd69b9937518a14dce9b7937318754dbe9b7937118494dbe821936f182d410e82590431801412e7ee904b17d93f768298fdd17b1465e7348e67137a03048cb53bd9f72013c01650ef9f76031403f81e500ed42763cf8fc9213947ce19e8821104e0ccc8f952578dfe073492b50fd908e16947dd87210b8643f284fcfbb0b6e427a898cfbd11e21cb48985037932e1f6a905c52302dd40ee2918156a093412481d51ffa0922d8c8ff920b16f5414e8249053206e2d92894d12921dd482690490eea70f44a49c353bba4124e1a9dccdd11bc14ede6e78de0a76b37446ef53b39b9e377a9d8cdb11b854ebe6d88dc0a75b35fc7ef53ab9aba35c29d4cd5b1ae14e9e6ae8d6ea74b356c6b753a39a6635229d0cd0b1a414e7e6868d20a73b342c691539b9a1a348a9ccd04519e9401e6379006a72f31c48035395988e316a9c9cc4518b54e466238c5ca71f30746175211a42230329c6d211181540ee5b19052a093412481d8b38a0932cd45a750639c62418a823ce2f20c541467188e34a0b338bc71a538ba7162fd27f5d38b17e548469c5921117ed415682a8bdaa7174e2c7f5905920a2411c8248ba2a71741545ef5389a0aa2f72831ce3320c5439e71290e6a1df385487753879c2643ba938ce1124e14e167079270a25337b489452099bd644a2909cde9242540ce6f390329fbf36347ef50359b1640d288ccd89223248246ca5119a23236829c1cd4d270334e49bfcd2926fb344c9bdccfd240b494c673504599764112826ccb92099413e65b904ea41b32cc82b5253a0b6494c9068cb1240a3302906d20d199d494e66c8cdaa00f3204803506198fe418282fcc7d20bd483e63c905ca0b74de482d920f18ee494c643520fa41e32529bccc6126ef31349bacc3726e730849b8cc1326df2ff4821cbe920973f745ea505396f247fa7eed20b1fba414c8258b9b16ee410a7eecfdd178d482e5b09037966a2d2a81ccac92071481e5639038a0c7418c90390371c79481e9038e44a0c7418c90590371c75482e9038e42a25344a4700920b1bed44a68948e0aa427484c6ff920b1be9484e8948e08a06740cc6fe920b1be540ce8948e069fbf3f7c9048d989fbf44646d25035a06a48246cb5035a232368a7fecffd2412364a7fed1191b3d41168228ffd240a33227fed20d19ad411666c8ce2a09b41348229205198d41169068cd4a09b3364670504fa09e41349028cc4a09b4834669504f99b2337a82bd057209e4814661504fa41a334282bccd919b9401e803905724a6323a82bd20f19394186830905724a6323282bd20f1935417e82f905724a6322a82bd20f1931417682e905724a6322282bd20f192d415682a9057208e2e7c82750559fba2f2a8ffd1ff20aa41348228b9ca3ff3f745e45039a07247fc7fe90351fbe40cc909536d8aca00ec4de536b9bf2130c6fd536991e219fc38f92d0a6cf36141ef8d82a223444420489bea2d345a44e24ea9939a124c24c81a31d51460e7dd80992305493e6af8d612376493a7f9c18f1fe54d967dd85a30b3947b64e4889123d94d8e1aa83fb07894d867dd807d00ed47be7df91eea3d7270437a91eaa3bf3eec8ef535f81b2078c14a81a104e147867dc91e0a3230b0c4e49027058a4644431512f9f7a44ba9aecfbb013a01da9adcfbb230545ae4e2815b22d54d667df82c5082e0af29abcfbb00fe0d1403b5107a20e26fa8aac9bd0bd6455288bd111222d4d567dd90fca1ff43fc4df50c79f76431a808d01113814d4e4e7897b11de2592848d091139d4d4624789cca69f0e3c51f8390a3f303447dd809b068a) (ReplayFast.packedGroup 6 0x334af1c9bd07ba53b2af0c167258d577e4e684a504ce4b5c06e80df24f957760d081a31f61576e8a38c56abb326fc78d856b233d571e4e091eb0ac61bd4ae355d78ee61dc47db55d587ee0f12ae9d58f25fa2762ae8c83910763ecaae7c4c102c64012ae6c9bf018249e2ae5cedd1f6957264e093312b8f29b48d255c59a1e47cc68854638e4a1cc4a3155c3939a13240cf912aab8326f41ee95bf80664bc2aa1c8c72a8556f690b87b9259956ee624824d189556e61d183ab13b156de4e4808909fe4c0aadac9cf0e4e264c95555b38e4e2712916c3d9245956c613c9346a1ef27241ec90f6ab5f2dd43288b729fd32cc45998fe90bd226f2ad6c9c91a6e44948ff55ab938a146c0b392caab5342e4343821cab4f270c3da933eab4b4f947d987d31231568e9f295791f6556860cd829304d9567e6ee8dc51b9156764e085610f464ae2acdcdd32ac23752accc295017e09aaacbd5752072412c8a4904325022f9aacac4af031e564e96b8a4f25a55646186958f864e0ca44ec558d8ffe235c4604ffba0ca0b6c9595027a04e0da47fd916eab170224045916eab1326f497789f325d9561e2b3855f207d56164e684af03164b52ac1cdd511ea374c6ea88f92ac23cd495f558193860a4c0b39230aaff0a4c137557d938e499c68e557ba4ce3462908c0cd04f24d1aab8c3dd21b343641e45579939625e43e9916ca71b40e49c6957917ca55dcab89210aaf33fac9085577a9d62f42903c9cd1b4e10b46d45039972e42e45cc536ba6d62732abad57520724db490355759382481c01e9038aae754b44de5571a0aa4e2aab7c5f90b824a6277fc46108ca3bfca4a556d831e12fc24d556ba5022f4aab4c2e52acf12fc2305565819a5282ab1c047005e4baaab0c927124a3edaaafc3ef07a155767ed85c707195156a2a89caaab717f42b8903eaab30b741cc934aaaaf2dd408f8b72aaab013402889bf11b6271aaa9c3d907a1554617283f70725553e2fc85fd1f65553601892ea9e573cac79a9292aa974a6c7949294aa93193432789daaa8f26fc32485bb252d55164e490272a8716c48b7554194c644e2a9fcf931f1a4c62a9ec9bf1f6e15b48cf553b937e19242dd929aaa7300bc02292eaaa6f130424d53558b824d52a9ac19b2a670a6c884515da2ba272aa98c9c300a2270c266816703324012a97c2e1262d54b61f488d1139154ae4df856d2a5326fc2e390e0a1a7434c4e155279ed249aaa55c0912955549627284e2aa4703341ee83c6aa43195432989daa97b5404a5e551f84fa063c134551d939a063c25392d6aa370fdc925551993861bc4346933e9d7b118423482dd1d7a3ed2a8bc9c30de21a3480e551589864c22a89c51109c5544604c90eeaa1f46bc9b0807d043e0862a86c49d13b1542e7f28468a94b0a4ca524f519e8e3d4494955098de23edaa83c6f3268154168788ddaaa071f3c99655019e963d0c94954ff97f207245fd54fd98921da462554fba5022f9c9bf51ff9a7e3fde6a98d66a09341247fb91fe9f4b3e944ed54f99a3253de6768d02a9eb2fe43838bfaa9e71a04a78c7a3204953be6e989271ba953b69918e8125e153ae5fc81c317f553a66af83af1ac1539e2328a3d08d153966dc8dc8a9c7416482354e197f21c145fd54df987a537660f8c26a9b713bc27154d9823226fa7a6cc490ed6312a8b0cd5f22c235827a4cf491e864c527aacf551e9a4c52a6bd3371ed249327a7d1391e9e45baa6ac2e308c1534e147829f292953460f181e51f61533e0ec81db1f6153360499342a997271c9848a7b20d553265fc86ff17f5531e6e290f12766372c6ed9498a92b11bca4a54c584fe09d44ec54c38cee4b42a60c9930b8e48647b49336a95f1d74a5754bf8aee26faa5ecf53262952ee4e186f1267e49ac7ec90eca9732dd45b994b7825a04cc7da54b5a5a23ecaa59cfb7210a52c63f08880a95f1d8c4ed54ad9aae35aaa55c07925ed52a6656945d195d529e14d94a583360992a51c4bf25893c9e7978f272525435e14a90d6a61f1f8498754a187b20f1aa4fd2b91e624aeaa4ecdcb1bb5526e0cd89c29fe33fc47da5499a776484c873938520b2444c82354978d0e4af2a4ac46d13b1524e7968f37252552463b08fb6a91f0a744ec548d852a26faa45c6a90d5a3ecaa44cc271879521e9ff89cca90b27342609470a90726fc46e89bf0b8e15dc94a54818b4a4a627b8d16d1ee24adaa3fcf771ed64ce2a3ed29714ce4852a3dc9bf0c9216f494d5479939e0774a3bc4f3253951bea3789cca8eb170c94c5473937a16c43d19320a8e327340cd912aa8df066c264912aa8db09d4145826aa8d727247db90850b5e4c6aa34c799289d46be28191aea4db271428d816724d93cce79b8f33263d519e412882313b551964de86490b56424a8a6c9cb095e2704343892d258141b683683dd0c924532a31d33b0a262712a30c0c701963ec2a2fc79528521e3aa2ed02705a22722a2dc4af00720c2aa2cd2cf14324b32a2bcfb3287a40faa2ac685124e4aa2a29cfdb01364a52a28c795289f1aac3c751a189da4682a26c9c9059a0e6497f544b831644caa24c4c3097e4c9aa23c1a10346405aa22c7d52551510e09b813513b147764de85a723ba4d528d8c979139e46c40eb91aca88316ec3248646a87f2714119815b280950f635b86b51f65)))) (q (q (ReplayFast.packedGroup 6 0x47862b891e0ae4f210ca3a57259042471c41395f8acdb374c6ea91cf2cd950862159420aa7f079406e835326b955067c689c91f265504a9f5723882e0d3c17191e6ae433b547718462ae3f1c5c33d86b125a14f5e9eb89ccae3b51744db87d8a0af4e2482b571b8b4e17148635719937e024c93c57179cd6399485057158fa621aab6bd6d713895c4e14a89c4ae2303641e5570f92fe4a92b86c99325495c2e214842b1f615c2638d92a2ae0f273c8be929cae0b273c4bf871f21315c0e8be9316ae0325e44e756ffa7ca4abab7ec5f32df71ec43939468adf32734b7bc4a525ad5bd6214952eade735ec81a56f18a3e4a9ab77c57722b55bb602892eaadd709ec13989d8a5db26f401992ecadd34fd4a9756e78aea50aab6dc68f2db55b9606f8fb0adc74db418556e1905a273ab6fc0cd01e55b764de80cd26455b6e33f92d0adb31bd499a56d7852a41c2b6acf351e524cfaa61c68b29855b4e0f39512ada3108c2128fb0ad9f0ffc1e856cd81ba4bdab65c0d101aa3ec29b3d367275d5b266728cecaa9b02f40c4954cad535aa4b5589d8ad8f412c821914929d62f9291ed23d0af2270a891c9bf24f227c48914e8f9d1e3a4c10c56c5937a020c91056c39ace5b06afa8d7722315afe48e8dd4a2a72fe48a98bfaad7b2fe40e58bfaa8b351644e24e9b9d363a8410c4e979d2e3a7410c56bb9cda39944e2829522d15ae64de909314b64632a84c6f52a115ade3d9878ead6b1c943918fb2ad673dd47db54cd9cda39ac732916729995ac67368e6b16ea2dcca5c8125137a56bc4df56af862a0c4aacfd59f24255ab64c292b4ad57343c19d8d10ad53344419b8d0ead4f343c5208d10a79f4f3c903533d939e4a74524933cad4b271c46d96a38aee4c22b31c9c30336598a987c9c711ae4c3ab50c9bf11b64a52b4fc8db118e2302b4ec11f0cc226f2b01d6030bea2ccc8248b5f16ba56bc05f8b4720a5580e4de8b49019e2cccb01569b937e0a5493c5699a92a04ac0988fae9dc33b847da4e999f5e085474c821aad2f27146199263187a314ab4ac4c108ce28fcb2e557d937a2d24b0151fba3f655f2aa1c97f2a855a4eaa189c8ad23264c4e254cda0fe53328b3c23322cd5a3e1a4968d89e6138ab45c4611db211a2b44c9cb0d0645b2b43c0cd2b615a164e186f10d1a4cca9a2c9cf0a22075c9a250b1938a171439590b0ad0720fc4218fb2ad033124625925f0eda276ab3bc1a31cb200ccb3b526f82360474937907eaa1b128ca86525198b249446198c3cacff09b45028264a297271c7fc8a3b2295442e88589beacfb271414a82370a16027c966567b81aa4baab3cc42927f559de7d8917f25d559d62ba96738d5a59c62b0903eacdf53f47a68fb6acdb12044ec51e18d5a47828c3c9c50a36461ab35c0d12cd1575e62495d718954b764e0827d25b9466e252919aacd3026c97b5667817602f47d85665abe636f2b31c4c9200959862d68fb6acbf1304230565d898211a2b2dce7d1f69596630386051f6550860cb9420acaf42e495456558b4e1f4c7d95649ac92272ab29c09f071d59460249120ac9f27247a49364ac9b1e5c2d89320a80f022ca035645938212bcb22564baac23f047da519ba83e00dc8cd5649a65629b495b56479f820ea47da564580724a2ab21c0372b1159067b49334ac7f27243e98979227146564e582cf232958f64e292c713f64b3ab1dc9bd006e0f9c9765637a42e1ec4b1b89c4ac7300dc7da5637813e480aa6cc5f30bfe53644de5635810e4c02b19c607218158c667c8d1b19ca4f0ab17c3d9069a0f1ab16cf931f6d51d62fc9474ac574bc474b92eeaa3f0334a8f550793861ebca835629939e079c83b5627867e03341fb9552ac4b2fe45fd81cd039e3ed2b11c4052c43027c1c4561f8c924672b0ec2cf094a0c2ab0dc9bf242a29949485619842a3adc10c561785920c4ab0ac5772429584e08d811d13b158460a2960f82b24c12b06c34105c64ff2b05cee51f6958264e084a513961a1c49692b8ac0f1ed4a28523d80b648f44e35605939612949145603a092414caab8b5cac0313bca8955ffa0ce5282afec9c92bfa4c0aadbc9c9011256dc27f95fd94864cbaafdc4f3265d57e67e28fb69ffb27244bf9544a9332724aa09318a6d74dac6e693b92b3e5262a63d36b298d4eb69b59498a4134dac9045367a6ce4eb2903d20726ce3ff2819d36b206544669b39118a71340e49c4520fa952483a929d039295255d49298d04a09f52a48275375a07255d49ba8c68a09b52a48265399a9524e627f5d0391fd5415681c90549fbb55d481c8fdca71740e49c5537daaea52a481c937d1a9d481681c94a92aea48129e2d575207252a49e25371a07255d49b85373a07255d49b95381aaea52a481c9380a6f755d481c94a926f634aa82ed575207241729bbd0392aea4ddaafbd57520724dd46315043a07255d4821504ba07255d48255053a07255d48295049a07255d4824536fa07255d49b78c3ea71f4e349c753cda07252a4aba93cca7774dac9dd5129a6d644a29c3d36b270d484e9b59212a763481c9d853afa40e4eba81ad36720693f7e9b38d811fbd57d69038dacabe7481c6d755f18bd617bc7d955ef8a2e12f420082a71fd957b60b29304abd73ec480b82e3071157a60ca81991f61579e4e482cf07ae0cfc99755e5937a) (q (ReplayFast.packedGroup 6 0x60844e25851832e067c844584f84ee07747fa584da8ba0b3caa155b793920b3cadb522393960b2c9118a1725cd5dce1e99772abf30ea444c95f8a18f3f6c04f90c7138960f64df82953079588628d9620ac470b9428d9622a38f343c8e38d10b097417c6298c66b093343cb928d10b08f4c4c7db584586823ec2c21cebb1f6960dec1b92aab08356b4b60583fa14255641c780951f69550eaa189c8b07327242d89838a2334e2c88c9039295255d49c18d78a0bf4e2c82f520fa716483a830d38b20c14e5e9c59396a00f4e2c8035205a71648129e2d38b27894dee9c5937ab07b26fc1fd833f013e4d3c80190a0b0770b948755839939225fc8b7583794e64a9ab4fc5e72d3d49ae7b5926ab06b27247da90a105924beac19d18703c62712c18d1af254d60be28d8097071957e6afc8fb4b05b12944e65515897e5452c15c34130530b5498b5827894a126ac12c8bf01c20f1ac11c0cd137960861498264b03f035c02692eab03b033406c89bd2e86520ac0dc9c711b650aab4dc9bf013e5a6a746d4151eee3eda745ce8b1d1a480ab2fcfe50d1e597c4e14e9587263a541c458198a1e1474956581787ae0cfc1e85815939e25fc41692aeb027132489651fb9a1247ea854c9cf106a42a2c08c5e50f2e1e3ac07c9cb029a11cc970580da4c2352aa6ecc5724a2498ca6e580b89de143c1a881dd09c5602627f8214b00f46bc4bd8214b00b120c2428fb4b00710b44e656d9938615bcb6c5801896212948e557ff939a12bc0c792d6affb568450294a4adcf270c3ff96e6aff72fe43858bfaaff3270c2bb87b51ecd5fde68788271a215fd68a38c52a87736cc6dc57c7939a1aacbe3943aafe712c425292a8ac971214b2556b3a93e5acc95d57f18c1a182cae45483a9061ee44df57ef89d64c92bf6c85d10b64aa2bf5c85d10b645b2bf4c9cd2946287c89e57cbaf964b42bf3c4592c795f9690b9294afc71e443cd89daafc315bc37a9340acc359844e457df9f8e3edabeec9ad0e36581ab25c4832c955f6e04180f2afb3270437a855f2b915f5e4e28295259a3ac490157d5aace12fc759ceb308d55f4e7ed92ceafa3170c94a57cfa42e09b2b30d661210d533604194ccaeeb27244429774af9b0a5490157cb9fca559abe4cf0d1e221aa433e868f2f5d5f1e25789c0ad77024cb5d57c582ce597abe1c23704622762891c0932245402e390900aaf832714119815f2c793fe64e392b313e23fe2bdfcfdb2dad5ef638f87211f655eee4e384cd00aa4ac2bdcc9bd022e5b12bdbc3552555505e4e18293033642d28c6c9bd231a296ca0b57b5813e0fec1c4538b98ea5cfc63953b1a7624e2cbd98beea7174e2c60357b397f22fec5f38a2717c95ec669383551a495ebe9f294b4af5b0d24a5057aba8e6063c4e057a984ee03640c7928eaf4f3cd47db57a5a35e25e498057a38cae19747db57a1937a17944df579f83a610acaf6579d81120a0c10a8a2904254fe690b8271221207449fc579b8fc615cc7d957998b8e552abcbced31dae4beabcacee51dbe4beabc9c2d7262d5e46387871b0e3a27144e7851106924412bc7c4a5058a0c2a856c5112159528e21394a2af1b17dc2fd8fb29d1f169c94c4e9b91760f1a74bce971d363a3c9a1578b833609c2bc4c9bf07f6400abc3c3d7059e3a0abb7c33f07ee5dbabc2cbd320ae27046018c0529d62f949bf57839386485c14a94bf2681449e8938268af030f7c98a542d83a250b2bbfc5e50f1d5df66b38d6924c2352c9e4577b86020c8abbcc27922fe099a8acc9c10de21a0c95d523da47a45644df577781120852bbac7d529315dce1ed89d8aee309e40668266aedf0f5c1e7518da31a26f2bb6c0cd2ae146362d6864923195dae214842b2dc95da64df88dd2a515d9e10d89f904395d6641a9758aecb0364a9a576398920924625576193924bec4fc92feaebf021c97d575d84ce282c136575b93965d664bc974caeaf273c277933ca723260c9945395a72a4e446248c4b188230d45198c32aeab45f499d4f4b939625ec8b6531fa63e3d2c990575384f207741385751a35e25e49a2574f9cba398c80b82df07ee0e22ba6c9cf254629d4953574b935a099aabfc19b2afd413e1a795d4abe73cdc7969290a88b272c37b86f30d861bc48468fb7123e51129ffc9cd27fe46cc96284c3285556468c79590a4bb26fc80b83fb234e49727efcfdf2be54ebe7ef93aea0bf417c8274feb9fd6301a9d8d38b181157ceaf993b0ae9357cc6df5045a232358c6bc504da09a52a48228cf6ae8f413467955f5a09a33c288cd1192be940d66be9034adcb0374b725001a6da4002ba2d125139245843818701249d5d0e06d85e9137d5d0606d8603137d5cfe14289c105121ea44de573d81b618044df55a592f25692b74ce612dd13a6621d843f1d315cee13c94cf04d5568ead189caae7309e4066819b28595cde4e2851b012e41c4750838ca8eb20a42d49474a7e7272427f93f2ac1312bcb045735939e1c6c9a957339326271428f95e0abb33c64aec5731939a24cc20992c4ab2b56544e655cf832e573aa60d4c113895cbe2f287ad0c9a4852a25d44b13994536252914ca87750ec4e653e3908a4f8a9f3c7190b524f9ab96c41705c64fdaa09d41313995cae2618498a48b14449225729937a0f6484b554d809a5532b06c4292c19) (ReplayFast.packedGroup 6 0x54cacbec9c5013e2714be18291259565ee4e187b12a2d65e66e995611ba958de90b87b12c6e2714514809f259565de0609570a61f4c3c4e359758de21a0c95f597386ae59e2bf0d7e113854c3e410930ea6d735046a9977d26d6359a9f5c04d017a4faacb8d78d1f6665be2b9903ea81b17dca0651efa3de3ec2cb6c033277965ae1a883dd019a0f42cb4c03325d5659e14383ed2fdd4a3e05f8279251d65967d999638b864f9acb0c3e12649657e9e193c6b2bb3e247c29138b2b71c443898fb2b2b30f74185595787924474bc0589d989262746254ec184ca3b04133571383be1c54b898264b2ab64b4523991ea7174e2c9c08d4b24c24f3aca9c0931f6965460a59304b29f0a5406c8264b29b025409183a326855f36be689c4b297116490f59498fba540aca3c91f13b5651668794671a21650e2b1864b269165061a883dd28614b4634792d0a5cf4b9c4e5593fa222647ac9ec821261564ee06c98d0a0ef0d4483b593993821bc43409330b26f0a34139826cb24f1c94c9350d781b2435ac9ac9c10dea158c8d2591597ca64544e14f2f9e5e424ac99c1df0e4e09dc133593187e60f4c1e4592fa34e45a2a7cccfb138e339493394f8b25b54b446383c6b257273c28793fb20824ceac94c8c72641649e2e28e8ea4670a6c9195925a2220feca9d5915a0ba6452c91d0850b5a45d2c90c575207d3cf679e8fb2b23f54b446383c8b23b0a2c13853e18fa64f82c8dc0df299d64660e895a0a9c744a493894e2b22f357c1d48d60b22b4524ab59896aaf733ec4e38cef1a0655eaa9dd53b2a79644e78d953cac8f357c6b094e92c8e4582c88c5a726a9643ebba9660b21b501cb20c7d322dd3dce7b99640b2170524bcf59098fa65262c83c7d327c564162908511254d633e4df87b5319d640e78f8f1d2c3e4a5c52f953ab1373124c4d8c4ab203587caec856b31ff299c94b58fd9fb646da886c351221963ee3e998669e533ca479a9340a8ef273c1a49476b1f33f0c7db52df82be4b7ac7bc33f203d549e7b99526b1eb4444a1a5383a02e0f12c6cd8d9212557561aa88352ba940e67c78f551f6d638601798e0aaeb4f149e354a99abe0e946b05207938615dc8e2511990ee6262b63c7d32d253fa64108fb6a8770a341344ee7aee627641898ee707a1531ebb983f307a14dae8928d34a9c7439c88994e2a3df41cc8f75385a70a444a8c9c3fb2325628ec51974926d6531ca1d5897b12e3fa4b6357b1af62625c7f49118a7175ec47f498972716481ca54957520724e0c6ba5597b12e3fa4acb53adb1464eb29e3d7b1278d494ec4b8fe92716494a9bacfe9312e4dd29d1d7b12745446ebd8911a9fbb3fa47ee537daf623fa4c4b938b26f948167f4989724094f167f4989727894dc67f4989726e14dce7f4989726e54e06bd898971fd24e2c9c0537b9fd25ec4c4b937aa0bb3fa482e53779fd2625c9bb55f79fd2625cafb50439fd2625c821504b9fd2412a824cfe920914526c4b9148a6df625c7f4936ea71f625c9c7538db12e4e3460e8c30a79b5ec4c4b8fe927164f32873d8a321cd444ec519112b1e75ec469758f1b12e306ac77d897183163b6bd88d30b1d75dcc4ec83ef079d63a6048807b2d99639e8d784ef254563964df87b32c3e638e8a0929ab1c3010c97558df8bca587c31758dd878e28341e758db87fe03641e254918ebe5242c6cd52d0615635e01a981eb1ab0a440909718b1a74a241e258d187f64452c67c9bf0bca2374a3d953ca8b70f74a2d58cdb12e5ec47f49205278e62949bd58cba28e30caab0d8051f865582a12d1af317657f28dec9c502be271411991bd284a4b3ac64cfe52ad1631ea0a9508b18b3d647b1916cb18748bcb1b58c19f922762c5fd45d248562f662a8c1f26f1601ec0398bb92f202244e457c58a365f12c5cc57722e650aac5bc24513b1581ec339606a77f4efc82f58b59fca456ab84c9cf12f65c22945c4b5251562ce0a59808af6f4a9454297b6b1634714c4658af937e236cb0a4ee19d3e3a1c77058ad8b826232c55c9c502ce5012c54d1733035629e4e788352e1d56ce287851b2b66273ac52ccf92d4e33eac51ce1f0a3a3882c50cc4324a1627ea1e87b50f1d62763b2823f1389626e12682491f6962664e48829118e4c52c4bcc0f03be3042aedc9c5186a3104aed52e5819a0f741e3586d9392492c1e789bd07be61b2973d2e7142e4b92c4ac51330d1624e1fd89beb12322d44529138b11f59946e5588d8ffa1ffc7d9588ba11a44e2c44c2952d9609aaa1bc193286d621e463886ab10b4f0cc41d3c1241d4db69b6803d138143be04e834521dd62062f887ff2ce961fe93e95dd25ad61f61c88a01072561ee624823b189561e614a818f04fa02fc13855b787ce56dac3bc3ff01820f22c3ac4b125a561ce4e6841b28255a0e7d99683265961c67f489bf16ba56bc825557da2ce46da829cfe920a655f27f4cb3116663fa406d89beafeb30a461e97f4af9b027cbe6586fabea341ac36c5b1239161ae7d8809d071161a620d835129b5619e38b87191f655d5e20d9756b0cb4194121958ea0a7414c82495af16bd618e93e92c4b0c35b941fb9816b0bf2734252841b2589617625792d2b0b7584ca219214a85b066ca165859a80e022498c565593925264b2a9174b0af485c3be9108b0ab5cfc3bb975cb0a7))) (q (ReplayFast.packedGroup 6 0x4cf2775ceeb1ded694e4e3856f104e532ad28d7410bfe5ee44df5a4f8e1e524439a50479fca08ba94ed1af12f24a7282cd059208d6936b1299cab15b26fcc5696a0b497169c8b74f299e523edad24c6fb0dfa276a87cd47714a243e2cfbc27d030e67dad23d04926fd69166839a439a3a63c2d20c3d731b968d61a89a34b47f422484750f9869243e2d16cdbb1b923774909912920b268b48235a05b40a34fac51cd071a3a63b49d298a2b47b00e41ee92f0b47713cc0448218b4732dd4a218b72b46f0a2c90d5a299ab24f2cd145a358a1e4cead19d9b731e65fdc9e195d7310568c64df85770f725da2919c1872465628e68198f1336e355cc515a2f9b7637246ee92132252439c8319a2db33a40cc6eb8dd921e236cc9e859e3983e309c82d99e2b45735646b552719bae49c29a2c9c50a22075c9a282032c79483e60f93733106632cafb59b3af860cd4cd953a382ca58f2c32d8650482563a8b4c09322d162de78e8f172cc1649e2f59926a40331246259201316d66eecdd8bf8b08f374cb258dd4a22b0fdc88a54458ad64d02798c6c91e625112c81d903137d3e764488f9b11263e74c23504d83ba5dc2be4cf150e525f22b3bce5d1cb659da9cbd3972099401e803904ca7334e5c9cc5051a00e4e62873d0e720a141668739058b1db63b49d155adb1da3512c78d8ed1a853fae7f598f0a7634ec4c78506198da4182c77cc0531dd42062589080a4ff0f6493f5141a28226fab68c1d72da161fec3f89ccadcf5b9c4e358938be60d44c495a0db41a273abaad755139d518e3979462a75b4eb44df51ada35a273aca1d94313795c4e38d9712b2eb65d44e053e190564f82c3cc1e730f15edebdb89ceb12b075cc4a580b882a602aa51d4a313995f762ff97dcb027604c4e65697873a146c19f83f7012e0b941ca5759aeb2273abc1c2932f055ce60e89738b35b20dccd6596d817a65b2c2ac1df30a960ae160982aa9871aa4a615001a1724002ae7d5cf13855cbeb9789beae5b0d04b96502da17240b2d01da032d2d4dae9b595aca7834f0490755cd937e584cae65651937e0464b285a299ad6359ca4e54b980fa0852cf9cb7516e667cca5c5a27a80e4bdad12d3c3278e3502d11c099253d460e0409182b313023ccc45a21919e5ab2afbd5f7241d635e0c498d6a687021c9a15a1f83fa4b1ad0ec7b134371c3c3c75a19a4063a4c96357f598a64efac6ad8d5137d680ed0197f4a0bf242c4849498b36766cc8b35901937e3c6cc805375a6ea417ab26d64d1379685e2f685f11f65685613b81dd04d9684e2de931cb1ff26fcb0f98ff233d68468a4905ab41f34d48ff53c1a6e2451c9e05a0daf7a6052d05cdd729c7484c81994e2b41359946dc8dcb1b92376c6eb921324e13fde7fb9034b18352a4c60924eaf0b5e14c7758f39a3663cad03c351333d681667699e6b40767d46294ef79dee276293ac7af24e966f628d83f7337940c61739030b3270cfc1eb83cca9f353e4cc95a0185ba3ed2cc0c2e5330167fe0af8fb4b3fb26fc3dc90feaabb4d2c1c9955d22224382cfdcb75024e2dcacdacb7516e666d4a5c5113a97a229c8b95271a25240cc873927120a2444c83159c1880a6702cfcd161279d4dee67293c726f6343c6888b7516e65ac432b9724b3ef0a6c13853e78b824f9a811d023137d67d69318c34b3d367a490759f39f8e5e8a8ffd1ff2d8167c66248c4b2bae08fc11d9254b3df5d246e559ed87ee65aac49d73d0bca624c1e259eb9a1e208c68859e9b3464f02b18cce5138e33ec933995e9fd3343c68897f71fd14c862b6961a9e5f3cbc99056a7b1e65a9cb1859e79a0666dacf2c28f299e09c2cf1d697228e314acd5c3fb335567866af8d6133bf0e941d689d8b3bb0cfc7f0934ea517270401c928aa21b273c287910caba73a44ae959db867e3f841c959d9825e5a62cebd0ff138d675694498d0b14735ac69f96f31aa63f7cb6198a2b3a731ac83059d1914e52f2ce7c3fb01b2405c1e259c981be405cce459cd9ba660146ea55f9875e57e28a0d53b2c3e45028ded7c12379672e60198eeb3934fecb72586ba02e61aab0bc3252c2d671e27384e2b38b591c9e759c3890a591cb6159c186b266aacdfc095075e0e2acdec2e5202e54bcc3559bba4ae2feacdcc097045d66b62d499acadd341ccb748fb0b36f3464c7952dd80724b72811c2a3204566d67e297a2a6cb16dc9b259b3865e5f0acd8d37f229149fe044927eb35f34fc6a959ad8e2655bacd5c09b07114b2e51492cab3530fec94483c4acd34a24b3459a7a29230a2cd2c7b52ddd668e8a49378a37f0cfc85091beb343357c6b094e92bf1667e1fd80d90789640e2dd9902b33b49c48895885b10a4f1ab68c5132da1666e6778d02abf3227cafc5999867e0f3ac5ad8b5259d665e9bc9882b32b3464cc9d8f31a7d55eeabd98f29e9326fc3248f49252d6646c4d998f9f8e59bab4bcc292d2d62f67e391fcad2f30ccb4b8c3d317946fe1c9838f05b246facc6cc6720bd662e8a48c291879662603d92f6ac170e4c74a960ab30f027cbeb5985968e26f44df8b5d2b5e4dc2cc1c9cf2f7a42a2815d23d205546b628284e72359660674a9064b2ff0efc18554dba9f263cab68d6d129b54dde9bb920ea75b034c04d929ea93b4ebc81a93b32cca52749d6523384ee0774919553381b2) (q (ReplayFast.packedGroup 6 0x2702d97d05327122fbcce58c2926de680c9ba5b2d885610a4a3057c585c610a4be25b2b85c65882c65c35501820f74c655b29939e26b441a92a2b64f27143d994c09f932254cef889d1f916306c608d5eb64b12ec9695b23939a10a4a2559f5a6e667d2afbcc352bed6c86a2e9138b63f27342099484b63b273420984c125b13b4e2dc9298aae70f8cab95a29b1e24e9cd1454ff81024bdab12cbf917f658944e09281138653fc7695b1b9fb618e494f5b19938a3ec48cc8165258d6c5e1eb961cb62b1c9c9555b13867e4fbad88d46107b20cfc1e35b0f83b656c2d86c1df2b616c2eb7294d1304169fed3f89ccb19720d41fd83caab3309e40e89598a40b307c4e28c35228e48129e2cc1f138a30d48a393c4b32f307c4e28c35228e665ab56c8c52d594dd6829938917de672c9bf914933c6307c9b9937531964efaab6c4af2ad96c267328e671cd248aad83d5dd251d686e2ff9a1ab60b053423992e2b607101480a5023939e25e48115af3b5e6132420984a535b16c060cd92d2a43b27140b3921ca87f1ed4a34596189460a1ccb05023a7ca4a8a8dbc14b22bd6bf6b1893c89d8b3b148025acda42e6b329ecc08327b1634e84498d2b4371eccd0d5af393966bccd7e91b6ae67273c95192a703be5cca8dbc9bf07fe01544e78979236e13241728323064a408c4df8355106a667a811d46f300610a4ba69022b5fb0fdcd7989cf139625e4a379803236e6bf4953974d138a148495181df09920b94215842902ce0a4ca0e89c5287e480c832809d064601447d84fd189fa3f42d7ed46f35fa6bcc4e791b706aa20b441d883928526bfc4e281d1052650fc1fb84c905ca10ac214851b30d666040288322b5ff1ecc393977eb5bf23f448092b8a93f375447a949eb5fb51bcc0189bd13966bcc8db9afd138a10ac2149adeb5fb5d64bb65afba8a64d5ad7cc9bd050668f2d73c32535cd6bde88d93a4b5eb235cc4688c0b5e7109ca375a2192566882d78d0b9042d6bbe2d396b8b5db2044c565acb864a0cacd654ed1a8c20f1aae1c7950d0e4aeac32c5af0e69523e146948eb5976b2cc325ae785b24acac91d4ef3246566a8dbd1b7139e6b9c4d695c31da210ac1a99017355a132496983f700a20b9419182ff2ed60f22ae1dae70992570c8958197202d6baec5b993522b23edad74d4292d65527e6ea997911f2527ad73d46f236e273c4d683f72ed60f127b2cf65257d6b9625892c4a36f109ca374ea7909e2144b245a23a0da44441e752a18b8e2712974d58f231e0c4a762cec525d1408e4df840500aa13244e2809f0546408c9509a2325123a9c75591b703823a148b35ae3939e1c6c4d690a89d2f459c74b8fb4b5c34a445359292b5bf4d6cd538fb0b4e7273c4bc9a72aeff1e64bbf5add85462712b86c9cf0e4e5c32d6dd88d2d3d6b660cd849a9da707147da4edf9dbe3b4ad6bd3e52c9163f6240847b13b13b4e7698462ae1f273c38d970eabe73f04af9916731f96b564ec97c305020862d69c3e129d96b467da906500960c8ad67d46107ba0f42cb2c2a3216941d683a9964b55b067cd565acd9fca1b7c8025acb8496091c7da5ac9a9f655dcce55ac79bca484a79ac56326923cd4ae456bfad7e374ad62c1e126c16b0e1fe83c89d2f020c74b5ac1ab0e3ecad5fc50d13b16af62879568b0bb062cc2e5abb938a14440b39202b573272c42c90850d064aa2af0c9c50a225782cb3c4ab32cd53ee82b99cb29f663bad5bc92921196ad63d98f22b54702fcd515123937e045c8915ab3925a4b12d54c23335516ac60cf8fb0b55f3f648955a099a964dac9ee96c1206a6822d11c9bf033e065c7d892893445634e1ff98d2b55b065c7d85aab92564ad2d54c14d22bd6a9e0289400b54b0fdc1e85aa383360a6cba95aa188364b12bfbc83506aa546ab8cc9bf022e5c629ceccf9138e4e849ce8d0f1a225fdc68388212bea59bcd4fcc5320c16a769fd8fb0a3cb1d848f25a45abea6912d4dcf190d0a693ad4cc65101e56a068299a80b52f00e41ee92eeb52b171c99b5a93937e1ecca9d5a9187aa0fbc1e55a8fa99e5e2ac53c9cf135a629ad46c4c313996a2e68e98ecb5132d1c4de89bf16ba6614ad79a84b50f21544268d351ac2628ad42d88324c6483ad41d20f26e2498cc415a81a0ae672a96ed2dd138169fe20d96f8b3773d34add99bab49b271c4e187b1137e17fc2bb91c5315a62a2c60cd61075a630293bc3d524ed663ea6e998f29c2672aa94c56b2a51663e62b998f3499679e4e38cfb24ce679ad3ed9891f6169ee4e78715302969e68ab8fb4b4ef107496b5779a99e5de2d3ad4bf2d41693662b94dd2b766932d39d3e52e9969c6b378fc13135418e04d934eb2c313eccb050e7a1ce418a987d30f1f6d44fe04a913eb4df144c83984e2b4db0f54aaf565386a2594ad35c28d2ea569a60eb968eb3eb4efccfa9374b4cf15dc8b957d18f6a1ad4a1e978d2fa149aea1b92d6aca70fecb294f75a5523dd49355a65aa4e4ce2c80cf19320145162ff9144b4c7359c81a59f7817e67dad30d36b2069697ea7e91fcb4bb1e4c84958a9938e270c4df87b511b662a2d2dc0c12d9d6966ba38d06b4af35a481a5a55831e4132a5ad43d29693bdebd48b5c9f933f244ed590b831a642ad0ac4f3068643a2b29c5132ca5613e0c7984f1416685299ed1af12f2) (ReplayFast.packedGroup 6 0x3744e684bf1e77577489559e3aed6273295ac7a725693b5606c89bf019a26f406e80df280e22ec45783c3116a0efcba087fd0ffe15dc4e68ed513923d0ccf185a50f466234a458fbd0cf65b94161932f235e3cecbff93fd23d60b9cb768f5f23de037c27689cb27ca64aa8f7c9cf26d24d644e556eda35e3cec33d948b2dda27148f781df2f7a423a8f7d2a3298646847db89cb282a478c8f792053565678e4578ed5139a1ffc3fe940711760f0c45a83bf37125daccf15205b51a4c2a79dd80322fa273cbde92a2b7132724167914eb3c733940668b472c064e2406c8b5d137a26fcad78fdd36ca4ec46168c1f36822734bff8bd12b2e678c83095f513924e349ca93992e8215dc7a18d371bca4a044e58db337120694a4586ab14e244acb2990ed1e76317c8839b3522165a84ccb998d138a30d432586110db633bc90691472b364af45f291fb1a126334341920527363edcc79911b1a7e371425f9b9721923834a3b5b89affe34dc4e48ce501be501c1e183bf371236cc4e580cd168e580c9c480d916ba26f44df95af1fba6d949d88c2d183e6d045e8959733c64184afa83c328f24e349ca93992e8215dc7a18de525023cf49f29ba11b8a3cec62f9485366a442cccb998d17ca271461a86112b0633bc9069205228e6e5c8fd8d0931e66334706939b1a7e446c8929a28b7136e240ef94cf28066762dc4c9cd2ffe5d0406c80cd137a6e247de81a11f66594c79d9107366a442c4e28611219e42e4bcf5b89ae82036406689bd137e15dc7a189c9280e0f0c1df96e505864cbcdc491af28065d3489b89c52ffe03644df8577019a26f4c6389cd2ffe272c258965335660944cbf58c7b18e3ffaa3bcd6134513d0e4df86491e864a4276ac9cd2ed622d445d87ff019a26f42d385b1311a3ef4b728ed528ee03344de85a7311a3ef4b7285b10ffa522c2d689cd280e0f0ca2e82c51d9e0b0c4e597ff290a3d6c76584b11ffe542481495f2a8ef1ff4a4585ad139a501c1e197ff290a3d6ca3b83bf305a3a0cb5792c49d07270c06c89bf0aee3ef4b7288af07860efcc1697312df2479c1628e83238a094412e82e706262714934930b0666459aa3bc9cb1d964a742588fff2a121f54af9941511e251da76ac9cd03be077412e902313961074b7c5029a53a25e40ee89ceabe72734bf98f9731213b2e4e58fbd2dca5ffc4e180d9137e15dc06689bd115e0f0c45a83c12e824b1496b9a8d04ae094412e91c5253a2714cbf945d1d960afc16198912be65dd481455f3937e47144e289c32a124cd47f2868b1f6e587c2b195f3262540a644c987cb2ff6a34b7280cd01be0f0c1df997f06264c5c74196e320520c5476a82e70082459c985903b043a5c94735902c9eb71ffc3fe88bb116a42e489b80cd137a169cc468fbd1eb619f4b7289cb058a60b4c739306b0530afcc144f3d9ec63cf2dd0d43f019a26f2dcfd73f0f3209aaa5ac68b0cf252d2dcec9bf21c216f479c5b9b88d628742335b99ae7e6462dcbc51134d13fc66b094e91fe15acedbc96b2b72b271c3f0930b10420c4adc9c9bf2c3e3edc2de9290a35726fc2b885fb23556e460c589c0b71f272416793f2b71b066cbb59536ac6b58d47da59d985864cbabced0b92f395a66b4c99d902523ebadc5d01f2dca5dac9fe5635939213e41db9634b51f09e4d475b89939213cc1a4932eb70f48c473e9004b70b021c1ce9300ab6b56d44e75b8380fe59aa9acc2e326b16e0694a811f0c8d4b764e084af25b96dfea3095c11f616b26d649784b6fb27043cc86ab2b8d6dee4e086ab22b16de64e5868712f65052abed57d13896dde4e789ad108256d6b868a852b696dd69f289ceb6e71c6cdb8c97b255d6dbe4bc9b28a94f5b2ca535703ae063ec2db6c9ad2edd6dae4e483e7006e60d2960c68712f64b02db4c9c707ee4052864cf891f264c2ab44d68921924adadb3c9c906820b0c97d57d7a35e13cc95650039cc63974839851307114576496915caca7273425892d6af6b26fc06c83fb06a2271414a97b52ca6027c8018ed72fae3ed2db2d9cb25025e12db1cfd925ad66c65f289c313822f4494099b09d673acc2305b61897212f4b09577784f213cc0ee9776b4bf07742799618b2731e8cc9c533b8a3a264c99d5a83b506697cc41556f8e5655bab2dc9c32f8a6ab44e184c102ce42d4922968b24623afcb2d5b5fa16a48c473e8ebcb6bb0b94bea5b5b938a459c7da915f1d5a58f2bc9c2bf2f2542de4e58fb5059642dadacc9bd006e04649775a03b406678adabdb2f331968269d99a08a197235c8655b559ad25b02b1dc9bd05860b24b338fb520fe58eada9c3b9231d6d46a7690a0a3df398c72e8e6123dd6d3e25c94d4b36708cc11a99b306620ce47da5b4d938e5f04da5cfb520ca0b6c7fc4f4b8d0e3d2aaa1c9c9106a550ada4c97b27ca25ba89fc9bf022e44fada3cfa913b56d163d587b7244d622e913988aab0b1304ac256ad92565ab2a21d4432c26586a748ce9f1d220e3ada1d5e91f615bb638892d0abd357a4b765ac9a712270c5f38bef35916d0661395db18865372d9fc9bd0b62231c8495b3dac1a2732d9dd23d0aee4052d9cc3c524965d0c4de5b37a22223641e55b35937e1ee42f385772d416cce28d8394ac43405cb1052df9f6a459c96f4e9587ee0b9474a4ec5a47a15dc7625b31afc6))))) (q (q (q (ReplayFast.packedGroup 6 0xe32dd8d84302ba3ed2dd7d2170f6209a2dd6c4b1351a4b62bd0d7a1139d6eae9f29708a46b545491a5ba9af923ecadd3d55920fd697e0449a5eb74b273c41c9022b647273c4169022b74726fc04d9788af434f944bd9784aa9b5534253818f36395536aa697a11392272c3c3878d031e6e8c1a89b22b747273c4bc9132b6476c8c91989beb64717fc2f292e513795536aa6835f364626f4dd189bf0bfe4b92dd1db23137a6a8caa65b23aa9a179491989beaa9b5e844e4973d139e55342f29021137d5536bd089c9139e20d4bb689bcad1f109cb4757a1af4217fc2f989bf137a67dcaa69b23299d5e86b9e911d21b20fec1ec97a0b57f12ecd5f5b51b6a24c02983c9c5013e55f2b94c9cf106a408abddc9c7080a0b94bdd583b85ce60eac11d8232e51639e90b87b9258d40b67ed85c7259d3fee7fd8fb4a0773f54ae252a1937e485c14992a125295abe0609588aed30994c1097689d07272419f9b84a5974b2c9015769a42e5da44e24f4b9e96272ad19d9b73466208468755f3ad8244946b35553867e554ac03c089042a601c27992a6a687025c9a15029920a23bc47f8f5a9d973a447da4f5b938250a495c57a7a6924c7cbd3597f939a130421392d8b18f146cc355137939a6174d7989c0b2a32734215912aa84f509cca85851b0a244d2d3bc26334ee5b928eec83b23b968a64e784272219560e9b69082a8f308dca3c5ba1a182273a79ec3f91fd951e624390bab57f1414d5f54778b4216d494c5897938a39b473281d1238564568299914ab2f565cc4b89c0b60b272cc078a37360966a680b99a8af035e04a2e830aa40b272478b8f1d210a20b498c5411a28e3d344e2508f937e179c46c910aa6ab3ecc2b89456a53f546c4e3548da47a15dca46929ea93b0fecc0b4feb9fd62fe49d8905517a62f445128bfab65f14744ca565b8a26596ac45d88b13916a3e0669a8eb3eb67d49ba4f359e6a2702d5cc85735716a7680b9a9ca68b4d144e759e584e66792c6cd8d9137958060eb9600b72f109cdcb5b7fb6fe26f2821d043365d57a672e95e8a9cf27140af963d1d7e539adabd04336ad648ec9189c8b5373c84d4d57d1afa226fad2eda5d13796e663cc9b98b70b6e144e452c1a582272ac9cd93913815616ac289ccb2cb65944e15ae7b5ce271ad81db03138d6c06d8089ccb60b6c144e5543f8bca50fad4bda9713796ad6d5a89beb0bb61744e65a3db47a26f287cd0f9139d69462f99a50b46b68d44e75a77b4ee2732c5bcf1f316d5e164e792ad15024a8a88fd11f139d6c6e90b9b1ab5c36b844df5a218f4e6882c93c82f324d658e41799629fe33fc46af5b65b6ca6b22a7dd4fb2f095a8eb5189c6a6fb39a473296249fab39bc7359624a6f7146c1c553c58826504accbcfe503664cd29f6c03927d949464e482c907325d82b83c84b290169763269a5cb25700ec978535985ba1192958d2b31cfe4ac2cf1c9bf013e5e22915d6032ffe2702769c59f1da545a6be09b09138a45a49155041939a44ac50f92c4ac07037406f89cd2c0645f48208e63114a678c1e188b526b2272cce497d3a8ba0b0c4e4916f03ba4a72b01c9cd2c065dac96289cf2082398c45299e3116a60b44e5917733913cfe25292c49fa309ec7e8556fadd609b2b01c9cf2082398c45299e3139a0f0c45a96032ed645dcce45603939a272c20e960309120b148f3845725cd45dea2e82c322ee2722b01c9cd083a5be2820c0dd139a037c1e190412c065b947de80dd139a577406c89bf01be678c45788b52e825daca42912b138612fc4e387fd0ffe15dcc46956f299e27140b295ed040a07fc79f851b2fa64a62820c9cf2082143cbaa57e58f326dea79fd0e31e7e5f941365603adca3ef406e89cd2bba580c9c480cd168e03645ae89bd137e56bc7ee93b1271a2294cf197412d72192432580df1bca22bc1e1992b03be5c1cbb5948522564b5c4e18be5097e12f49409b6520ba271c67c8c2d22921ff43ff8577311a5654c1693951852339486d90e32f7a3cfc5e889cb1b66310c92884ab2732271461a8c5f183e665c94a93752b36544caf699d3278a451c677920d242e3834afa98f326f609b468391fb1a8209cc0fb939b2b5a3564d8c907131da4eac2848fd51b8a5aa49be8d531ad235b4a4e52b5925625d495a592b81ba273406f83c3325645f4820850f09c564aeb728fbd01ba2734aee80d9137e03344de80df33c622ec1e188a5116a0f04ba0992b311a4d5494c9727138a3f6ca6891ef1396423c06f80dd23de272c45d80cd137a03644df9741116a678cb728fbd311a4d544e2972725323f6c4e783c307822a144bc941113920e3c1cb839b01be2714a6880dd139a5774b72976b230e4b5c1458297231d423e95292a30a42600c1c7918722564b5c1458297097212accef99dd22e964ae06e89cd2bba271cbb589cd097e44aa8f7c9cd094a61fa89dc9cd2546600c89d5133939a4a8cc019132b3b367644e44eaba8ba562ada9c3b336a53a8e32496b8a06b4204cba5b15b62a273abbed77d20696606cc089c69dab1a0c7ff5981b3020b949595915b22a66c2b76d5092039678ecf196e52dda3b547518eab138650844e65843a4626e1cc2156ed9daa52144e159e39daa270c4e6842929093b561e183c11daa271ccf196ed2a5e0b844e389cd097e4b1417e92b2addb) (ReplayFast.packedGroup 6 0x26fcb9e825b04c26f847df96e537d26f14a1f97ff13816f167df96e537ba6f8406c89bf0f6a03344de80dd04c6098412d973d0f162734bb59bd7138e15dc3ee9bc5233e1a348599350b7d326f439389c5137e1ed48c38fdb286a439491e9b69139950964bc9424b7cf50a4d7f58f9aff663e2df2d76b37ad6b9e1fb9ae6b7c7307c8a39376b2273c5cc895be193862734bb584c104c64d42defd70b1cea42d2deedbdd2ed6273299ec8c5118643cac89cf1932254ab639392aca65f46bcc5d932e9f1b100c4ec4f39ab666062b46c50f2d19441688289ceb7bb0984d1a8263139a52144e19bdd138e43b496b9653019a26f4de189cb04c25cf425797c713821e6406c89bf0f6a15dcb77930b22e63ce47f28f951f1a4cf4b2b9304a67b3e347ca80d9137e03344de9bc313960984b9e96e537b63efc4e4933d256e55044ae89531076627ab2bd0b92cae2a149615bdd84c66f5adedc0dd01be5b94dd8c2c335396f6641b9910a1bf41dc4e75bc5938a26fc28d9187378a3f6c86f9b5eb79f6f3ca429bd8b5774a044e05bd993866f3c4e69bd9019a26f413197c726a26a344e2826104b612fc06c89c7138626fc46e87b521ca5bbc28d91d6abc327140b39b872bc26aec7499bb0ab07501cac156bbad762712decc263379e6f5c4e3981d290a270ac84c571210a64247d95bd7939a12fc8955bd5a172052495c5bd38c2e18448ba5bd1a356270ad1fda3f139d5f96bf289c0b42716b4d095a5d864a6972de7d76b13996f3621496cab79726fc32788d325356f264e789ad1082502a9dfd371228e4efaa3ed47d137d6f1e21b8439042946fe1fb91beabaf610ca02528b9382053c945587bb0f64954aeb5bc3b786273420e841f2dc962a64e389c30aee62a2b77d6ef13856f1691e85772b9d583e0a3960ea293565c8a498bdad6253d4c5e9624b1b31294a9b5583ab066362a26c9c9067e5132de1c2632ded684e3248889342564961fb9925138d5bdeb7b89ccabdb052caf6526fa4de11e423f96129e535fe47945bc19fb6027cddfc9bf0f6a17fcd3a58119fb244aaca3c29f2c253cde8b992151e6e3eda8e6d48b25a169de0af84689f57212c4249428b467340ccdb9a331a216eeec4e9bbab4bb0b241884fa1a64e3e849865b5f9386059c26097c5012e6ab4daf586d9386067c0269964ac9b12e42369b9aa90f623486c4fada222236c1e555b7ab6e2722d5ac9bf11ba6ad2c51cf4f2272225c7db50958a1e42529f6d3ed13813a9e7368e6f138e419416d84bf1ff1441628791049e8f4ce47a3924ca78b42444e65491937e17fc46d91729ea726fc2bb8f52b02727340cd98129e5b270c7db95091e5a4cd2b6dd6db13996a1e149921cb77b5b6c4e6536381b24082b04d4cf2ee15b6e41a83552db6270cb0493632db6270c0cd88352eda26f43438c5f377a26fc5ae9a8729e216c43d1883b12f655cc1eb90d10ac2158cae893e51f7a5244bb59083339152468848293138a52443ea91c91f2e4f147535609878e5daca425083860a6e32b6dc68726c620d4416976d137a1e8c2d8897b18be6ef44df8b5d350e41ec6a5883906aa20eca4596db29164a04bb68ce520924e249d8938d168e26f4ad78fdd36ca30b49ca90510b621e8c6b985e30ac2420ca3996090c9219441ef8855109a64b4dc683cf1a6a3584bb58be5322a0fdc1f783f91852271c67c98a133a63794aca92c525ae57d45e89939266212e412e825704a2341cdab8fe90df24e6c67692c93146383428784e32fde139c4ec56dbaba24f94bd78fbd2db63f944e2851b03a24b3cc7394051fb6675c1e283cf2ed6672412b830525ad675e1fb99d6b50f20d4416976d19ca41249c493b1271a2d1c4de95af1fba6d94616939520a216c43d18d4b1ae620e41aa883b12c21c54bde8e0d138a30d4aed85e30ac2674c84194732bea19241ef992d079e5dac1fb89c719f2341c6f294852b2a4e6c4e18be517a24a04a45993927826d5c7f48cef350d6ef641a8355333d4d8e9b18835019a55c29b1c83b107250a43ca8355137a4d8c4df85e5377a1584a3996091f5a64b2dded363137e26f42f29bbd134e26ac38d868729e2521c41d883928525ebc7b4964d0d0e1c6cae88fbd290e26f4dde89ab134e4d8c4df986d07ee271c88894f106aa214cc9688cd34ba25ec2588929295e27147d589bf2e5e48f42bb94169f57276c7d59a772c9169767a584a534ed5936b26936d34b93eb6131976b25ad69764de85e50f2a650c2d8871b0d0e53c44bd94652d7269747db864f0faa3eb48e69b1736f259244949946b0db26f42f285b10e361a1ca78883b107250a441a835512f60f3cab983d72d7259342b097af1ed2587c3ea986d1f5b3eb47cb9549125224629b1c83501b24d8addec6870e361e544bd85b120f620ec41c9429106a0d54dde87950e361794b5b9811287e271490b89c303a262aadded99f137d521e41d883928521e5438d883506aa600c9f28953290e0334ab85487937a17bc2b0999f28be58244df87b5290e270ad50c9cd094a6a82dddd2632bae27147e0987b1f696ee62df8889110157a606480332bd163e6a7a98f92c4948460ee9210ad6f1c9cb5b50cba196271a992c27f26496ede7d987e32d056ed64c387631dfb225c7f8c91f26514a369468fc11fe13b267648ef91dfa2762dd9c2dd0732)) (q (ReplayFast.packedGroup 6 0x139cb2e89c3239a2714da7827303f66fdca9b92ceb69f099c13595dd369e4ada777d12f3016272aa9bc38108c159760cd93472cba54dc77796eaa0fb20d4bb6907ca6bb143c0f5935d25ee27141c0965ea0fb20ec41c89c12852715c4b08959106a26f43cc81dd340e624c4df878f313e6bfc90b89c50a262734c4a89cb22623f9483e941d280a109cb2d5c57b8ae271cae88835340e26fc2b98839139a5db44de91d3138215846728de5229227340cd9134a293270cb3a980b17a241549d8938d106a20b4bb68b4720a653ec6169395340e2d744e089bd30e2452461498a1273226fc4ac8961138650fc62f99d32bea4e6c5f295af25024dbcd01998d19da47ecc769c5719f2340c41d8839291607744e38d731a96272c6d996db241e4f0cb5395ad1aae4eac9b38dc50a1e5a3c69a93b91e3a53bccba86f1341242049e392170f72625cc2453b99a964f74b7996651b964ee4ce28d111fd257144029441237967169e3936b34124f24b608dd31baa68b424299c4b38f1414ce35a85a6e66a12e2bc83506aa44541fb83cf01ba037c4e6917d05ca12fca518f3b060a4c5ae2accf91a065a9ae29c3512da5460e1a59182a86f12bca1b55f787ba0f22d42da852bed55ceab988ab0795714610982492671713e1fd922ca1f746bc4bc90fb09c55e76bce89c0b89b0f64a18525193920cfc9285c4b8fa63d3aa3ad7bd28e9448e4df80bf052a448a922c9c30526079c0cd9244b8935174a2d5c47939a1304c2e5c45939e20b44c9911eb887600c2139758b88300ec01c92b8accf26f4b33907f010a4bb2e1fc9bf0ae21ed4a3e5c3db0064d42b57d6af137970ee6e98dd5124a120c5fc8bfb26fa63e4cbc89c10e0a70e6a7589c2ad4f679cb5399b6a68708d41ce93429d0f147428792aeb0130224c045a7da02e69f273fce7f1d0e4482e1bce5f1cb2419c80f58df8f2e16c4c6f5c359f6619ec8e64f3b9e762732e19c4f33863109c27158f3b36e63ccc5293c2b4b70f74d2d4fed89963fb2e17d883385b4df4bfd9990b71f27241f39b8eb8573edc343897b27ca5052e14c9c50f721a3c90c5c27939e211cada5c25937e17e42e09a74b84726fc46c8f22b2231cacc88514f939202048a75c21abc26a92e0fd11111b60f3aadfc9bd01120f9c13c95beb83b109cb4656699cc2397cb345c1b9fca6af62139abcb8331cb43da977ead1b0774b465c17ae1655a2e0ac08923115b664c990db25555a46b4891b8afc35f8453796d8a48b270c4e284c12489704eb9f879504d55a765ba8b732d625a74c245c11b51a48f44099012a4f326fc1fd9278b81f1a3c8575c0d851a09a2a4bc4b1094a12bc4e589c10f46525ae05c76904722712e04cd5f112a3582b46c3432d194caec0184132655598e4e180552cc55c3e4e7882d2e1d404e4e383f720254d86a679360b7e315dcdf85a9593266a52a25d803289561de1ee9876b80f0fec1a783c4a2ef0b148bb89caafb7045cbed5c058f727012926c18f224d50dea1b92d2a8831ee4a20534b87224d2c7ed851d249970162bb88db2881700e4e18be525026fb2e00db4133a53a3674691cab77b27340cd87810efa273c4bf9133377a272c2529b1cb07f1474c1f5bff8c9e23549485bfd938a074411c92c6b7f73e3c7aa9508b7f35174cac515da2ba46cacd2d9a513856fde25c84bd13b151de4259476b7eb438ca1f5915b22a4de2749c9c5012e3a4c96657a7918e5e9adf9d8030a3a135c88f5875b0ea2732af0d5e104c6273425f912aabc35dac4e64ed99fca48bc8ad50ad93821584ae45245938649148568ed92bc14e7e16d847137354e6e9cd939f314a341ab0ad615137d400e202809f05be400a9bfd05326fd6fc646e8646b7df2734257997eb5371e5c2d8898735356fb65f799ca9da30f747685aef937a231c2f69aeeb30f661c4e25beb8e8a1d248ad54b59e1a3c4478a872d2969634ec6d835b31a562d6d469810b063022410c9a3b30613af61aa884131b53b6e27f9aa8a89f1ec4a274ee19dc241fc76d9302b70f6e1c75e9230a8b35164c5a555d93b263f485d5b8b87260e34dc5934b2aba26fadc5d111286a2712dc0c9bd37024c8ac99c18f01b264ccbd489c4b7b76a3426089c30d564d02c94d9291379443e4de961f221d4ade145829713b150961f39424a457074413c826aab9b0a44ae64f85b51a12fcb7789c6a447488c8b35737939220a489c523fa47e1174b9b50b39882315ab05d2b12c156f7648d892113b53bb6cfd9990b7d31ebc3de89da9d433ffc37a9b929e4726fc3dc8f229d273a4c750838e9ceb5c2c73a9014b7c35dac4e65bc5939a6f144e79be1086a10ccb725be184c268d4de2c9cd2ed66f14d4689cd37c26fa4bb5826337ae271c7769bc5098250f406c973d137e1ed42bb9173242a037cdee82e73786272c13090b31fca3ca4a158f891f0a3e2cb29922b2cae4c1480b92b7287a03644df87b5019a26f4de189cb2e7a2a14bff9bdb138252643cc895d12a61e3a95bd2b712f26e2c4e45657acae272ade2c26326a142cea1e80d9137e098cbb59bd7138e15dc3da90b326a13bb606689bd01b26f8413189cd2ed66f5c4e390e51fb626fc2bb87b501ba037cde7826104b617044e2921d20e2461c28d95eb23ae4b5c89590ed07f20fbc8698eed138212b4be15be9939a5dac06680d9137a) (q (ReplayFast.packedGroup 6 0x4a049e1da47334565f65f2997cb1e3690cc7898a5b14a340ab28c9bf07fe5942a7fc09d068a53fa8fdc0970a1608f49665a4b939220ecd255a0385164526139826cacb726f42f2918cacbf485c3da8264aac7068cab14f3f882612fc79f56ebb34e55ac82b55378836126abd9c9c7064e0fd49594e7d9386066cac08e7d282d466ecd9919aa44708d47d79222b23709b4c8d9108a2eb272c20992e69fcf27247f39174b1df5d3495181df24d956ae4e2809f24da28a4ad55053a0a6672cc7797b326fd5e5e105821125e15e56bca979708c56d3e4df92f101e6179432898e29eaf56f4a2c541f806e507a8e6d8832c4a668ab2bd45d2cad3a26d08984b331a65fe8a392e2a51b5b049468d66a7e70f649f955cba60253b4ae55a8f937e2d74ad7905caa9b0fdccc959f7b34655dc9bc5ae7b5ce271ad64c4bf37354b7696e8eb52c8953ee4e489872631598e4e1829b2cc5670628782e533816d961a19beea3ef57c43cc91f6ab87570c4e05aa3afa6576adf7c51103ae70ca90dd37f3345435e1ad95dd21ad3a3e2f68e8ea5c730cccd1526b939a12bc93552e1a5c228dc971598f938a30d48a38ef7987a6a7a777d1911f61537628e851136e562a64df85ff3151412682499cb31de5eccd23597db43a2fbcc779c0317a6691ad40c9c117a24a04d405c39a0ae669c5e9928138722f42e00d38f3801401e82d97d3272a576c8034fddb43a3f72c78cd1f31e156b668f95acb1db347cc76539b9a3a56b2ba3d747273570d6ba38d08abeb57d49cd506198aa4182cc6cc5533193fae7f58c2aa6973fac616538d9fd64e329d8d3b118555f4e9d88c2ca0b74ec49c65597ab2e416a9bcd59726f1415eacb8c28a0a7414c82b5389a0a64e22824d04920ad3b3e2589a8d25893b367668ecf2fa561f6c3e934ab4fb4a24d3e53bfa88e6a92dd8ce613761410e82193beb6bf0274daf4ffb9ff6271a83ece6120f950dea1b89ccb88726b4e215c198d627062b6cd6d9139d656ecad9c34b1b3104cc6c58a3b1462722ddbd88d376d509e72f9426a6ab5e349aa59f5a08667d279acf3513795bf64d696fc9e031aac3d587910f1d491692289c4b81f1aa4e075bffb7fe26fae02c5e738093c0e4e2809f2dad5f86bf089c29db3058c76c560f883e0684b075077a0ee273aa3bc5f928ed3e162608f84b89b0cfce265b6fb6de273a997c979265d57b60e995eca8f313dca3c5757aeae273add2cf133749675e1fd99d6a5430a6c9505b73b6e6273adc1c3453705580620a96009e133c1c7848f031e0265f28c1c0d32305638ec7189beb06f60dc4e758e181aa068cc70566986a659a29aed23d242e041c90a591190766442a5ac8f12969547e06b98e09e5345cc79458a9b15226fad1ed803290970069ca9c00acbb0d1caee524d84fa4932803d9d3200d7006e009006a9fb53f4aca89c0a467271461a9147272553f6a7e93b1271241245ae8feb17ca41545e881872466273cb2e9a3d2a6559767f593b127122f9482a904916ba2f4414d80bf04fa59747f58be527624e248248b5d20aa2f4414d905316922d7c5f381df287e547c4e6565daf162732a7ed38d29fa597460f935d20a24e6462f94dd183e4d748288c5f27322734b9c8eeea9bb30cca6e8ef713995976b2e939930f2663c61654fd98564e54828939918be6d04a7e8c5f24366fbcd5190552b2a2f42d51d87935462732df7c9cf019a0f744d690d8a4372d7490d9bef139d53f6c3c94fd139e6d9439394fb287e270c5f39ac9139a4df4bfd9739332267dad64d9cb17de4154aca8bd0a9f71c9c3cc8b5f20924e24a7d9ac938062f44a27954d139967de61990b2a9fb65045ae9beea437317c4d6976cb47b0f7406689ad21b16d965a49053271253ecdb29c0317a2033413e9a3d1692414c9c4921b30f253f4b9c89cca9fb30cc6208c57189253f4bb181ed33e63f74cfb8b5cb7df2734824938929f6700c5e8819b37dd68768249388b71f27248339b8eb31f2714cc789cc9def3bdc0cd9a1d05364fac1ee99b1351d68765ae904929f668745e884af2eda26b4cbf89ce9def700c82a959517a166c61a79430b43b1e54a7d9ac917a21aacaa69a1c9ddf270cd14998f185a62846148eef13865ea4cd8904916be5f74bb64eef937e5f74bb6535da6ba3bbc4e6998fae72700ccc7938917a23bdc8245879938a30d48a390b2b31f4154a7d9c03209227045ae97a9139961ee4e28c3324c642cac4ed89d26fa5fecc3d5aa3b546270c5f29c0317de2704cc7987918663102b2ecc35138a4e348a39392a6bb4e346169394a9bb30b462094dca43726fc5af95571fb93bbe61989c5271a4e4c9ca9263183e30aa9cfc413273d6e46d799b90a0fb4fd49fd5c57ab2a27044af8961106a29fc1aa9c5720fa602c777921aa0fb20d41aa907d0789486e4e2851301ba3ef44e5867d03ba037c9fa9513339213ac273945d22da594cd5989cd1fb2095c25e84b9225e63ac7f2921a9ddf03744e580df2f92270c9fa9484a0fb27342139c5720fa27043549485138541f683e9c571382257c4b0883b10720d544e68eef03d60fe41f7850f084e602ce1889cb09ce19f48978fe526ba59741008e89138647349674eef92c2257c4e09c571dde20d41aa8839107625844af89c138ae41f44e683c71eae143c7f283f907de07741ed84273862) (ReplayFast.packedGroup 6 0x63dc4e49bfd204948fe91f95d6a8cb272c343897b03362284a329b0130ea5acc8a64fd7939a13040cd84af1fad4f9ebdd89bd0bca4bfc4e68413139647e43438795084e273c4bd84c13006066c3d98fab2ed65654c7b90d9360261d44e4906d229a6de4abc93e735d13eae3ca8427139e1c6c4d6901b1f56502a740cf8b21d547e64e689c109826172bddd7bb2eda5eec97f89cd137e109c4e7871b300626b485489c927d647e4b8557bba5fe27342158429137e5b2c4de97bb07f63a044e689bd2f76635c4df92ff084e273c38d8413139610a421596db28161e34cc94e81a23a2722bddd8d7139a4bfc21489bf2f76109c4e7871b0826272c4bd84c13006066c4d690990be6502c42588491d02517cb8f874d359a2714e4a926cb1af26fc4e098d713920cfcd5858d7939a4bfc21389cf0e36104c4e584290856600cdb798d6b93f727c80f506b938e4c2c53e906ab93f0f5ce0f9bc4a5ff27340cd84c126a14fde4e482c727ee0ddc97f569f906a5a7ae3dda9f24c6663a740c84b135a623474057bbaf7626fa93dc51524f53a062f9871b10962124860945f1d021accb38569db36e5a74b535ad9894a6b62e2dc2a51e7948ce9c69232ad7f5afce2d900f38f5713e0609c4ea16b48f42bb90b4ab574f04e485addb5ba56aacc9d9a9009a664ad11c9bf344645cae4ec7d52391726e7d994292ce15f7ea7a97fb2fbd4f766a593dcb49366dcc205c0987ee605a9eed3dd314a355aad6cd4b27524e946ab91251a6a4a1ac52d39b314a56b28ddd1bb38126922e4ccb750cca2dcae4bd6bf38b6276ae46dc8d27815d165ba8b7333f61994cd05a49b4925d12b4ec9bf16be5a72b88c3fb2e21725602694d0ad3b5a749bb5c9386a20d54ba653e790764f9ae48ccef1a065a9ae47cce532bd7236e439c8b3369702e6259c0b1891722e7378e6d238d722678b8f191fd1721e78f8f211fd1720e7328e67238d60fec1f9c8583362732c1fc9bd139a5ce4c1f5c7f939e211cbd056c199ca4a1ac1fd83f137a2714b609c7f390a270491e84cd139a6da4d79912b1392720cd969008b90b60fce3f89c7139a5b044e289bd0982720c9a89b2d2ae1720e4e789c10ae61e544bd871b135a686c35890c1226572069f29c44b8ff2734260985cb8fb273c38d9c272f415b064de89bf2d820304ab856c1b07e273c38d96c113920cfc4df83fb137a03041ec83d0ad8355f4db757dfafbe58929b5d36b2d8171ee6e98dd52d7e566c4919520b63753bc8b05c61b8c226fae31cfd533e560fe4e6819b24713a16b068fb0b8b313042139c589d5f3f948625c5983167162b00d0892c014f0e4e08bd129ea4f0a802c9cd033648e2804c3f7223943561ec94613549573ed089c76b1e763cc69f59658e36273ac6bd8d73351664ecc999a8b8f330d4e3c89c4b63b272c4c387d32c9144de89b89cca4e7669ccc75033b36e56b2dddd5c5377547f6a7a91fca50f33b4dde58bdb34e62f482b5c79b34e71e2942d9a734214be690698f29ef33de497c4ef7984e3bda89bc4c9226d4eb6de183c49d033a043709217247a27349d68a6b0c6a1ecc4e297c50982059c28d9285250d6ef6e1a98f0a50f4a1cc7b89c8a50f55c4caa9286a75b48f490b89bf07f64eb4dde89c131ae2734b859584b77b3a044df9a0723260f5cdde89c8b4830cfcd20599387f64fac06b819f25d6664c1e4936d139254b4a394e81939a066c3709217247a3a043d990b513893a067409033139249cc4e086e1247a6c744e589cd139e26b42f9819b12f626fc90b80d932ca583426095cf21aa40244e29005359a3abc7429b77226260fc1aa9c6307f63ee4d8d9481375560fe4e7983f21823ee48fc8fb0b07f0fecc1f92a4b63b2734252819b36396ac61eb93f09d0327340cd9238b48b499cd225239939a109c91c5033939a40cc4e6819b226940ce4e789ad106a25fc0cd9132a4e727340c586e1242e48f493987b3216a2712939c9bf07f612bc0c59217247a1304c6b93ad2e1649cacced99d1bca40cac32c84b27c96c6e3d89b1b009a270a7aac9c91eaa61929fac50f27ea11aa73cce791d02448281dd37931063394caf903b31995c5641c89792e293a2e3da9614a50b270c4e29285200a3a2cd58588593963ebc8ba51f79e1a3c3c8fb4f499f1e3d247db56eb97ca270ccbe905d2dd546e68dc9c5712dd537e4e28c330e2a537a92cc9c30dea4962ddddbbb310967a64e28c35228e67a2946d28d1b7171e661e9c77a28e612ae3acc1f1d1171ce6af8d6129d2657c44f9848a73f12fc9cf5c718a364b3a9d5ccef19f655ec6818d3f2b5a35649d593af1ad635b4e37d2611a96354aafdc0892bf571b690b87b1259971ae850833f07296eaedd589ceb0f761ec60f9b40b8d33f6c8a05c6783366c729f9d3f3139165ee355997a9d274dfccd1988319f2271ccaf969d31995ed64e281e7137e5ed414a83fb1d256276c41989d2781529ea5389beb8cb0264a465b1387ae6c4ae31c163308b0d14c225c618f665e62abed80326a213044e65409a812273acc4c0d103b66622ca9c9c532a655f2e2fd23d36d13ca64df85771e525852e2ec9bf0bca467ae2dcdd312463752e2cc4af09354dae6a5936ab38b12fc9624fe99fd2499c4e353c7b5166294c765a098336270ca1f818f13814ee68299c0317a5507e1ee941ead1f)))) (q (q (ReplayFast.packedGroup 6 0x5e1c4e6514f93920d2c8a75787939612944e484ff2f0e104c91b509fa13e3ecae50c9cb094a104cb0695dd25ad5ace9d396b2b92b4edcd175acdae5a5772776cc1f31063bb4d4256b3a75e698cb59571fa24a5cf2cddcc33187a2714c2599bb1d114ee69c493b8a3f761248fd96a8a8bf5bcc7ef974933de4eec6ed9993a76a4162b17cd3713923eacb175353939e21249a95ae9939e264cd745815939e264cc0a54cb9b8a59b4a6558d7a696576ab17d6c1223658bad74c82d2549439e6e490e71bba4ed2b17cd4b224a58bab59cdc5139636d48788e9ea5f72724042839d25f5575ed2c9a1aa9bb4e94a6e5465811253b27ebd38520b16ff68b094acae3b4e9ccdb93672e3952ae06694cf1f62405ca55571da76634fc9dd9a2b2e3950ee13a943a9eff690c7bf58e599da56b49ee909ca9bb4d9cb6094dcac5f4e94b175b279aa668ac802da63275e3a7ab8ed0e72de65c72c28d3bb30a16dceb5f961ab93b1ee4d3a522da222236c91658df81126d42d4dc8db0bce54ead16d3b7345960fe2749324b64b273424f9b24a01717e48055271b11e376c90993a72d864d9c6dc97491b9249c2bccc8d92f3158e61c28d4aad8b5624b629638ad0721ecb4158d9b2be4f2acb1c12d2c35403e8078fb6aaef55dc829544b939a066c89a4f279bae36cca724f2b9e563c9c95e5b539abe6d4c6b052a191ba17f42b992a0b583553cd60579587ba0f42c13c4c1304d5eb60cd9238ad935b24c525a1bad924f1a946cdc51bb637746e98dd529de3724242928cac5f4d9cb175c7d939e262cb875651937e0304b284f9fa74e68ac9d78f9ea9974ecca655037a77640dac28d3b521cd5cf69d39a2b213971869d493c9275e695c74f5577aaee6fb2d57cd53391266527eed0492aee3f72e42d3b7390950069dd9400a9bb4ecca5693bb2de6623ca6e571db11e5c72b17d4ad1f3d44a689490f12cc93eae67295f4af232734bc889cb0826504ad70d3a91aa64d9c9c98f9fa7665bcca65d3bb311e40de873971d9bb64ed27bfd3a525bf52b484ed3672de63a7e9d9988f390b4eeca6ecddb280341649dad21327095ec69c08d692f6141166b39044a7a34f446ec5749ae924ed2768d7491b995996b3293b4a72b35646b653a99aae4ea29c9cd571ad94e3e9c79392a0b7416c9ca538da71a4e529ddce0d27754e1e7069386a70b38349c25299a80e4a62e27c9ad139d3ca679489c2b6a36d444e456679cba599a911d22313956a9e19f9ab0b763398cdd85b5f94026d7ae2dc51938b549ee25e927ab7236e444e558bda09262f2745ce8b137d5c1e2f69706abf757ec4e459c5b38a273283ec35720f9509e72d9426a6df415c9b753fd868e4ff2cbdd97b138547de8fb89bca3f747ec4e24e8f906e3a3a965d2cb13894b8697089caa9ff0754a7f5593ab26273279fcf3f1399565e82b9596b87b3f64e1e54778e4251daaf6c4192bd96e967879ba4abd33964af45057a0a6415aa88c34b2a216b6620984c135b1672ea558fb0b93757c4e4d5791af2227327eecfdd3395716688d93a6b777120c492848537755e46a42979138b26cb4c019ae32ae171662139484af232724a4292ff084e10acd96979137927164d5395feb8b3711c4e089c9290a109c4e780890d0e4bfce2c89bf138e2374c01979112f65e144d389ab37926cb4209842b0852713c0b384c107b241a47688fb9033e00cca009539069a61d491e94dd223e45b49609b79131651741889721390a26fc41394672ac25cbc3d697972b1257049818e9f0cbe081cb92909d25bd7216e428f7f2e3a200481b8802b90b26fc4e388dd390a532c17388791f3e118cd70900f2ac16e463ea8925255172164e388dd26197166ca09c5932ee4bfc4e7882d0e36261ce4289ad22657166e2689c8b89f4bfc4e29c4f38b26e447d591352c5d716697f89c51f56713cb179c5925fe271c4e28fab389e58bcca089bf355e71842ff973d07ba61441e3562f939e264cb875c4f938a4bfc4e49c4f2c5e6ddc0cd913cb89f271c7d589c525fe713c4df9c7d389e2724e2c9aaeb8fb71f42b985fb35696abe21389bf138a13047d589c10f2a6abcd0d80cd2f59713e4e49c4f138a4bfcdbb89c906920f64a184fab9f56271497f97952c5e27244c39af31382512c4e28fab2f2a58bc4e49b912279512ea259c44ac5f130438792ff2c5e109c0cd9bd6ac5f273c4c9897b033644acd9698032c5e4ababcacfab138a271cbca99632f2a63644e35963939271841ee92ff137e658c4c3973d0bf60f1cc289c81139d71864e48987137e1ecc97f85c711ba6ad4e3098e3307e185430c861d3536637c8429c9cb1b327144df92ff0b8e13047d5870f31b25cf42fb85fb203e5eb4db958d983366ad4c6c983f200a273cc2e9b272afa61d44e09b7931c96dce1a689cf13264f94db9523fb00644aabcac0c12ae23eae4e292ff36ee109c4d6910cb033273c38d97a0a7cf00ec18551f9a3e60c42bddc4a51b654bfe4e6819b25fe600c2608413084e272c4e7897b0e365eec8fc93e72eda26b485498192fba3eaca0589c9242e1ecc1aa808907ce27140b3979503a248fa9f3d2ff139a104c4e591f90d0e1e5421389cf0e3626f49f389c50526059c28d9bfd139a4bfcc0184c10826109c4e797bb23f21e544de85e50e3626b4a058fab0efe3f5ca325bfdaed6) (q (ReplayFast.packedGroup 6 0x58347e88ea32b26129424f8db3275e58e4b728165283a471cc238dc51d3e4f34d31563987ae0cfc0e8851b302e4424b2f8ec12abe0fe495b94351fc25f0c27c90bb259e114c22c9350a79b33949e65b3592f226fcc889b3527ca1d2c3aa9098b32726f44e39ab1137e55ac0e8851b228e2f945a38b5d2b5e4174b0691252712307c9d893b918be7004da099d31f5633e461389c31ae663dc19f8fd107ae3a8cbb596e5079e43b4c8581652bda0fe41f789c117a236cc9408e89350a6964d0d9c912d924e9c9b39993138626fc2bb87b933fa1d448695993986a72bc6a09a2b2de6564ccc9849f2d865f0c6a99639259d48a6b0689cb094a104c914814b39425b94a7f556b937a271ce5e9ab1137e2f945a38b5d2b5e41744e18577224a4e2460f93b12772317ce009b4133a63eac67c8c27138a30ccd1887b9322230f4ab58d4b331a6964d0d93a51dda25e4a2088350bce56544e095cf2f926204dd48fd9315a4f943e994332b266a6c25884a51ee151064e38cf91dda270c4de9a311a9626fc3dc85772c1a70748928c5f17ca35ccc7b833f07ae5d0c06e80df2ed65b94e0f944132265774a67959b21da56544e08bd12502434ca139a890d1a52b4e488fe92735509e4e187b90aee434c6e28fe5284e36cc6f2909c9ddb270c4de89cb08261294914814b059e3bb4d9a9ca11fb64992776d9c931ed685614a81d134293a4e5a3937f1866307ccd189c519f226f47499c0b1e9a3fa4caf9a831e363bb2e60d71b2b2a2704be49717b7526234c83519587ae272c27f84a508260b3cb7b919503460684b8b808720ce0dd2e5ec9cd345272f44e65cbf8bca1ed4df85787af6236e2ba4d9ef2e914fde4d685f33102438ca345caba512678ae5edcbd138a72ac9fb89bd2f0e27244e39cbf137e236cde2960d29fe57744e389c3398226fc2bb87b52922236c4d685f3310250fce0c95952b261cbc87190c1311a12c49f294332fca54f2e60d595138172fed5889c8b97b72ac9fb89c3137a5bf44e084af031e564ad58c33f35613c9e79394e2b977307ce1d99cd308e67eca089376ae230f5c19f9c9f2e2226fae5ccddb390a538cc4a8f26b96f52b4b798fdf27924f3c6a996c3345d6fc62de864937e172d6ad798ccb45f36ec7688dc5395268bae59c9911fa54fdee5589c9138e0cfcd209c9f137d55aecd1956b26f172c660f9c3b2b36668ca089882b95b36ec7689236a5b35b0ca0099ef1b6643c4e4254019b723b44e54928d280145ee8bd9bf725b172aee5589c9139e077487c54c9b19a532481d5cabab2a72aad0ad75d22125b2cbcf816503ee08ba9dad6f31fbe5b0ccf7945f276e43c49dd8db320b24a349da5aa7938627049408bd117ca2d1c6728e92b957271cbc39cab138227344e489bd354e68547ec95cf138a58347515a159a6e2d1c9c48c1f27624ee4da08c5f33a6309c5f28bd126fe270c4e092811d125b0467c89bd354e26fcad78b5d350a724469f89c9224a68ace008fab22364e9cd0a8d4b1aa6698c7ef89c72f0e72ac4e69cad137e236c2f38de5139a270ce0287b92bb23714acd9c1d2b265eec74f5cad938a30d48a39caf27924114cc98db3094a564aae7c9bf0bce270c2bb98812f926cd43dc98ad2a3243042e09037b5366ea49f29432b3273794cc989ccb42b6a9c4e189c7139a27244de9a31138a6854b068ea2b42b270c4de9aa7138e68c44e289c9137e2734d0a89c503a2485cb2f826d01ba037cb06851b1f6240dcd8c5a15b42a573c6d984a52b25573e62f8bd1138627049409aa73956379469b8b472712307c9d893b93682674c6138be526fe3a24b608cf9137a26fcad78b5d350a724469f89c9224a68ace008fab22364e9c4e189c7346230d44e29147395e4f2cd318fdf11b6179c2bb978722e65764acd8dc51d3d3a8e0d095dd2dca53fad0ac427342940de0fb979eb54f6a9c4e45749ae9240dae55d595395566eecdd8ea32b9e55acacb5cab939a34dc5a39389183e4ec49dc9b4118be674c6138be517a24dfc4e189c125023a24b608cf934b227241eb8d7338023eac88d89bd395672b44df8b5d2b5e6a14e488cef1a7e72c406e80df1bca4fdc6f28c1f1a6e2d1c9c493b127726d0462f99d3184e2f945e8937f138627049408e892d8272ac8a389c907ae72b467c8b5d137a26fcad79a85392234fc6b99c011f56446c4e39a31186a72bc9e593952de6449419f93a72d860f3c7ef999306f236cc1679760a7ef352c9ee9125067e4ea46a996f32d860f3c7ef99931b6613fc8f7927d27ed72c6c7b89c8b95f3394c6658b99386271cc5c89beb95b0744ca791832cba6372e55cd37168e4e2460f93b127726d0462f99d3184e2f945e8937f138627049408e892d8233e4d2c89c907ae35cce008fab22365e1c4e389bd138a30cce559a41139172ae4df9a3135121ee46a59c9119de371489298f7067e4ea469f93dd383a5d0ce0f8d5332065764b61959b1bca517ae54cdc5276d729e9e59ca5b4c63a7acc9cdb91da2664add4d8813751728e6e2966d1d3d664e6e29c1d276e37249dd8ddd332548de6e29a2cae230cfcb884f43937a26fc2bb85e711b63d0a84fd7c9213d44a6b61945e9feb09dc7fa4ea3b8ee66eaa82cdb52a0a272a7a1c9bf137a3d0c75155059b723b44a829213270a44a482c4f6593861bc47b29334af0f) (ReplayFast.packedGroup 6 0x67a4e488d3f27124ec4da099d32d8207444bc9c011f56446ca648d7323f626fc5ae85772b5e72bc9e593952de656f4416977511ba3714a69921721c216f4a8496a91b66270cbba85bd2a12170c93089c50a3621dca4c87d3291640746f28fe52f0e49c2a69cdc520ba34d467c89bd138e72f4b1c89c1138a451c62f8c1f168e4ee46138c35187a612c5f28bd126fe270c94099e9392234fc9c493b138026d04ce98fab22365b04a6491fb137e56bc5ae9caf279635ccade92612d864e54b7993a71fbe3a446d988dd12f220b4bba8577312e534cba18de524e253bcb0099cca9a7625cd758979105a2714caa905f316e39841a798471bca5b42bc3d41d308d5aa64e18413094a5cc4db19340ac033f04dc95aeb8346037c8844e91938a57b4b9196e520bd57b60d095ecab7b53246b9905d1a6a2d1c9c48c1f27624ee4da08c5f33a627148a38c27186a30f4c2596c119f226f4e5e963913822f945e8937f13864a04cf49c911a7e70047d5911b23f626fcad78b5d395e4f2c9ca96f31a964ea49e48fdf36aa3714cf793b72b7a37148788de51d2156f66d98db91b9237746f2923729c64f3c6eb8d5f1ac253a444f98469ef333949c5505f938a074413582652bba54fc04e81f920e147ee4e281d101b2462cca781a3245153264de89c7397a58e44e0905d1a6a33e44e2914718be307c5a393b9184e30d461e984b17ca2f449bf89c3250267a4e488d3f27124ec4da099d32d8225e4e008fab223620d44638de52992270c4e08de53102231c41a9a21138a07444bc8d3501b20a548c595ef329e09acdcf8fd9034609cc13d95c71b8a57ac9309775316e648cb3093a734563394a84868322b224a4a6391fb118e20d44bc88ff120e242c82f92a72546692c4419bb7219a3d747bc901ca3f736cc9d78e9f34c64f2c8fd995ea99326fc5ae8f430aee56bc46d969f0bce53243fe960319ca4f2c9ca8dc524ba4984bba93a734c654247ef95bd2eea27040e88413094a5cc4b7b9b6303460684bc19aeb2c0223fc82f8875254d6baedcf9aeaab7b36ccade921731fe69d42e19adb29165aa2adec9c1137a5dd4a8489c503a209ac1329b9f1fb2068c0d099432b36598474f9159084e144483984e31d9e07ecade56a98d164072aded997258d49765a39389183e4ec49dc9b4118be674c4e29147184e30d461e984b2d8233e44de89c713822f945e8937f13864a04cf49c911a7e4f2c9ca89bf2b5e15dc5ae8de503a270047d5911b1a9656b428d9a61237a3f7c92e851b1bca07448a38cf9138e307c5f289c321e2104c252973130166d8ce4295bd2f6267ba92ecdb3311e72a492e9217052e0a2caec959b38c2376c21383512a26538c27384eb1bae5aa4bc3525d938a07448a38c3518be33e44e38c1f04d60994c4b81a3288e6124c2397b138c25b442139513041254fabc3d7871b91531eaf784272112544cd5984e70972531cdfb55eb938a074428d83fb013e3c0c80b95eb03f259aa748cd4b312a4ea49e49b5528bd58e6b1c89ccad3726fc14a81d10a360fecb4d9ba3013e405c74891a722ce08bc0af925cb5c34e54b799ae1301a49c2ab5c9cb21e235cc6da8d3f2ad64984b9e59fba7524ebc5af89bf38c23a7cd3199a122c267ece059caeac73272c209951d1396104ce5e89bd2c72317c82e8d35138e270c4e08bd129a615dc2f388db1bca5acc4de88c70bce46344e388db138615dc4e584130f7264442529b632e6262c49ff56b3938a074428d91bd094a6d8cb9895bd17ca2d1c9bf89c32502307ccf493b9184e3a246778cf91a065a9c69f938927626d04ce996c1139643c4e008fab223672f4c0596b319ca657aa69c9cb082626fca6989c503a212947819223374726fc14a80d933c55416b798db5274e5b0c9d79504a9a741744e089c7137a58e4e5e88c7106a69f2ba2cb5f137e2d1c4de94ad2726354c69f9745392169f64e584a5137e104c4e180d92e460fecac99b63258a5cc40d181a1288e5774bf084b9097a533cd3e93f1013659ac1ed83d3280e534ca2e9027263646bcd8290b73746485c14796852ee6677c8428507071d534e4df80d9139645d4c4294d337455d16ba29a84ad6737146da93cb272a71846a592612d653d5ea618fb2ac735654b1c80dd01be272cb9191eeac73270c4e589c708266cd42529593258a6d8c0d184b9097a58e42bb8f57137a2f94e5e905d1a6a2d1c9c48c1f27624ee462f9c013682674c7d5911b1bca2f444e189c12502309c9bf8e892d82272c20984a519f258e4ad79b63366a35cc4e387b92fc25a146e29161279a34fce489a851e4e2d729e6c9cb21e236d4c05973c9eaf27140e88f56ac733c9c4df4f578a365c8c86c91ef07b60f4c04e97c31ead6cd64e589c7094a5cc2914dc0733513c9e4e58413333e511cb7b505da0ba2732b68d3b333de72146ed96d11e4d567e6dc8ed139524eec82c959f270956f64e185773916720cae291c722ce3d9c04b95bca993339467c89c717ca53244e1556b9ae6272c8788db530166392cc9c9a51352276a82ec9c719f22d1c9c48c1f27624ee4da08c5f33a6309c5f29ab116ba26f44df95af20ba270ce5e9993118e56544e092811d1269645e89a8539225b24892956b228e70749149881366a30d4e578d41345615dc46d81d10bce146c8de9c011f56686c9d38f431bca))) (q (ReplayFast.packedGroup 6 0x2704be48979105a5dd44c9999f32766554a239c932f6e62dc477872b30aa5424a4590ad1f653cf6aca8f3d1866352ca649cbd2c7225e45a39389183e4ec49dc8c5f38026d04ce98fab20ba34d488d8cf9138e309c5f289c3137a27045e892812f924dfc7449a592d824ea4a6585770f7264446e29141351233bce4893dd1a7e354cdf58d732de63f7ce4a9c932b7a3f643568a712916564cae89a732d521f4c258849f09560774213850f38625264b248f7122da60442738f970d7a1aec25e98eb2c3e4d24ba18ec0ab7b307c4e38cf9397a317c82e8d352c7253246a58f3d186627045e894cb137a270c5a3938927624ee4da099d3184e2f949bf92811d125b04e008fab22364ea46e291413512724469f8d5334b233bc9ee97c932226fac6b996f31fbe7254ade8de50f7215dca8b9a2f2e865dac12b97872a8e5bdcbf08db32b366ffad17c9c11386271ca65857729921ee4a179517397a58e44bc8c1f19f2317c82e8d351a963cf46198bd1137a2d1c9c493b127726d04ce98c2717ca4dfc9408e892d8270047d5911b275237148a09a89392234fc6a99a5919de4f74be4991137d635ccb798fdf392a724c5ae9cb33442655486c83c507a644441fc99fd1fb616ecd179c5703ba143ce1884e723aa689c760925ea3ab1ee48e991d52bb2586c3ea98a32a9156f674989c3138e58e44e094c92f9272f44de94cb32226fac6a5905d1a6a33e460f8b472772309c5f28bd126fe317c9408e891e7a30cc9c493b13682674cb609c011f56446c9d48dc522826a24e488d3f1aa6696467793dd16ba72cc3dc8577344225e4e4995bd2e86551cd179c5703ba143ce1884e709d63f247e6942f31d63f648a44fc983ba143ce1884eb09ce602cd758fc91cc60684ca8991b097209ccc754fc98a1e5dac06e97432dca6724171945d37165264b248fc908f612e49fa55bd92f2724c4e197c932223794df58d731b8a1ee486c9109078a0f6c1e98fd922220fe4cfe92412a2e16ecba6883923a65764acd95bca4bf463cac95a279f7e1f4caee9a2722dd72564e197c9137a64446f29beb1ae64a045f29a8916ba3714e5987b92b5e15dcd108b4711de474ca4595472a2e50bc6728fe932be4f24daa99ef392a4f3c92f938a9d270fe493d5a2f93865f244de99111bca6fac6b99cb30f7256bc2bb9a2112f22f945a3974d1072522ca8b942f19ca3fa4caf9cb7345e497e92f924eab7b45848945beb906a6b6a8a0d9112f9203649b1914137d66b6c1a89447051e0a7c6b991933262564c1ed8de5094a127cb368db333c24b7aa65cd4b168e4e2460f93b12772317ce009b4133a63eac82e8d352236309c5f28bd126fe270c4e092811d125b049d489bd138e72f4b1c94c919f226fcba280d937d60a3c14f94cb137e26f44e189c7397a58e4a6489c137d60a7c14780d932aa0fec9b18be5183e33e462f905d1a6a2f446a58b4727124ec49dc9b4133a6309c9bf92811d125b04ba28b5f1e7a30cccd197c912f270047d5911b310259546f295bd300623bc9f28dc5213e169c8639a4b1f1e240c47b890111fa6a0ca848ce51b663754e488fff1d2634fcc089b632796718425c84ab06a2143ccef838eab7b5d64e4981dd084e143ce1893f109ce13ac1e995bca99735ccccf993b232664c4b79944707b63f7cac98de52f76532adf5c0d932aa0fec9b1897935d6442493d81a1288e48a49f8988107b60f4c920974d34e6600c7dd85a72c0357748bb9a9ca48344240d09aeb03ba109c287924104d6139c13995bda31e6fdc9624f3dab2a26f44e189c7397a58e4a648d4b12f22d1c9c48c1f27624ee462f9c013682674c7d5905d1a6a446c67c8c2717ca27045e892812f924dfc7449a592d823cf414a8297051626fc5ae95af32226a146779c9127ba34fc6a995bd1fb21ab4ac993e52ba269cc24f84ab39266b6c213960138a556f614a89bf1b8a64441458297242e68844bc89c32b9e35ccb7995bd351a3bf4bc39beb06aa0d4480b8fb934e56fae6f28d73138626fce5990d9078a0f6c1e999fd2cda1d543a8874b23724074c0191bb258a5eec93855bdb222270c2bb89792b7a434cdf58fb90ea6534a79ec9bd138e72f4b1c94c913820744d7591fb2b7a6a3477e8f3d1fb262d4bb582649e7b271ca6489c3137a72f4b1c9aeb23f61ee44e095172b7a379428d9a8d1e7a24bc6e29cb3322256bc2bb96b335d6146c0e889c3094a5cc4af697232dca3ec4135969b2a7e02742bb87b903f2411c86956b39b66417469a8b472712307c9d893b93682317cce98c2717ca2f449bf92811d125b0467c9a5934425f240e88d4b38023eac88d901722822d74ae79a851ae633bce4893dd1a7e5bcc6a996b32e865dacce492c5093e12ac18298c1383e6dcc93856b39ae627041359b9f21b209cc13d95c707a659b4dff560189ce63aabc3d76b04ae43b2a69d3e523713bf60d09950b7ff45849385141a6c66b6cccf55bd938672ccc8887b90aee6884be4897921a61a343a887530e7a1d248dc88ef3752474ca4593412b7a4504dff8efd21e556f606c918b245147ee4df80d923165a6ad17d3cb27926d549ca96f31fbe72dcd178d5f1ac253a4c8b889f309258949c554c9ab2a273482e8d3519f226f44e39cbd2c7227044e2914718be307c5a393b9184e30d461e984b17ca2f449bf89c32502) (q (ReplayFast.packedGroup 6 0x446c7db959b0d063714e259261320e4e9cd318fdf1d223f64354948b2b2660742d3891b2e4e2554c004e919176641c4e086831bca270c4de98811352269441a89791ffe24a4c0e88f129863d744ad901d242e3a42e25dcbd2c7253244e089bd138e64ec4df88b11176270c4638f4320ba25e441a95411f6e1a0c6e2959b2a123794c4088bf1352269469a8b472712307c9d893b93682317cce98c2717ca2f449bf92811d125b0467c95af16ba6a14e488d3f186a27148a39caf27964e54e008fab2236352c9d49a611fbe712c5a39389183e4ec49dc9b4118be674c6138be517a24dfc4e189c125023a24b608cf9137a271c4df95af16ba6a14e488d3f186a27148a39caf27964e54e008fab2236352c9d49a611fbe37940d1944719ca497406e82572da2625cc2497b0b897564c25884a51ffe36cc3548e9f2b46255cd7798010c9e1934dee593ba0ba34d45a39389183e4ec49dc9b4118be674c6138be517a24dfc4e189c125023a24b608cf934b226f44e39cbd2c7270047d5911b3276712c6b997450aee1ee46e297bb39121bd4b548db319ca33b468199b71a7e728c93093a734564d9cb7990b0b947379467680d9326235ccad693dd31a2667c84e94471ba63754884959309020a3ce5157bb93820364bdd995534295eeec8889c30f7215dc06c99311ae65f246a598d121b2667c9d483db288e4424147829f2f761a3434186f12a3252ecb5486ad149e5faabddd161295a5bcc7ef97baae8b270ce5e89c1137a712c6b9905d1a6a2d1c9c48c1f27624ee4da08c5f33a6309c5f28bd126fe4a0474496c138023eac88d8cf916be5d1493093a739827264d429c911a7e68acb798fdf2161730682e9cbd2e8a26f4b1c89c73276712c06c99553429728e14f918eafd761d4ad150b181b264c4c6890d9333e0f6ca239109051e0a7cbdd5a1592f227049b1990f0d06270c346936301b225e4e03999f288e0dfc1be9109342a485c8589517291623bc3e9963f2b2645bc25884a52fd55d164e19cbd1382712c6b9905d1a6a2d1c9c48c1f27624ee4da08c5f33a6309c5f28bd126fe4a0474496c138023eac88d8cf91a965d149d496f31fbe712c06c999f288e442414790d907b664c414f98d12f773794ac997bb3945712e4e09639138664ecbe49cbd137a271c9b194c912f2417446389a5135222fc45888bb31025954e2595412a1273042bb87b932225aa4dd493e50fa659247d491fb1e32192c2b1994326263e743d08fa4a3f73edcb44951909624c22e60c9bd138672f482e96391382271c9b1993b3102712c4bc88c7299222c445d95412a1226944d49cc11b8a34d45a39389183e4ec49dc9b4118be674c6138be517a24dfc9408e892d8270047d5911b1a964ea4be496551bca22fc67c8b5f2e8a47ec61999a33506724469f8d5324823c642b785631f3a5a040ee9c61242e0a3c14f82532d52564c6d98f33093e12ac9d787a133c2725ce525c61945607640ed80d935d609a4a67970b202e3f64b3c93f12fc20c14b955681938e270c2b78f19137a27042b18f9d3932379406c928117a22d1c9c493b12772317ce009b4133a63eac88d8be5266a485c147829f2d5236cc799973f0f42099ce4b8fd9288e50bc9f8968113b60f4ce578fcf38c2463c21393fea48326f44e189c7397a58e4c9d89c13982352c82e8d3519f2307c5a393b9184e2f945e8937f18be4a047449363299247ec6198b5f334625e446388b111765504d419c911a7e354c9c493b13682674cb6097453102712c6e28de538023eac88d959b248207740ed99fb1b66104cb9195eaa48358e44e089bd138672f482e89c726c664ecc409c4b12f2231ca6488b1117655047db86832cde566ce608d4b1a6a33e460f8b472772309c5f28bd126fe317c9408e8923f630cc5af99a33506724469f8d5327124ec4da099d32d825d146e29c011f56446c9d483fb2f9259546f29241242e0a3c14f95171fb2564c25884a5093e12ac6d995a333be6a9ce3085a7218e0d449a7524198be307cd539a611fbe379406c826b04ca3a4c139827b288e4fc41e99241394636cc20984a52e46525496295dd09726fdcb3499df0a0e13dc0fc90baa6133f64ac94f33937a158c4e3856f12f23cbc79993490b4e216c984866327ca59244979b46a66b27044de8265373e3f6479a55ebabba5bdaaa0d95d2a8243aae25c8c712f2712c84f51fb852a6bac8fd593b81b2271414a918b35d6673c4de89c32c7203644e094c9138a074414a9b9f329e3f64ae3826b35d6462ce5e89c726c625e482e88c7134a26a445f88bb310264ec8c695eb2eea641cc87950922b212c4494981d11e203644e2829503a2270c2bb994f1fb2530c7ae93352e5610a482f593b9bca72f44de88c7138658e406c89c1138a074414a9b9f329e3f64ae3826b04f609cc82e8d3519f2307c5a393b9184e2f945e8937f18be4a0474499e9392234fcd75918b228e30d49b1938927626d04ce996c112f270047d5911b16be64ec9309923321e4e9cd159aa722b24f2cd318fdf298e3714748593b938a0a54d7591fab03b26f446396551f66221caa49aee9d233a7c7488db2a253702cadd9763308e591c8944f3d8b4e5c9aa64c9cd299272f4b1c8979138e270c4de8f3d34626074c99984f35d160764e389c31e7a53244de9cbd2c72607482e9a313982) (ReplayFast.packedGroup 6 0x6346dd189cd137a271ce5e9639138663444e0948d11e223bcaf897892d3a20b44de89c52bde25e43cc89ad118e620495281d13646169c8ef9aef22aa3f6c439936d2dae6f4cc4383d71fa25174cd9569d81b264c4b3ed67d333d66cecd98310a40b298c90252b9b6fa27043558799120623fc48297e5257242149b69b1729315e264de963931a227044e183fb2f1233e44e29147183e2d1c9dc8c27186a30f45f298d117a24dfc4e189c12502668cbfa89bd138e72f4b1c948d013e6e8c47883fb19ca33b4681851b0d5637144bc938927626d04cc79a5920b64e5c7d59a1b0f32379490b87b52c6e5a74917815f2d9260f41fd89cd36fa23c44bc89c10d561e64c0188ff120a1294b9193ad2fca4ae496292893626158422f995522c65952c1ecdb3307a0fec6e9949f08b6678c06b9620b07b64bc6b98835118e620406c9987307a455cb2a5789a8d20364c98967d078952364e2809f2c72272cc6889c313822734a46851b2e46485c3da9637245e4a24bc481d132754eb61aa8835275963464e297a91399630e1fd89cd095e4b5c820819308be5882dd1c9bd2c72270cdd198c324be2704a3480d931a1497e4e297a91399630ee5e963907f6630cdb780d9078a64c4b3ec9cd138a57bc0e88f032cfa511c118925eb1876e8cc6189c1291b271428d89c72c72270c4e689cb094a5cc4a4654698be626b4a3458c3938a5ea44e651a7ae4666a2a46c9c513861aac0e8948cb74726f44e39cbd2c72270cdd191a7139a27140eb9c5712f21ed490b83fb013e0d4428992cb38da3f94dcb9c313186461c1009669237226b494199d501ae41f4171945d3666222ca4c51b9939a109ce2b8979237221d4a4c945d32e667549359893118e56344e094192ca9469edd19cbd2c7225e44e189c50a3658dc9178781234d72b66a993952de63f7cdaa9cad33de4f3cd8d9c849d97724469f5ba3938658e43da9217138a273404f81d1374664eac97cd4b27ba4ea484e5a37938a0744d1b5187938a027c1fd9b2b230e64ba8d3c7b5242e5e14951835507f6027cb1b9b2b234e057c94499e31d9649e28e0c9c50a36523606c89c513860fec04f948d2f99661e4e281d10a366e8ccc391c0a30f271404f9187395552367f2948d22b564ee4e584a5138a104c9119070ac7358e44e6505db73a485c8e15639ab2a58e2802cd53200958e6b1c8b472712307c9d893b918be7004da099d31f56417469a911b19f2271c6138be5138626f44e08bd125024dfc7449a592d8264ec4df8b5d0aee56bcd428cef392234fcaa09a310f72352c9ee8dc52752354ca648f191e2e3c6ce4486f535365aa46f28d731b665bcc67293af311e657c9db93c936aa68b46dc93cf1b9253a46ee9847341553264e389c1327626fcaa089c3137a72f4c8887b92c725f242bb897920ba53247ec86ad14e2522cac995d127ca5aa43e984b129325a24c8193811e9d532682e8d3519f226f44e39cbd2c72270460f8b472772309c5f28bd126fe317c4e192811d1264ec4df95af16ba6a14e488d3f2a8268c46a58d5327124ec4da099d32d8270047d5911b27523714d2c8cef27ba1ee4a6495cf2a2e35cc8b096f32d863f7ccf793b71bca48dc9e793c9271625e47a6966f22521f54e2b81dd12ae143cc348f78a71772bc619938b39714e06ba19954a71765e4e418ce532bd3de6a4c8f972c91550682e8d3519f226f4e5e89c1183e2d1c9dc8c2717ca2f449bf8c5f13864a04744993b137e56bc5ae9a85392234fc9c493b13682674cb609c011f56446c4e28c35228e72bc9e593952a8235cc7bc9c8919ca4e2c9c09b552de63394b6094a924c24e9c7ef8dbb1da25e4aa54d6f31b763b44ad68fdf2f253de682e8d35168e4e2460f93b127726d0462f99d3184e2f945e8937f138627049408e892d8233e44de9cbd2c7264ec4df95af16ba6a14e488d3f186a27148a39caf27964e54aa08d732de60744e008fab22363de47ec95931bca129424f84ab1b6652a493093a72d863f7ca008427302212f41a89c5309ce680cc7554a9ade607446a593a927923f7cdaa8db91da248dc9e78d5f1ac252a41d692b71d2655ba7bcc9bd138e72f45a39389183e4ec49dc9b4118be674c82e9c011f5634d488d96391382309c5f28bd126fe270c9408e892d8264ec4df89c52b5e2d7461a9147395e33e4d429c911a7e4f2c9ca95411ae65bcc0e885771ef249849d396c31fbe3714cf799130d061bc47ff8de5246e4b64672938b2102722ce4193349ef3417469a8b472712307c9d893b93682317cce98c2717ca2f449bf89c313824a0474496c119f226f44e39cbd327626fcad78b5d350a724469f8c35138a451ce5793cb272a55046b996f338023eac88d8d4b27524f247ef9b551b8a67bc6f29237279e357c6b094e9113e61247bc57939bca48da99ad2172385644e4df88dd12f220b4bba8577321e6e4cba19954aa8327140e889c3138e64ec4df8577137a72f4b1c89c1299222fc45895411f82192cca1991325225cfc90b8fdb04da4cd40d083c32dca41c4bb5979322cd55064de89c320ba72f4b1c8979106a231ca6488bb116255044e089c732763d0ca8498811352269469a8b472712307c9d893b93682317cce98c2717ca2f449bf92811d125b0467c89bf2b5e2d74d429c911a7e30d44e29147395e4f2c9ca9c011f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272c4e09b7d21f665ecd7f96fd12ae681caa38fb70faa3de2d3ec9bd139a4e74b1c89c335c226fcd0396fd138212bc4e6818f2b254e76e5e89bd35c24e74c8896390bca56bc4e189c70aee69f46e28d4b0f62379460f8b472772309c9c493b13682416c5f2959513822f44dbe92810f321aaccbd9aff2dfa4dfcd0891611356269c6b997111a6a67d44de89c30d566bfc4d389ab138e15dc3d8942f2dfa17944bc89cd094a5cc4de196a92b266694caa9447231a667c1e29509222267f4b0d90c90e9e1cec7f89548b3eb36cccfa89c112f2273406c999f23264d8ccaa944720da564c7db84b10faa47b4c51949921e65a2485693e4b3eb2d74aa399f526e6566c83093971f5653729cec9bd138e72f4b1c89bf07f669f46e28d4b139a6b8467c8c1f168e4ee4613938927626d0482d8be51386565406c9ab113822f44dbe8d35250265ecb7e937f22c268446b9999f2326701cc98944707b6564c252849f05fe36cc6728d0f27324e7488d93a524f637944e69201353e61bcd2194ad213a59b4cbc98e133c949ee14f927aa8a747b48795a7d937a58e4d3e85e51386271c2bb89cd1396104ce5e9723094a6b8439387b12b265cc4be39a092ff266944d689ab134e6f0ca8e97112bba511c12f995525062704ccf911133fa6494a17961b2192514c3a7873b2a924bdc4b99329280e3e448e454dda2365372d3ec9bf139a272c20989bd138e72f4d7080d926c66ac4a8e995534fa2702d70c9cd35c272f4e2b89c32c7263444df87b5137a17944e289c737e2272c4bc9a1b11ba109cdcb97c72eea633c7949a8d1d9e7062d0dc9bd138e72f4b1c89c531a26b84df88db31396273467c8c1f168e4ee4613938927626d04cc79147186a30f44df95af16ba6454bfa9a5920b64e5c7d59a1b13861ed42f285771bca2f946a583512efe26b44d589a71ae61e2c3bd9c9f344634d4b6093a926ce3714aca89c117a26df49409be32b3633bce4893b327ba34fcb798d53311e376ca718dd71b9236e48dd96c2b8334104bf2577fb5c226f44e39cbd2c720d446a589c531a26fc46d989cb139a33e460f8b472772309c9c493b13682663c8a38c35187a26fcad78b5d322a5fd4d2c905b272e3eacd0d89c30f6a17942bb8de517ca37142139b972b2a5f1c69a89c117a26df4bbf96c125021e64e0c9a210e5e2544df19beb1fa633bce488d7334464f7469f96f32b36354c93891bba37645848409b7ab7e362544e65ae199f2307c5a393b9184e4e249d89b41331e27148a38c35187a26f4c6889bf2b5e2d74c8a97f534b2416c9cb8fab138e686c4e196390f6a17942bb9cbd17ca6b84930882d28fa640446e864d0c9e43942e1959513822f4494087990d5650bcdf19c912d926fc44d689ab134e55248668973223e37149ed93e5215a1bc4b889912a7b735cc6f289cd139636d48ca90f127b65cf2df8c9c10d561e644e385e50f6a6fc44169261139a379467c9c1935ea35cca8289792b3668846e290cd19ca447c9f292b9215a36cc3788f9f1fd26892a82cd73139a37944e58db5232a43c469a8d3f1b8a3e7ad70c9cd137a271ce5e963919f2307c5a393b9184e4e249d89b41331e27148a38c35187a63444df95af16ba6454bfa9a5920b64e5c7d59a1b13861ed42f285771bca2f946a5959513822f4494087990d56650cdf18cef39225b249ee93a935c226b44d589a71ae65c4469a8d3f1aa654146e29cad2792723c6b989c30f6a15dc84e9a0f1b6646ecb545ae19a96271c67c9a5939225b249d48cef27ba27344e189bf0d561ed42bb8de5383250fc3979beb1ae65c4469a8d3f1aa654146e29cad2792723c6a597111a6a34fc6a98d732752270cd709a0f1b66458437896a8b91f65e4e419c8eaa0b35cc6f289cd13865414d9a8f6722c1683e6a58d732e22683ca2f58d1937a271ce5e963931a229dc397872d3746715c4e181df330e6bd4d035987939a27144e3989506a2144c4e58427372e544c27384eb330e0fec4e29b2b139a642cc61904127de3c241e99bf6b30f2704cc39a06b74726f44e39cbd2c726344dd18a770e5e1cb44169af501b264c4b3e5ba3b7462d1c60f89bd138e72f4b1c89cd186a27148a398d132661cb43978a7703be33e44e195b32f825ea44e08ce519da340cd588d35330e35cce5b948d336d72de67c8c1f168e4ee4613938927626d04cc789bd138e72f4b1c89cd186a27148a398d1326669644e19ba32f52339467693dd1a96416c9cb8fab34365b249d48dc514ee2704d1086ab17a2077cad997c11bca2f9469f8d53396e5d243be80d9052a4704c4b97cd32aa24c47f2901d23765b0ca2f9cbb308e596c5af5749b1a2077cb1c95b32f82271467c948d32bd72de6a993952de63f7ce5b93c92c8e6d54a779748b30f271404f83fb12f220d44639beb310259548ab8295330d523614a9897238d5ea64e697a9138964ce9dc8c27187a2f944e197f53266486e4e08bd12502486add1c9cb139a12944e3963931a2270cb98841336c64702d7ac5f3118e6bd28e0c1df0efa4702c68d8d1137a271ce5e9639138a6e8cc01894512ae715ca46851134d2270cbda88f124be50fcde789c5052a0fec04f8351330e681ccaa82dd31026ccc4459654a4bf497c4e0548d939a63444e2989513955ed64ab89c506a2144cbda97a913995ed64e0943f2f69) (ReplayFast.packedGroup 6 0x1441818322ade7591c62f8b472712270c5f395772fa6307cda099d3351e309c0e88c33187a51345ae89bd137e56bcaca9c2f19de70d46d981d91a96272469b912507ae0cfcc7893a52cb64ebcb7989c9224a34dcb238c5f168e4e244e18be72aee5f4c60f9b4133a66a3c61381d1186630f4a268cef386a27140ed81d9137e551c6e289bd0bce27346f294850336644cb06976b2e16236c99098612a7233e4cbc9c8eade735ccbb783c72de633e4b729c912c1a61046f1959eac8f270cb2394a713955376c3794dd31c9529e4e684c10336104c9a85647939e270c4e684c1033648ec9a884292c8e529cb2389cd138613040cd9351085248ecabe9535139a4d4421484132b8a26fc0ef89bd0b62273c4bd87a30d0e5b6c0e89025255e076c4e287610e7e1ce4a1b98751d1a650c2b18f2b2e8664fc86855c5ab2a2702a53d4a72b8a26f42d889cd138613040cd957d12f61e8c3439b5f0e2a479495c9024ab8b56544e052b9939a4d4420989bd2ed66554c3a90d10ac63a32b23d647139e270caca89c113922734260819b26a2104cabe976b07ae0cfc9699b2530ea605c76084ab1e960fe4a2e8fe12ec1591e4e789c3139a066cabe84c12c8d63864de89bf2b5e2d744e086870f4634dc4e489cf12f62d1c8f2932131c2566c95c5647939227349a884132b2a0f5c4e098751e965174afe510f8ac6443acd7d9af2c8d6f7ebb990d8ac8f5b24a7796469fdb0a7428a8fecac8f33bce4893dd2d9247246e98dd52d861214b234e93853a3a4a8ffd1ff239157f60fa81f32bf96d7e4e2851b13860a4c0b39203013a066cdaf9bdf304158be4e491251a9634dcafa911b274a33e46e28ced250e58bc681965b1ba63754a7790e7090a5714d245c73b8e64daae47dc91200971fe4e78413281671fc4e55cadb0824722d12c9cf135a4d4a8e4d6f31fbe4722e42c9cf12f64f9484c51c9ab3e4724e4250ff937e1ee42dd990321fe6ce295cd09d2cb7352c89294acaa6328bca9894d0a9d72d1c4de89bf16ba56bc9bc527b97ce270c4de89bf2b5e49eae3adc7529d6596a897c68f225d644e809970ab0a3273cc2892aaa1cf5bcce428fdf1da343c46d98ed0b3df35046a59287295a67bad93d3a5364d67bed3093c927963f7ccf75ca981b24472768cdb91da272a49dd8dc521cd72064e799273901538e4e784bf29c641044e49803322554164e7991392f271129edc5a524e33f6c83d9070a3775c2ca4254e387fe12fc88e904101a6035cb8559efa08a67bade6cefd04ca6f348955a2393265b6486d9851950a4a92b7ac3472de960aedcb9484a013271c80480df07ee271425f82e525b25dac9588ea304ae60ac8e1528da6523e449b396f3311e4edc9469850b1b3066c80992d9897e6f9477e9382b9630b9495852dfab364b7acfeccfb33fa34fcd15973d2de665e4e5892d939066362e42d6f31fbe67becf79c84a7070fdc9c158e197a227049439a4331c26d5ae4fcb47137a68c4c389c78a6434c844df571db4865c72bbfcdd3339a1144d0c5b97aed65292d0dc29331556fc638d87970bca43f4c4f58d1a3c23eca7fbcd4b224a3fda8e4d0f11b6557ce9e595f29f234494d155329a24a4e9acf2c9bf32025e64cf252f7937e2364a3d59e5938664644e258e1a9ea3fa2e17cc1f17a230cc9bc89c5138270bc907527b968e2d74d4799f6b8b7131ce2d54dd9a9633b4ad692871a064274cdb94ad29d2471aa09c9bd0bca1e64ca158f9983e66dcb539c8b390e63e2a9ad6cb2a69551e4e5954708262732aa3d5472826272ac51d41308262732b48c1df03a20774b484f1fa0ce0f5c1e851fd82960764982514f93920b3c8a756059396104cb0256c999de7244b645a71b4e272bab58cb472d616a56d4a89c49d136d7c90e56b1acb65ac460f8b4717a2414c61389c11d1247f478f97dea3fb307c5a38bd120a6309c4e089bd2cb647f474451ed8bca47b2990c64b264147b63d99902b3d3271428d941ca027271c2668051202566e628d81d10526059c11a99b8b10b272c2529884b6976d2c4e358f9b1f267a2cccc3d73331596e60f8bd120a6309c4e095972096513287dc9bd21f6596aa26d84b2b76307c744984b28225f7adc2c9c9067e13fcdc2944d1f69464e60f8e8933fa33b480259fdb31a536accfcd5339066652d08cc1f342265fa79edbeb0e5e3cf2aa6cd7324ce4e6c7cf8d3f2a9a34d2cd2d3b120b5453e1eb914ead531aac7ec91089f373e6c4ed59f5aa1216f48854f7987e20f2279dc35d06b63cea86bc35d21ad634e0d081a331a5551e4e593d735c172d6e5a93caa1f70fdcc8f5ca7ac62729a802cd4b1a7e4f74802568599ca4832e14c7293851486e5f2921b138572d65a389bd137e2d74e5a5953938a0a540e88e6b1cda5aec50e9952b51f2d1cd4789bcb8235464e089684ac734494b1c89c8a39b307ca7499172c724732d3ed26735155e9ebd389bcac73702cbb19646ad935b24c975cbd939e4244ca7835d06b657729ced62526ed6b86d709a29139965fed4f997f20c16b86d70939d138626f44e39a31397a58e44169595138265ecb7e80d934fa25e4dbe9a41312569f64e689cb094a564c0d181a1234d624ecaa990eb90325e4e40539dac72270cd7087b1139a26f44e39cbd273a715c1a8989334fa15dc213850f2f8e602caca9c1d03ba)) (q (ReplayFast.packedGroup 6 0x60ccccc838127a966a6cd499db2c8e271c4df89bd1392273426092ff0bce72747ed87b9384a273c541819b247655f49a8960d07ae0cfcaca88bb2ed627049699b252abe6ea425594333536494493291091f8a3ec4a4795392c696e364e49c8f03b26e32b23c9c9099a6e92cd4d9a92c8e2712e02c9cd0982129420992c4ac8f27340e8982ab35366a4aca89c0b35327244e684c125fe66a4ced89cf139a066c26089c92c8e26f44df85e72f921ee42bb9c25310262b446d9c05315e6ea49f290c128662304aca9a9b2a12185c30d98750d064af2b23dba5138d66a6d6c89caa5ff273477e9c8eb74b2734b068efd30c1676e4e789c333b66e9497f89ad139a1304944819f032e66a480b82e308524c5cc6e830525894bfe4e199db374a4bfcd6e96472a8e273c393936313994a264e684c12b2648ec9a8842933524a24c0f830921b14d8e4e7897903364d8c8995a41935a6902b23dba535622722dd2c9c333b64bfc60f8b4716ba26f44df95af139e6e944d689cd098261745e8959713821e64b239413314636cc89b8cf9138e35cc6f285e527122f9cabb97d33682551c82d8d4b1b8a6c04a42971137c234d486c82ff20da343c672959b27324e8488d99171866451c73e9a9f334261bc7bf5917968e4e244e18be72aee5f4cda0905b27324e8488d8b5d137a26fcad795971a9649ec830986f34864ea484e94ad29d2645cb1c96252fea4ddcb645ba59386676c97f95472c8e26fcdd289cf137a6bfc4e689c51386074414998ab046e487404e99b902ce25e4260819b2afa3ce4a0b958138b668dcdc398432e160b74b908edf1ce2118c779977306216e96aca89c0b5ff273c3939aff32226e94a145647b3b6273c4e49647135a6db4b8889c6ac8f591c4e689c308262724b06914f355a609ab23c9cd1386066c2608de51b6634dc4e489bd137e56bc5ae8b4727122f9cabb97d333b64bfc60f9b4120b637141eb833f2b2a3f4492889c117a268f48959b2524767084e47959737c2271c67c8fad302e557c1fc9201353e4e5c7d5911b2c8e27241eb9251224a34dc4de89bf0bca56bc5ae95471a96273c5a3872735fe47b499086b30d62566c8608ce5280661bc74198492c4a690c9ba9a05364d591e4e281d1308554d64e6819b247654d2cedc9c333b65d944e659c39ba63754a7799c2b3b7676caca89c0b3b72734ced8c5f168e4e244e18be72aee5f4cb238c1f3682674ce008c2716ba6a3c4de89bf2b5e71d4ba392d919f2575c62f8b472712270c5f395772fa6591c60f9b4133a6309c5ae9a8f137a26fcad79c7534b26b646d9944d033664dccee84c11ae637146f29b01290a12acbb59b9704ca4364e17829d07a659b4b645c8fb1ee5834b7252d99386066c26099db25b26c0477e9be51cb23974e475b8d93920cfc1eb819b35b263dcb068fd1326e0f3cbb59b8d2dca0fbc1fc9653093e058ca108fe12d2a5d84c7e9656b3b727344de89bf0bce676c463918d139e20d4b23954712f2513462f8b472712270c5f395772fa6307cda099d33802309c5ae9a8f2b5e71d4ba38d4b1b8a13040cd9ad933ba55f4c9b8db317a23794d809b25305612ac4e28c33385e5d3467788b1386a69842609b010956066cd928de535b236cc4de85e7118e46346a58dc524ce0fdc7f69be533c24d1ce04973f1a6a650c88d959b274a4014cdb8ce524196986a4293c7138e33e4bb5932139220994acd98a527ba0a749d493af33c23a7c8029a611a6a0f5c19f955f240272bca7a903ab3b7273462f8b472712270c5f395772fa6591c60f9b4133a6309c5ae9a8f137a26fcad79c7533b633e4d2c9c012e8e34dc88d8d4b139244949d2833f07ae51346e2819b35b23f44c9b8db333ba3794a42982b2ed670bc132955f19de724414e9ad1acda4012ceecff5095e6e32cedc9c3289a676c4e6544da89a56544e0584393862714d0d8167052666e4c2159db93920f5c9289c0907ee3fb426682e5033658347e8976b371a64dcb72849f2c22676c7f099dd35a2141cae9544d937a26fcad78be7351e2d7462f8b472712270cabb97d32c8e307cda099d33802309c0e88c33187a5134ba399132bae69f4e1a9595385e33bac89c9c3294e644aaebccf92bad644e62f8b472712270c5f395772fa6591c60f9b4133a66a3c61381d1186630f4a268b5d137a26fcad79595385e33bce1a8bd11b662714aa38d4b1b8a644c6b99a71322635ccb79964718be2d1c9c489c317ce55dcbe98c1f3682674cd478c2703a230cc61e944d16ba26f44df95af2b2a70bc6779c3517a236ccaa38d4b1b8a0b94266976f07ee34d47f698f127525dec1a7904f079e6ce41e983db2a5a46348418de3325e70ec8e79847240253a492994ad2d4e47fad38ccf9392262949ee93a91bca64bc8e48dd31baa70ec9b58483124a69c2c97cd4b27524274c9794ad2d4e53a4c8b96392c4a494a841c34f210659e2bbdc3f703b60764a6796e500a24364bbd9b42b227591caa389cf2de625e462f8b472712270c5f395772fa6307cda099d3351e309c0e88c33187a51345ae89bd137e56bcaca9c2f19de70d45e88db3138a076c0ec81df1a9637142f38835118e27346f29a3d290a4a8c8c684c10336644c214976b2e163aa445893212a726684acd9991391e33e4e4898a5364e3504e5794f52075723e17283f73686) (q (ReplayFast.packedGroup 6 0x61bc4e796db0d0e1e8c6f2857712fe16c469a965321da5bdc8678db30ac666bc62f85e50f6a1aacbf2945920723f6c30b98e2a3bb6e5ca425c73937a26fcad78b5d1a962d1c9b893c1346634fc9ee8d53239271ccb61553baa866204a9d59af968e26f44df95af16ba410c67693711a964f04d1999aeb67f1a1c4de94f12db61e8c2bb897f0b62231c2f3954331026cfc7c787d32c3e3da4a5d91dd29165ebabd5c9bf33ae591cced89cf137a0b9425f97ab138a146caca89c10d0e5b6cc3599d71a6a26f4ced9647137e5eac4e293d72b2a33945a3938935025f4c82d9aa327322f44c3889c1250249ccafa911b0b621e8c0e889cf2db61a1c6f28db3186a12fc172926712fe56bc5ae8d4b1b8a231c2f395432fba3ff47c79473231a3cbc3e98c5f26da15848878fb738f25ef47e28ced2b5a41ece1a9a1b17ca4f0490699b71a7e4f746a993af27664eec82c93852426376cc479a6329d266841fb90651dfa450c1888047077a59e4c63586b87ee3bf4d8b980308525dacc3599551f72068cc1c8f552a771f4cbde4f55937a1e8c4bf85b1204a3d5495c5b17897e3bf41fb9bd72366068ca2399bd060a0f3abd5c4bf139e25fc4de85b10e2a644479f995b2b2a27043d186872f923bf481291e5346e600cbb592b903464e0ad1bc9c10d0e6044d59959d2b45675ed5899d6ad9712fc20295dd1dfa4b4cb658fb1009e4ef41819142acf712fc77e967ab2b7656caca89c0b3af675c4e58413346e675c4e584a52a8e26f44df9647118e179cac997ab26da6c5ad1bdc8f03425bdacebd9d7346e26fcceb9647139e25e4ced89bd118e179caca89c1231a54ec4e29ba5138e6b84d43857711b613040cd9c051fb650d4c3a92910db61b8cd1e9b9922b2476c8ce5a37aede4bfc2609ae0aa77591c4df99d72b2a27044de89cf106a179c4bc99db32221ee4be49ba5138e6b842bb88db31026ea4c5684c103366b649f287d3286661d47b8953ab3af591c4de89bf33b6273cceb89c5346e1c6c3da9595138251a40e89711201168de6f299db2c8e675c4e2851b186a26f44df95af16ba58346e28b472712317cd1b8c5f33b6591cceb89c5186a26f42d889bf168e4e2446385e72b2a27045e89a8125021e8c0e89473231a5ae4c389aa3200e33949b6910f0ca271e4ce98ced2bea70d49e39ba5138e33e46728ced18be37944de89bf2b5e2d748928d4b1b8a2d1cc159b1717ca36cc9e09c91314a6c9c6a0995f26866122d1bcd732ede4bfc1eb833f2b2a33e426084bd21b20f3c4e08bd13502723c5f280dd01be0fbc9409aa3200e33940d0816520864f048f799d32b2633b4e488db32bea61bc25593c731ca68dcb3659d7937e273c4de87150f7256544e0868729e2656cbb792ff07ae0cfc4e39a8d09820f3c2bb90d30e76675acadc687139e1c544de94f10ebe5f243d199110b62231c2f399292d721584327961f2e524f94cad89a513525c54a578f9712525692b7dd53535c1591eb239ab113914e964e281d1259a07f4135567b939a3aa4aee8fb10962013cb3d936d219d591e4e489cf2c8e4e944e396fb135a5c42b7dd3a5137e591c4e499db139e4ffc4e796472df6676a9ffc9c5138e5c44de09b57350f2714d7081d1350d6d5ebee959513815bee4de89bf0bca5becaca89c0a74b6e944e456479a6e2d1c9c4964727725f4c5ae89bd137e56bcb7598a120b6317cce99397274a3eac88d8cf936ae272c8788db517ca6a3c4e4912533b6352c6e293ff138a30d4a7096c11bca56544e08bd1364e4a04ad58d3ea7ff6d5c4e5972313920cfc1eb89bf33b64e944e385772c8e26f43dc89cd094a104cac99b63383e5cc40d095dd21c24714b728fbb0b76521c9ff53a5b6ae3cfc4e55b579bca2d1c9c4964727725f4c5ae89bd137e56bcb7598a120b6317cce9939717ca27248928d3733b6352c6e2959513822f449409b572e8e446c9d29ba5138e33e4d7096c12cb63394676962f395a27241eb89cd067e58bcc1289bd2b2a676cb239ba535c2339462f8b4727124ee4be98b5d137e56bcb7598a133a62f944e0928117a26d5c67c9a59138e707c2bb91251a9634dc82d93972e8e446c9d28de51b8a273c3dc87152c364384326864f0b8243746b992ff391e67c4c705cad938a30d4cc293c1346672b44de99db19ca33b44e087a334b227346f289bf1392449469b8dc511523d0c887900533de36cccaf9b17094a104c7f4936d36c664e2e56cd733959443e4de8dd31baa53bcacd8925221d43764e78715134a6204e42874f21ba24bc869562f968e26f44df95af2c8e2f94ced959513824a0462f8b5d17a26d5c4e49ba535c23394676938927725f4cb7598a133a634dcb60965b19f269644e391251a96416c9cb974722364e944e6960d1bca3714b179353138a30d4cc293c1346634fc7fb8fdf1da2657ce419c8932f240146d98ea330c158be4e49ba5138e27346f28d7325fe723ccf8962eb0c3104cb7b5353937e1ee4e129352b3e3293c0d096f71b654d4e4e7871526a66ea2dd2c9cd097e6e92a70cc35187a2714e3c984b33764df4a7099f0a7d3583417284bf27d26182cddcc1f137a26fcad78b5d168e66ecb584ed19a9634dc69f8d53139244949e499ef208a3b42b23d64733524f544e25647a94e272a9eac9cd03a260aac7bc9c505261304c7b9c8f2ed6) (ReplayFast.packedGroup 6 0x6204b7e965520c6068ca23949708526434b855497a7e226f4aca89c11e7e272c4bc84bf1dfa0b9406c9955204246cc1829317321a6a72831c4bf01b20fecac9912b2212127c2558429051e0a7cb6599df06a6418ac86d4cf1f76026cb66990d375147964bc89c1137a16c438a87a30d0e3e3c8f294f12a121d7c81c856323d6525c98457abaf56676c96b89c503a2686cceb8d35168e4e24bd58c1f2762676caca9a81368226f44df95af16ba2f4482b89c1250261c4d0899a5272e4b5c4e291472b2e30d4a7597f52e8e446c0e88de52c8e352c6e282e5097e3cfc1fb91431dfa36cc5f29be319de70d4dde93a935ce675c69a8b4727125eac60f93b133b65654d409b41137a26fcad78b5d17a2415c4e0928130e26844cd2939725ae27148a39597186a53acbfa97472236352cb23914317ca6f8c6779bbd275270d41fb8f3f1b6612fc77e82e524ce07446f295471b8a273cd6484292ed6631ccaa81a32ac6597c851920d2c8e26fc69a99db1b8a26f42f388db1e86576488799a1200a5a14b53520d9ae6339490699b71a7e4f74c728d5333864722d73dae72f664acc958957b23860ca4da1828b052e10a4c6381a32b2612accf09ad0b437271cd709a870336686ca429b2538b66e5c11882372ed66f04def5ac9897e3bf41fb8f3f05ca146caca89c112f226f4deb9b173592068ca238835118e3d0cc4098c7337a3a548bb945d2c96169cd6b52d7968e4e24bd58c1f2762676caca9a81368266944de89bf2b5e2d745e8905713824a04c389a11272e3794b2389cf2a8e25e4ceb8d351a963714c8897c925ae2d1c9c497ab183e4ec4ced959535026d04cd289bd137e56bc5ae8bd120ae2704940987134224e5cacb8de52c8e273caa3897933ae34d46a58dc505ca12fc79f83f71dfa36ccd9d914317ca4dcc9ba9747223663a44df83f7367612fc77e8f3f139e56544e097c9137a64444bc919330065daccaa95d52e9a4e0c4df87b9322225e42f398af375226944d49aed0c9a193c3e99bdd2c914e0e9c18fb903463eccb2a98750fa659247b88f4f1f2e5a24b0f95090ac64c4c40488072659464e25f8efd07ee26fc3dc9595138226f4deb91b33022068ca239c1135da40dc9c158e999f64acc95896c134b24ea4da198032ed65754ba698e9137e1ee494089cf0bce22c4e2189a51352586caec8c5f2d7e66846729192b1d34e0c86c81a305fe564a96bc9c719f26b847d584c103366b6491d9485347a6c94d80911b30ea36cc214976b0956655496b8d7321b20bfc1848d0f19ca61bcd2193a931d235cc4e789c12f9226fcc888355107257441e290ff2916474c2b0911132ea4c848b092deb1d363a44e08fb925d63eccb2a81b50fa644247a79b7d2d1163a6b859017299e63a41e290ff308e44441fc909d295a357c6b099e111323b042f297e535254b5ebe489bf137a64444bc88350bce236c7a1988137524c84b2a87d32d116d0e25f8efd07ee6f5c8d9944705fe0bf4ce483d0a06f0f3c18299c8b5db5f244df87b9322220d42f3988135da40da8a1c4bf1dfa0fdcaca89c135e6066ca379b0137ca10a488481b522860bfc18183d106a66d0abd5c9bf33b65eac4e58f3f138e15dc67c8de5082612948788db52c8e26f42d895af16ba675c69a8d4b1b8a273c5a393892b2a5c8cd6c92d736c65cc44e08bd135022f94b7581a12bba4a043d197d331425b949b78ce520b66554e3d93992bea434488d8563238a271461a851b013a410cb6095ad31c635cca6e909d1f8a6ff2c71c9bd137e15dc2d887a321a247144e2897f106a5f747a18f8f2a125e0c9d251c58ac225fc2d887150f7247149a095d137f61b0ca7857ab937a676cb2389bf2f56271caca8ce5168e4e24d4097d320b656bc5ae8bd120ae62849cc987113824a046f28cf933ae34d46a58dc5139e638c0ef871b0e2a317c4e28c3524e671e47d5986f2d8233b488d93a92a7635cce3991dd17c9638e4de99db2c8e26fcbd589c72b2a33945a3938935025f4c82d95af16ba2f4482b98a1273261c44e789c12db61a1c3d1928119f225fc2d899d71a6a3714a78907b31c6591c4df97ab138e56544e08687137a273ca7887a31bca33e44bf85b133ae34d4ced8dc532b647946b9936b0982066cd1e92b8a6d7270434389bd139e53c43af87a312fe47947f497c9137e1ee4c8885b120f631245a3938935025f4cad78b5d17a2415cc508ce52db64a042bb8be526de71ecc37936b18661d0c3a0873d255e438486988ef27ca20348e99674a6d72d1c9c49a812fa6416c4de89bf2b5e2d745e8905731424e649d0911b1a96690c9d489c125024dbc9b897f519da340ccdb8d3f27ba354c8e496c326d64584caf9b7d18be6a22c71c9c524e6146c0e88fab3436446cc719803149e10a4bb59955307243447aa87d30ac61584aee90391f763d5ac71c9bd19ca2d1cd408bd130e24e24be989bf2b5e2d7482b98a113824a049398c35138a2f9482195ad30de16c43d181d10d0e273c4bf907b29e237942bb8d35367e35ccc718fd9288e571ccd78c5f0bca1ed4a1f825904c64b34c7a9282b35f2d1c4de89bf2b5e2d745f2904319da4dc42bb8d4b346666bc69f93dd1b66354c8e484a52e625b0c7b99160b1c726f46728b4735022f44c3893892fa626fcad78b5d20ae62844e0928124e630d44e290432b5a)))) (q (q (ReplayFast.packedGroup 6 0x3e7ed1593a7138a451c61a9547183e3e7c8739c3b396a5b0abd5d9d7139e47c441689bd0b6225fcbd589cb139a565479f93e3094a104c4e089c32b266d8c96281a103464ee498c89c53562673cc269c6521961c84b8392a4a7732d1c9c499d727c64ee4be995951382270c9408bd117ca4dfccd398a120b6317cce993972f56272c79f8fab139a1294ac981a30342271cb98841336c633e46f290f11b6a273c8f8882d24c237144de89bf16ba68c4e4f95af138a30d4aeb9a59278233bce2a98a5269234d469f8f9f1ae6231cc26969f2c06146cd4e809d31c571964e287a3139e25fc2d890ab1ec619ec28d92e72fcf074483d97e6a19703644e689c7094a5cc44e0897f105a26f4463984d31026234c5b8fb334a63efc86583bb38ca61fa98cc9cf12fe1c54d745349938e15dc46e89bd13821e8cb9885b107ae0b3c8339b952dc64344c9c992d2c3e5d0c9a45781af024c62b83c7212e0e21ccc4c57aba3e2675c4e7882d2f562714b5c81d1139a553406c918b329e068c914554d937a5654ceb91f12a9a271c9f189c319ca273c41697ab17a22d1c5f2937f20a6317c4e0928138f233b49c49aa333a6401c7d595d719f261bc4e68de534425ae461a89c524c237144df8b5d330a56bc46e8577278268ccc5293a7392e36cc25284132e62564cdb1950703424f6ccaf8d0f1a22721ccf58825373a43343de9851306e651491388fb0e664e42e4bc9bd2b2a675c8f8954d138e4f8c4e18ce5139e20b4bd58bd1168e2f949bf905318be27049409c7919da4e24d5199d319f261bc61a9985346662944e289bf2b5e2d749e090fd200e3eacaeb89cd1bca1a1c3d19a212d7235cc4bf8dc5392e600c47793e529165f64856959d0de223f4b29908529320684e475c97937e15dc46e85b1139e20b493098372156263c4c5887f10ea43843d7994532be35047cf96bf392e4a44466971523a54f6e6b98d4134564ed49e59c8f1a695536b5c954d31b62732aa6d59523e2675c4e789bd137e43f44e68f3f097e5534c0188f1346d5536ceb91f124c2499c62f8b472712273c41697ab2b2a2f4482990073546674c4e089bf19ca57d44e289bd186a56bc5ae9057187a71dc6769c35351643f49f189c325022f949e092f9139a12fc79f8db31bca0744b5c897f1b8a42acc829a372ed655346e98dd5239e114c24093db05160a5cbb990d8a7b709ac0fe92c6b1a3641cc6856b9b3ae273c8f8882d2f5627144de96b92b2a270479f93e3138e270cc4093db139e20b487e9adb1e2a4c3a9edc9bf052a4f6ab5cd9d7139e47c441697ab138a26f4b5c89bf052a59ecceb89cf23e220b4bd589c52d7226fc14a89bd118e25fc2d897a12b2a27043d1868703a22734ca796cf1fb2550c7c798b70fa654248569a22acf7271caca93e31382270cc4093dbb44651ce3fe9906ad7326f446385b133ae273c41685e721fa56544e09a210d0e5ae4a39864d0c9e158498793e5363a60dcabc8fa321995e86ceb93e31385598e4e181672cc56d36b5d9b4cb447273c4209a2312f61e8c34397bd2f4207449ed9706b447688c4e7530f939e5ef487e97a0b1a343f4c6851f193926ac48f85a53adc60c4cc9c9a53261d5b3eaca89c1137a1e8c06c83d72d9e5bd41a5967aaf57273c4c9871530a147c64e491f1374a271ab7ac2c32de94a861aa92a0a7c727344e79ad9290a68f44e5897b2f0a077c38a96d9b72e2712950c841203d47c64df89c907ae675c4e7833f23e2551c4e69ba535c25214d1e9b8d03365dac4209109302e0a4c9508379138a5b64bb087fd28ba4f8a8f8c9c9067e675c4df88dd168e2d744de95af1fba0f5c69b8c5f139e4e248f889c5186a6a8c80399d3139a3794dd295952c1a3eac4e08bd122361e8c82b8c3d38ee5b04bd589cd138a63dca4288413056077ca0557ab93862f942bb9281330a4f046779c551a7e5eac16784a50826564cb71973136c606840d195dd32726e54e4794d1013a5b34b0f85e72b055eae4e08cf9139e26fc4de99d721fa27248928d371b8a272c6d98ce52f564a344e7871f137e15dc87e88dd108262042f3988d2f7a4f9446087e3219660dc4658fa11262262c43f9548a51b35cc94699db1f3d5eae4e089cb0d0e273c4bd8db32f425e14c4086ad2b3a23d46b98dd51f3d676eddd93caaa93552484751f1b3ae273c4de89933462270c4e69ad9347a47c44e559d7b3ae2732b23c56128e56eee6e98dd529de6eea7eecfdd2771675eceb964733b65eac4e789bd07f60364aca89c1350e26f406c9955139e4084aca83fb261256544e089bd01b265544e7902105ca12fc79f8efd139625e4c6d906336063fe48d1923d3686405cc0184292e165d34a67809b2d9a66ac45d88bf280e3a1cb399c0722dd4c2698483c5288e564c94484a535c247944e55a87938a027cba789c7350e16c44bf87a32f9a272c34381d1292e3c0c1e2907b288e5c4abe6c9c50a36129420997232b264b14aee944703ca66ac22f97cca92f1e8c4bf85b1138a1a1ca9d81d120f63c0aba7c09f0a36588cba79496a61356544e089bd01b2655481083fb2dfa64344e59547094a104cb91984d2b264b14aee92e7288e026c22b845507116436aca80d920424794bb29ae0b80f1f4c86d58db81b2636ce03949786a65b2a831d59513823cfc4e597c9137a25e406c99552042) (q (ReplayFast.packedGroup 6 0x70e4a3794e12e8e446c4e09281186a07448a39be5294a2f949e08cef377a4e9c25f8efd1bca499c6e29252b7cb273cceb98d9138a26fcc159ba52dea34d462f8b4727122734aca8bd120a66a8cce99007137a56bc5ae9871387251bca709747223627049409261097e3bf479f8de5186a499c6e29be52ed65b940cd8fd935ca3efc1708be5278233bcdde93a72f96307c929d253336e4f6c67298ccaf9727044e689cf0d0e43f4ace93e5346e6834bde851d2f9551be4e684bf1dfa270ca0b946f033601442149b0aadeb273425f8efd1e7e0f5ce1b96f52bba5b94c3a9bd71ef2407cd61980306c60d841b289cd2b2612ac24f91272b2a27040e8953104e65f0c284955d25826bc4c005ba5b74a2722c15c9cf33ae47c44e69595138226fc45498d9138a60ac45d89bd23c254d4dd289790bce463442097752a1251f445489cd2b2a270425f8efd137a0f041e19be52ed65b94a978fd9338a6b94170945d05fa3ffcd2592b30cfa4f94ddb547d83a20fdcd9d947d242e597c82f94472cf210a41e88305338951f64209775137e179c46c89c1233e51f487085c310ee4464b1f965537a6184ca4590f4aa6b6e944e45531939a564c884849f256d60ae4e689c328de60ac2149530a537436482f83db256d3de61e98f78b86f0374e1b58d9b1b24a6c4e698db253656544e095352502273c4de937f168e4e245e890532fa6416cbd589cd097e3bf46f299d724c2264c9338c5f1b8a26fc5ae9a3130e256bcc8885e319f662f49f298a134f6674ccdd93972e8e6964d45920f22862732907cbe5241e55ec9cd93a72c624f6ac6ccf3f139554d64de937f2e864a6caca97ab1382273c4e684bf1e7e25e4ceb882d1326270cd1e95353602066c95789bf09621ca439598570bc6568c34198d9137e25e441689bd11ba54acbb79892a6ff4a6c4e698db25364dfcbd589cf33ae70449bf97ab22862732e08c82d137a25e44df99110f726e94bba959513825f244e684bf1e7e0fdce089b3b1fb21ab4c7f98750d06568a9bfcb4727124a6caca8bd120a65f4c4de97ab13823cfc6d989cd1bca35cc4e7897933ae20b4930899318be37144e18be7347a51bca9a819b26fe69ec957976b137e2d74c2b98bd2d62307c0ef9347304256bcc509c012e7e30cca6f9c2f33a6650c93d8cef2e8e70d49e39ba51a6a6ef49d38ce526ce4be4cfe8d3f3206566cb9e5c11937a1ee4c80976f38225dd4c8498feb8eb307c4e18b4727122f9cabb8c2716ba6a3ce3a5717af925c6cb8b529b939e47c4aca89c125365f24ceb89bd2f565c6c4638979105a22ec45f967323e222ec4e7959513824a6cbe499d7137a5eacb8d88c712f220b48f08fb327ca1f4c9969ba510e25952b39c9bf2ce60ffc06c88bb139a12fc77e96f51e3e39647dc81a3009e4ef47548fb30606641c85f5673ace65c6cc839ba8ace7273425f89bd05ca6da47fc923d368659ccc018fb32caa1f4c438932ca537273c8f889cd33ae5eac4d489a512f220b44c989c3347a51bca9a819b255e2734aca89c1137e26f446385e711b2171c25f98751e7e5dacc2b979937964a6c3269ba5321e1a0cdee91caaa6b2734a3784292a696dc64e7871536e15eaedd289c89e4715c479151f1b3ae273c8f8882d2f56551c4bc985335c22734d1e94852e9a5a44b6c5853a3e2273cbd5954712f2675c41689bd139a565425f89c11dfa614c4e19c2901b20ffcc8f96a901b226f44e683ff323e270c25f8efd2b2a27044e7954712f2675c4169ae92e9a077c3959803387a69cc8d9915d1f72158424f84ab1e3e65d4bba98b72cc254242b495c71ffe5cfcdcf90b91202485c147829f293245bc9a0888b280e5fc410e82152ce66b2c77c880f217e2764bb980fb25f95aa64e281d1052a6bacb549b9f1e3e571cbba98b71f6e4564d59842920bd70a6aca89c133ae47c4bd589cf2a8e25e4c2989c325022f9462f8b472712307c9d88bd120a66d04ce99c01139a12fc77e8f3f1b663794933882d24c237144de89bf16ba61c4ad796b12e8e483c6779c35278e70a40e89147344230d492998f9314a4e9cdd28d351a7e68ac9d7957518be26f45e88b4730e22d74b5889bf2b5e2704940920f19de307c61a925331f234d469f99d7139e47c4416954712f25dd49c493b120a66d04ce99c35314a7004ba393c7097e49846e288dd0aee3e7cc0188ef11e270f48ae91d31d4223c44df89c112f226f44638f4335b65424d2589011ffd3a866b9973d1baa53bc47c8ea09f3f317c4de8bd1168e61c45ae96b1137e56bc4e09281241e33bc9c48c1f2762414cda099d3386a30d492998f9314a675c8f892611a6a34fce009747278e37147cf89cf2a8e25e4ceb882d254e5e144df88dd137a5dd44e088c7310221fc43a908f31325954de9961f220e3d8487a4f9f9ae633947cf557599f655d49ed93cb118e179c46c88c134c662dcb018e9f221e566cb9f9b9f242e6792d10c9bf138626f44e09a21097e273c4bc99d7105a264cd7497c92e9a171c3dc99110e6e1d24c0188ef27ca70f48ae91d30ac215c4a3e929532026f2ccba933f11be587c8428ff121e570a667789bf139a12fc77e8de5139e25e4ceb882d24c237144de89c5385268c4ba699112af623bc9f298a523a615c49d39c232c624f6ac29c9cd139e20b4a37819b347a5dacba6969130a5) (ReplayFast.packedGroup 6 0x66c260935108525bea8f8d5952ed663644e791f133ae0364dc690512dc6273425284132b266d8c96281a103465f844e29ab132526364aca9b8d139e47c44e090512fc2675cb7189cd094a5dacac981a10346271414a89bd01b2271c0e8826b2dd6641c91456eb937a16c44e287a303a21a1c4e684a508264b1425e9593034625fc06c96eb20f609cc103827b041664c4b6b94950132113c16291eeb25348a4c9487210e3e432ac94c9c512fe26f42d8882d13821e8c45488bf309a64d4c9492e70d961154bf357e1939a41444e79b8d094a104cdb198d9138e5cc4a5396e312fe26f42d899d7105a5dac06c959513825f848439ab12ed5421ea799955210d53ce38a875f29e55b8e8289b8d2ed603644de959513821e8cc6c89c723e2675c4e483d7059e273425284132dc6564cb989b630346068483488a9117622fc98f9a52a0a36e34a5389c2b71b5dac06c9595138263644e389cf23e2675c4de89cb371a41444e6918b293a5c4c0d19aeb320e673ad75d76b35622722c83c8bb3102641cbde549dab2a272c82898d91382273cdc689cd2ed603648c58295138e675ca4e81d135d65bacce7549daed66ac44e456eb8d0e26f43d1897b0b6241ecb8b8f02a0a35dac4e1976513996e364e589cf2ed603644de98d9138a2734dc689c320a25bacbb580d929395baecaa990ca0a352744e45b8d939a5d94bb5595787f621d4cab576baed656544e0576b968e4e245ae89bd137e56bc7ee97d320b6675cc6c89c711ba33e462f976b371a272caa38ce520a25654a538bd113862f94b75987134624a042bb98d7331e538461a93711f56575c6769a3319ca33b4c6c8cf930de62944e589cd082612946f289cf2a8e25fc4de85b133ae47c46e291951a6a4b14ab588bb313221c4a245b8d939a6e34ced8db32bda104c25299d72ed6498462f8b4716ba26f44df95af1fba4e24c2b9aa333a663648038fab228e30d44e791f1105a56545e89057187a612caeb9b9717ca270c94093c119de33e4d2c9c91314a4e9cd708ce51bca25e40e889c72c3a5cc4db1977527b654ecd9f53dbb1b2271c4df89c30aee675c46e8cf91b8a26f49ed995f1a22722ce41905cb3b7317cdc691472ed6615c61a8b47137a26fcad78b5d2b2a2f4482b8c3d30966e5c5f289c325024f046778fdd27126a8cce998d919f26964e4898a526e2401c7d595d7137a6364d7089cf23e2675c4e18ce521fa49840e88cf9138e3714ced988127ca26f42d886870f46273c87e89c30aee25e445489a5117622fcc40909327c26344326864f29166834bde98e7215d676e9d38de518be35cce478d351a7e68acb9e99db2769723e28d89cd03a23f4497f9c8f333212f425c816507de0e14be192ceb1cf433428e907b1fca639ca175b97b71a27340e8819b09826e5c9a8576bb71a07444e4976b1396551c4e69605041a081c1eb914f2bbe5974dc4576b93926e34ceb98d923e22734bb589c335c26a3c6d995ed2c396a3e4de89bf2b5e2d745a3976b2dd63f74ceb98d9138e270cd188be531ae663c62f9389200e3eacd47928138f2575c4e48d372d824ca461a9ae11bca6e3467c8dc52b2a2f449b893c119ca724469f8f912e3e26f44df95af16ba2d1cbb596eb1fba675cc6c89c7138668c45f298d7331e317c9c490071f566a3c9409c792bae272469b96c1265233e4dc68c352b2a2f449e09c911a7e3e449d79ae119ca1e8c2bb8de511ba47c46e288a9117e3d0c887975f1d3d5c7e6b9971eac3b273420984a5059e1a1c4de87a3138e26fc2bb88dd2b2a0f5cb0e97312dee6d8cb719b951ce647acc9c9067304a6e4ab8fd71f23926eecaf9575f939a27241eb8d3703a24494b06851b067e698c75191bd2796564ccaf8d0f3906471c17e90a12ebd5dae4e69b8d03a2066c2609b9726a16e36ceb89bd31b2271c4e29a3113866e34c2b94a713956e36c6c99d7137a271c4e29a31139a270c4e79b8d33ae26f4c6c89c7138a68c44e189cd0336273c8f884c126a25dac884829d360227241469b53137e237490b952b364a3f441eb94a71b662d1c5ae95af1fba4e24be9987b20b6317cce993971f5634dc88d89cb2afa6dc4e3a96c1265233e45f39595385e724469f8f91275e307c6f28bd10b8e30cc6e289a5135222fc97b9bcb2b363a7cd3193cb067e557ca4792011f9e454ce575857b3ae273c41689bd31b2271cd1889c3132625e44e6819b2afa4abc39481df137a68c44e189cd033613049a894a7137e644441685c713262374c3a976b30ae5da4bcd952b0ae66ee4ad1868329656dc64e7899336e25dac95058d9b1b23cfc4e55935939216c48089935210d654e7329952b1b363644e789cd2b2a27044e2946f2cc60a5425f81d1379a068c7ec99d71d7a3bf44de80d907fe6e7c78f95c7139225e4c8f990f22b24574214905ea8df273cc6c89c5139a51bcceb89bf30566e94b7a8d3524c256544e084bf1e7e36cc6f289bd228e6f947bc9253183e43f48298fbf05c210a4a459ae52f95414e62f8b4727122f448299aa333a6401c4de89bf2b5e2d74c389c3929c25d1c88d89c1250230d44e281d1294a2f949e08cef377a35cc6e28ce525f234fcb9e8dd31baa473c240929aa4a7675cdd29261139e63644e289bf30565bd469a8c5f168e4e244e6959517a2414cd5199d3200e26f4ad78b5d30e2))) (q (ReplayFast.packedGroup 6 0x33b488d9c35379e23742bb9cbf319e5854b97950922b25724494922737a55c36c6c89cf27d26904c6c89cf27d226b4d12954733ae26f44e48979105a5c34e229c810d6e42b44e69547388e538cd70570db44a5c34c6c89cf27d227344d698daae1b6b74d7050ad93826df43cc90aca54f273c4b8898b254d4fa69f489cf344a551c4e4897933ae6364416970d31de270c4e697092266600c4e189c503be0a4c7445133833644cab84c9cf344a551c9f489c912f2675cc6c882d2e1a63bc4e189c505264fa44e498d931de270cb8489c1139a6bcc67c89cf344a551c4bc99d7105a5c3461a8c1f168e4e245f39577184e30f44e2914733ce49ecbfa92a30e5a26fc4e3872f19ca33b468189bd37d635cc0ef990524c234d49d89879331e66949cb9747223669646f2941302ce3714b999a1922d608e48e39a132b365c74d6c8db2b3cf273cd12954727d227244bc99d731b220b4b8698ef35ba270ac77d9d7137a6364c7789bf0bca1ed4c8089cf27d227244169a252a8e25e4cf388ef37ea6894cf39803139a12bcac291b335c16fd64e087990d5642b4dfa59e7b44a2d1c9c48c1f2762273caa393e9139225e4ceb98d9105a5c34c3c99a531de2d744de89bf2b5e3f74613998f272e30d461e85e50f6a64044e291472eea34d4953959513822f443cc92810d5653acbfa8ce52e8e33b4943911b386a6f3cc6788dd0de24394b0a95c910e66f4ade7cce519da6364ceb9bcf139a37944de95af24c26894aa38c1f1b8a2d1c4e399e735e63cfc87d8d3f17ca36ccacd9a2b26ee4eace535c6db8da5162c77da252a8e26f44e799d727d2272441689792eea6364aca89c136fa1e6435598ef11de23c4af890ad1f66438c8ef8ed3254a21cc7db949911fa4562c77d3e91392273cceb882d344a551c4bc92a331de26f49f489c9139e675c41698d90e5a6a043979af531b62732c77d8ef35c142b64e089c9215a1584378908535be5262d40d3e91a6a68945a39389183e4ec44e79547139225e4ceb98d9105a5c34c3c99a52b2a6a04613998f272e26f44e0977519ca57d488d8c35187a6df44e68de5138a451c9308dc5138e33ecd848ea724ce12fcd79986f32f2486cd2197f529b634fcda69169137a273c47888ef2be2270435587990e5e438c85685610de240a4bd38db31ae65cf28b4d2a50a3a0a540e89168b69b27144e789c912f24a8cc8281df36995c26b8489c2a7d34fa44e6563782be58da9f4d3e9344a6b84e339add139e6364c2e9c6727d24ffc4df5c9bb11a726ac2ed85d344a4fa4d70954731b2675c4e79bcf254256d44e2986d23065c2ca42585db44a307c9f49ae1168e4e245f39577184e4ec4da089bd33ae6364aa389bf30ba2704e13998f19f22d74ad78bd12b2e27148a38c3524f65fd4d2c99a5272e3eacaeb89c711ba17942608e7d03360a4c85a8ce519da610cbfd9be3392262949949711344a4fa4d70819b138e26f4ceb98d92a8e709c4e28293216a6b646d989cf379e4a840e8816711ba17942608cf91b8a5dfc4e7897922661cb479e577f9bca51c469b977f1a7e3e449d78e9f2ebe2712bfdd7fb29ea6e4ac21c9c503a23f1cc21585db44a4fa4d7084c130b94fa6e3393e91389719ed12954731b2675c4e795b5379e4a82e13c9cf2b6a709c4229be6b44b2734d129c67302a104cb7b81a10346469ac0ad8151386273ccab89c912fe26f42d899d7105a6364aca89c138ce1e5c38d89cb0d0e5dd4dbe907b349e27140e88f02b02b273ccab89c912fe675c41698d9379e1c6cd1e98152859655ec6c995738ce69044e75957939a6894e3389cf31b21c6cceb89bd32ae17ac2f7981938fe272cb7b81a10346469acabda2531b2675cde79c67137a273ccab89cd344a56544e09c6731b2675cde79931137a1e5c4e7871b203e72a49509c37068e1004a0595dd290a564cb7b96531386127c25589cb2f8e513c34394092e6a23c44e2959d1f665204be197beb2af272441685b112fe655cb8757bf83a25efad12c9cf31b226b4ceb89cd137a17cc38d9bc91082719ca4297ff13862704b7e97c728a2485cd1289cb094a6134b7b92c504be652c9735a258be6273c38d89ad1382514490b96fd138a68943439a23310256748ae89c6b14721b44379326ae132734260985cb8cf719c4e289bd31b226fcceb97091396628c3da89cd27ae129420989c72b264b14a1c88dd21ca097c12c8f850a36475ac51d7091396628c4e15709b8ce26fc4e799d731b25c244bd89bf137a1e5c38d9bcf2b2a270434390252b2a27043439bcf139a25ec4de89bf21fa17943cb92a1203e70dc88e834722225774ac984b1094a50b44e187b532021aacdbd947b2b3a70aa812c9c9105a4094a16977513861aacad3959513821aac4de86870f2e1c6c8129413379e43f479f90fb2a123edc85694b51eee4f94d8e55a7938e72fc2bb98cf2a123da4ad35b1db63a41d2a16c9c503a22734a428167052650b4df99a1eae13675cc6c89cd139e1c6c4de8841135a6894b849bf1341255f44e15c67937a675c4e69c6733ae6364dbb89cf12f626fc2e38993137a43f43cb959523e2273cde792a1223a447c88893e5347a6f428f8c9c113921a1c41685b1282647c2e33c9cb27ae12944e39a3138ce270a8f8d775349d5dae4e7884511de447ac6cd8d92ed647c44e696fbb5c2) (q (ReplayFast.packedGroup 6 0x4164cce8dd727a253bccfc54f1b2aa3ff4d4e82112a7d474ec4a89caac83178c2f089c912fe16c434393e52c82474cbde94f1298640e2c17d595138272f44df89cd31b25f5421392450aee271428881e706a270c4a4290ed305e6e2c4de959513821e8c34389cd31b25f5421392452ca6433cac989c50a22079c1a89c311392715ce5e89bf33923ff41828617383e5854de2820b2f9d6e2e88b965f21a650d47f28203259d60be0b2820f260957e6e5e89bf0aee6364bea89c50a2226f46878d113906722441295f9305e6e2cc2487bd24e962863d79226b28726f43d19942b13b5f5461a89c5137a72f44df95af16ba2d1c4e08bd1313a6282b74cce531e55f56bea98d9383a2732bead7d531b2602c4e557d5afaa63644e68427139225e4e2b9cbd137e26f4b74977528e21ee4d1889c7097e55b44e0915d1e76604497b992d2e866404c8a8ed4b25b26f4bba92f7137e1ee44e4992d078a62dc88895291da94bde4df87b90bce5e6497b8ed59382542476a8fb6a8e363644e6842713861304a3856e9939a5f54c6c8427139225e4e2b9cbd137e26f428783512dd2270c3dc9911097e55b4aa882e5383640bc1fb89c129320e24d9d9981297671a2c88dcbd137e27244e696e913861ee4c6c83510a1e5f5421389bd3222715c4e39ae10aee1c54bff81dd30d227048f297c90d0e0f7cd1b94f1383e6a34870873b21a55ba6c6c8427098251c2a4cd49913915f56d1489cca25f4a14cbf56b5ad6a44bac8ad18d07ee0f7c1e7502fb97a26fcc6c89bd2e86179c88a54998faa2264a4c520ba41640bac50cce5333663cad1bd041346e272ab33ce6b1cb6599ad63cddd358d4e1e6ed9386a753376cd6352099bca4822d45da8b275163b6c7693a8a237446c9d453a7b1da4e9acd3d9a7314164aec9589bca2f745ec4e64f659eca2702d4dda9b137d3bf677e89ccb93b72744df5799af3226facfbd9f732296ec672e9bb0a0fb397483e5abda72e3eaae00d9d338023eaaae1d0f31252570ae5ec9cd31b27074e5e5c6b92e2262c4b75a01b40271aab38c5f12ce1591eb2389bcac8327244c39640b97b72f44e382e5080a636428789cd084e405475384bf357a5f548d9804f23524d447fc82fd1d4a5ba48399988b3033acccc05095939a272cc6c84ef03ba42541ab83592bba69fae5ed8d9397a602c4e55cbd939a72f406c98d9309e27040ee92391386109c9f489c9137a681cd1a99552e2e418cc865cbdb1b2077491c89c3139a109c9f49595138263644de9a072dfa68d291cc9cd31b2066c91c512fa25e3ecab63c9c9130e20ccb6353e9b1b2271428893e9052a079ce5e809f1e0649b4c1989cd084e6704d7089c5013e079c14a93a504060354d3759c1939a670480196cab97b2714c6c93e903ce2734e5e93e9139a63642139245138a27240f3922521ae56544e085112d765f04aa389bd12f25becbba84bf22ba44f4c698efd3022231cc5b95091ffe1a0cc878fc12b8e3ed4b9f82db31120d5c15f9316a1af2714c6c93e9139a079c14a851101b2435c135820b38614fa6c6c89c527d26b74c6c89cd138a075c213809f06a243a410196d6b5bb6b74d7083512c454fa6d6e89c527d2075cc6c53e9939a4fa4c6c8427137a2724d708797138a14449129079354263644e68427138a14444de93e9138e2724d709079244a528c4e085b10f2e1a1c83d89c9244a5dd44e0868713866df435585b10f2e231cc409693313262dcc9a97e50fa65424494892b1d9e619cda287351ed24cca83dd07b138a272491289bd2eea27044e19b7d0b621e5c38d916f119e4d1438d89c9244a270c4e086ab1fca0594d1f8fb930ce1f4ca7d8889210a542480891f7203941ee83d87352c7a3f94dfd952d06a26372dfdc9c313821aac4e485b10f2e4c54c9a9bfb125224acda2901cb543272cd50954531b2109c4e2871b20ed5516aa2952d118e0d44c6e554593961294c6c8427137a27242d889c50a22551497384592c7a41ec85c84ef207947de4949b44a2df26f44e485b122de47dcc7d54a3b1b2273421397fea7d34fa44e089c929466bcc4e654a3a9464f5c4e557e593925d44912990ea94763644e281d727d2270c4de9b7d07fe27244e694a3084e12c4ba892252fca643ca9688c706a20f3ab86c7d329f54fa6bf498d9939e63649f489ad139a5c344e184c125fe26f4c6c9a41137e1794b8689c3344a551cceb89c9226e271ca0b9ab50ae67202a0bda41137e675cb8689c331b2273c9f489c9226e271c46e89cd105a6894aa38979137a17944e28167282e1e04149948503a248f4df9942324056906c6c93e9139e69044de98d9139e2734b8689c3388e27043cc84c1344a551cceb89c912f220b4bba99a513267204a8299272ed617bc2b086b330063cd4d7291011eb659847db890124096696b869add13855c36c6c89cf27d2675c4de970d137e1794cd29c8f29066db44e35c8fb1b2273c9f489ad334a675ce4789c4b34b26f4c6c970d137e17944e789cd344a551cceb89c912f220b4bba99a529067204a8289c7387e600c25f961f35ca7062cd2da252a8e26f44e799d7139220b44bc97751a6a2d1c9c48c1f27625c345ae89bf2b5e3f74da08c2731b217943da990127d2269c4d599a5138a30d4cc79147187a4e5caca89c117a21e6494086ab29d63394bfa95f5250e) (ReplayFast.packedGroup 6 0x6fe47a551f3819a0f74a2383d10706271428d944b13863f644e389bf0aee49344e091f30342068c4e29b9128aa51749ad9a9ca3e711ac2329a8d091254540af9997061a1bc48f94f23a896270c4df8fd9138e1ffcaad803b138a2734066924d138217f4ac38f0d0d0e71bc46d99f5106a25fcac688c3118a3c8cc01848b254e3a04cac945d1e964cac4949be92e1a3daa791c9cd1e46493ca2589bf1fb2271c3ff89c5019a17f446d9393138a2734066946d249a270434383dd33ea25fc2558489288e557c9fd82e307a25174dcd83f931fa5fca927d5dd26b62712c1bcd4b288e557c6a983d107f260dc4d2924f2e1601f4a9f5837819a27341ee944707a20fe4aaf8db30346512c4e18fd9249a270434389c7137e236c41a897f1182230c462924f3006122cb8598371d026564a9f945d2c923e9ca038f4b1f465e04df48f531ed5493e4e18fd9138e26fc2bb8dc5139a49344e0924f24e2146c4e681a309561224a35827528da58ac97794d1025e5354c1499fea49f0c349629a8d2a2a541cc5c8825067a1ef49279979270d51ae6e299e12cda4e1aa2ad45528d572365ae89bf186a2714cca9c8d31e566367e794c49e4707444e25393a58a6a34c5c921724553b9e25e8ee6a4e3273424f84b9258971be4e289cd019a71bc13c9126b5571e94d5559f5939a27244e280cd38de09e4893565f937e271c4e190ed2cbe62e27b2c9c10d0e26fc4e1803b38823d949ca92bf0f4a403ccfa534d938a25fc3ca871b135a1a1cb94934d0b52074493851d7a42e475a807d521201d4a1e9438f19272572164df871513262364e4285fd1e453f86db09322b81b501c30f992aa72b270449486f7257d71be877960d2bb96c3edc19b0ea6af3eec46d857737064d5cd7d8fdb0bce17f4aa7929327ca50ccbd19096a9e700ec188506b8d0e270ccd687b92f92568c2b8855f2a323eda7b5c9c32a123edc7b5901cb3a36744a849782a8eb51d47d94f8bb4ce228ca5e51e393961a1c4bf87d523c66de4b248ecf1f1641aace8c8db0aee272441a897f242e0a54ce8970d215723c485553e783461294a688fbf058a3ecc1ee93e72ab53a063ea91e31d025922d57c9c30f721bd4d60933f1e1e1d4ce42539d8b8e264ca59570d91b615dca809a671ea65c34aa7599f809e59dab47c9c117a25a3ac1fc3ed096660faa22c9c30dea5112e3bcc35138a662ce3b59d1b3a2699aa15d8b92856674645b99d0a727352c69a89c9295a4e4cccf99a0b9176654c799c8b27394a1e69a928729ee34d44e494ad27266abc8b05ad9b48e4b8ab22dbb31f696c3eaee8266aa6754cc4e65a67937e236cd335247897e491aa99c4bf22553fe625f82e51ff15e464e187b92a2d6c0690b90a4b31765f45f289c313822f449409a4733155f56c4197d5270d512e4e6944b2e722712a25d44b139e6c044e489cd03365e4413c80cd2a665dc48849b0f03e607640f79a3d242e5914bb695e9138e1304d6c948530ea6de42149b7f29e66a6a9c3d393270d57a61ee80cd2bd2405cd525a2bb45671bc9ca5b01ab2a512c4e79791019a27340cd9a3d35b2605c1fc833f09822704c3a8f4b28ba6c042559b2507b25dc413c808903ea70347f08374b8c7600ca4253c396ba2f44d2393c338c567de45a88bb2811718e5ae89bf3346718ccfb5387b4c64e1ad2bc41b2ded473669a89c919f63394a7b99951aa6698c8e69a569faf57748935387a75e5996c47966527524e1c7eb5c2db09670b4971538da6964e32971d28538ee4b8ccc6589bb916720cc4d51cda39a6bf2b86d70d13913c8e79189bea74f4e9cc0698ecafab354c765ccf91d956366c6c97d5138a2734db290953452273284ac9cd31b2109cda189bd13926364e2b90952a8e25e44e68427290a6b84d649775097e6044aca89c122ba5f5492289c503ae1444e5e89bf0aee3cec2f388c7231a542476a8f190c9664042b19313211e485c40591d71e593cee84a98d9139a109ca429ae1097e3bf479d91b3084e0fdc81b9114b5932734c6c97d5084e49144e29cbd35926d0a84ac9cd31b25f544e29095139a6364bea8427248a56544e089bd0f4627242d89c57397a26fcca1974332aa43442b19640b28763644e68427368672f44df89c92b2a2704ca189bd31b2715ce18897f2eea273421394852faa49142d8857711ba60bcdc98fd91e3a64e43788ed526da4204258892b12525e043de98a0a12b62544e55b43938e12fc17283f736864acae18d7d5138a63640f389cd0a220d44e189095139a63644de89c938ae474c4638ffd20fa72f44df85e72b2a2704b2397d5138a14440f383513862109ca4292452d8e5ef41089b3f2a7e271caee913ca12b13bc4e551d3939a6364bea8427248a56544e089bd0f4627242d89c57397a26fc8e9974332aa43442b196412129474ebea89c5139a63648e997d5138a2734c6c98952faa27144e698d9084e6c5c4e3851103ce0d44e1889bd1392715cc1781a1034653c44e697d5138a63642139b17138e60bc0d08d35397a26fcaca89c1139233945a39389137a56bc5ae8fdd2fa6576c5e8904b248a4a049398c35290a2f94821928720b64e64afa8d4b223635cc6d99367328633e41a893710b62715c6e2826333925b9462f8ffd05c646449e0989d119e57e4caf8d5327924e4cd2b9b55311e53949db9ac72412))))) (q (q (q (ReplayFast.packedGroup 6 0x5834afe944b138627044e589cf36ae26fc3dc89c7384a2734b0697c9311a03349168fd903465774bc894cf35f557f6ac984b12ee2533cafe8fb928ba4f948b6506b93965b6c4e389c3137e15dc3dc897b0d0e5f24e12988d11b65c347cd95a33036556c876906b35c7600c74050df819a55c29abd00f315d6bee1ec8577019a6bec45c93569deb4abc84c83552941581e2f29076b153271c4e186ab137e62a42ff87ff0ffa22ecb035b57ab2a6d5c4e281e7139a109c77a90deb067271c4e189bf0aee1ed44e486ab292262a4a8487d531213bd677a994136ad3bd677a89c12896270c4df97dd2ed96d5eaca9b5727ae272c4e29833052a6d5c1ff89c1139e2734d7197f712fe12fc77a871b2896270cc3b974f135a6f24bee98a70a3644ecb2891231ff6097ca7358339382512c4e189cf1dea26fcbee80cd2ae16b8edab962713916d5edab89c9138e3bd44e789c5139a0334a2589c307ba55c4de09ae3300656544e097dd137e0a54926943130665bdc80b89cb1f724d32c53c9c10d56273c416871b135a629c9a69c7d131e181cac68f01118a230cae1908cb6af512ce2689c7138626fc77a89cf36ae5c4283bc9bf0ca23a2a77acef5139e41dc8265a57b4ae273283bc9cd0346271477a89cf03ce41dc9ad917c9deb033477a9570b4b7696cccf90169deb27144e680cd1dea0f749df80cd04f2449a77ac9c52b323bd2926d44727e13bd677a89cb139a104cb7b89c52e464d6caee4ef5938a033477a89c5139a033492689c10d0e71bc4e389bf11b60f74cfa944b1fb2068c0d0900703ce422421385112da651b41e892712f2e60fc8059007138a079c4e681a30342422428884272da60334a36983f2f2e0f741e8944b13863f649269c6f137e271ccfa947328ea4da47f291e3117e42941019217205a69d28f1c9cd138226fc4e3947328ea23c4a2589c30aee478c7ec93691fca5ef4a618f1111b60f7441a897f369271ac4c798a329a222f445292c51eca6aacd4689292a0e622c866900f244e517498888230625628e4c78fe52896270c7ec89c1138e26fc2bb88db139a0f744bf91e329a24b14d4695152a0e628cd5b88ab355662fad5bc83513822304d5b8f64a017557c1fc900b258a6a3476488bf11766c04c5c4ec9938e512c4e189bf0aee2714066924d13823f64d4695070d0e109c28881a303424224b6981e728da0f74aaf83d107f2402c46d883512fe3b2445287fd28ce271c4e189bf0aee236c41a897f0f7a3f4c7c59341129a478ca845467a8ce3f3ccb389d8a8cf5ef44e0897f3556068c0d090892896270c7ec868707ba271ca33930b05ce657481891d913326cbcda48fbb0b52577476697029d93271ca2589c3137e15dc4e280cd249a27047ec9a8d2a0e1a1c46d83dd2a2a3b244559aab272a485c3de826b331a519a764c9c31fb2271c4df857711b62304c5c88c3118a485c3de826b1d9253149638fcf21e6665a77ac279224d3e6e35686a92b454e564e389c3137e15dc46d94bd3035519ea33830d248600eca2e93951f3644e2805c4892016463c9b48ef52a1560fe4e6842724e20334c1f985f094a54942208ee6a9a32734244838308c15e5e4e69007084e03341ee81a3034242244e296d32896270c7ec924d1382271c4df87ff3102556c01d9796a00f27340d1944b13863f64e3789c7137e15dc46d83dd33ea25fc4e280cd249a27048038413094a49c4b9892c5097a53444e3944b138626fc2bb80cd249a27047ec84a52e62541c46d83dd1e1a3c2c3ff85fd27ce556cb5198b90076485c3de830d04d6704c19b94c51f9e519c4d296aca9a35c8caee94d11f7642ac45d942b242e09e413550aba7ca271c4df8835138a0334a2589c32156660ca43994933a209e41355007939a068c4e2900726b65c2a803c9c5139a033492699f538de401ccfb944b13863f644e089c7137e15dc46d897f28ee22fc45d89a513525cac28d8fd90d0e271c4df88db12fe402c38f88f12e0a4da4a618e81229a3e9cc6b572bae5650ac90b922aa8ef27144e680cd249a67d4e37900733ee06840d18fd913821a1c4df89c7106a42ac80592c528ee2294c468fbb0b525802a3bda8d138a2734066924d2896270c4e09c6f138e26fc2bb88db289254547c399d12455402ea23851b0342068c41a897f09621224ad18fbb0b52402ca3b95dd353a46447ed82e328ba0e34dcd97f3075e592acfbc9cd0346512c4e18fd913821a1c4e389bf0aee236c1ee883512fe51cca3a97bd11e25c149b494c3215667dc740851d1316263c45f89a538ee10a424594d11eca24a480798af23ae442a7b2c9c10d0e270c7a5945d061600ec7b286d9257d71de45488bf0a3a512c4e18fd9138e26fc2bb88db139a635c962972b2a2a541cc5198bfa8ce62fcb9b58d79fca271c4df857711b612248a6846108d22474173900f264e1b74c5750079b6627340d1944b13863f64cfa8c5f138a03349268bd120aa2f944e0928137da401cc6b99d31f5633e45ae9c7734b23394a7b9c6f1a6a5b049d389c7137e236c1ee87ff310217f4ac3955b169200ece469837289627144e680cd249a270c4e09c6f138e26fc7ec87ff2ab600ec2fe95870d0e67d42bb88db106a25fc79188a9134a47cc258892932b2517489c8883110e21dcdf496a0a3e725fc4e280cd249a27048f998030916) (q (ReplayFast.packedGroup 6 0x3f2cd489153135a232c95a55bbafea312cadd97630e7e6dacda7506193923bdcb2d98d904f2033404483d928620cfc4df8fad0aee6644c258c5f377e5db2cc8c9bf18961cfc94990e1304653b432e99909def6364a288c1f139a50c45ae9a1d27620f6419f80cd137e3eb477b9739186656544e08bd120926d04a4499d3353e418462f8c4b381656ecbb194110e7e5f7ccf9997f26f2691c5a490e517cd3bdea288c1f067e3bdcab2512f983e68749d8997d36822f944e189c117a24a04d23912ea8630cfc1ec94309def2d74d0e93b1138665f4da099d318be6efc3aa873f1866312c77b565b93262724c6c89cd2c4e34dcb60965b19f20cfc1ec8089224a033413c9c931a96371467293f12b6e4944b0698172ae23f44a7e95f529ee26fc4e58db32abe0fe4d7b93af29de56545e889c1132627244e698d9019a605c1fc911128a256dc6d989cb067e4fc45ae89bf1fa255c4b0683d924a2022469b8279183e724c6e28d0f2d56720ce449c87313665e4cda96651fee3a8c68789c9067e27349f889bf019a55c41ec808904f2066c26092d327f20c0c17e92f125f6179cc8198489d47270c5f287b90aee3a8c4e4830305fa4bc407997610bce0e6cc2d4ea3ab263f640d181a11d465e44a558c3335362d24e4554efb32a354c9c38dd31baa53bcb368925090a61d44df80cd2ae209e40cd81a30342270ca5587b91f6a6a6caf25875a7f26a6cc1195e302526732e59d35b382d5d6ee49980308265d6ae19d12b225a710c4e550a787ba4faca189017032e48eaa32c9c928ca6e127bdc92f201d4b6e4e084af00724b6aafec083022e4c8a93fc9cb09fe0b3cd82927eb4d75ee4c42513581820f649915b81a5326e02e49dc93138644d40cd89ccb92725244a0894d392669acafe89c731b2077413c980b13963dec3d89595214e70ca7bdd8d92bfa271c0669a6b139a272c4a48941129a724c7f9826b1382485cbe49c32a14f5f244e05c33819a0f749729941384a521ad35c9cd31b203340ee894912822534e4998d907ba0f441fc955f084e671cd3597ad31b20f74ca089bf2bfa271c4a48941129a724c7d69571129e1474e1987b9297a109c4e4969f338e0f441fc955f1322263485385ff2f8e512c8a296b71d1624bc7bd50a784f255c4ca089bf32ce109c1ee904d04d63f640d181a1303649c4d4689d9258a3b1c8539589060e6a72d35c9c30982066c24d9a6b231d637ed2f98deabfb67b4c6c55fb93920f64afd5b2181120a1c27e8218a0b3600cb24568f97ca5a3c4e1599db15e271a904d209333a4162943d4f71a964a1aa2dd45b11566c82d2dd99b24ce6652c0dc9c7138615dcc0d53f187ba4fc2a25c9c3137e1ed4c5c591d84ea6472d3bc47334ed51464e69451097e3bf4a259a5b28a24f5ca2889cd137e12fc77e95fd085272ccac9987536ae12bc4e0544bb4522732dabc9cb28a2589c4e483f736ae512c4e186872f925db4d6799ad2db6405ae59d451139a0334e5955fda8a227340669bd739670f749df5451ab2a51440669570a8a351444e09b572896271ce59997b13861aacafe89cd084e6504e0798a9346a097c8765451939a7074afe5cb3939a68a4afe904d3966512c7ec95fd36ae27044e380cd28a2545c90b90a4a8a357f4a2889cd1fb2109ce075cb3abfa0d44a915c0fabfa2724e2b897f1382271cdab89cd019a512c4e183dd328265ac4df91110f7252f4e078957129a602c4e389c3396627042bb87b9285e66b44bf89cb2f921a1c9f288ef290e17f4aad96e7358223047678fb711863cc495d9bb52135703ecd689c7138615dc3dc89cd381e521cc0d9a8d1d9e617cdbc8f4b13963edc3e99ac0a97b26fc2bb9a67115652f2a28c9cd383a57f6066957113826d5ca2595fd13861ec44e78715139a26b4a2886070c0a22e4dd5940b13965bdcafe944b1386273c4e097dd137e3df44e65b83b7066b327bec3dd249957f64e695fd08265bdcafe89cd288e0684a2589c31fb26d5c4e78715138e03341ee92e5094a5c8cd6793f12e62577488889bf1f761ee42bb9207290e62e4993981b2a9e22ac45f88b91efa3d4ca808f8300fa4c6c8d090a92bcd57f606689cd2bfa41ac1ee99b104f209a4bae960903e659dc01980fb01e55b6e7dc95a2aaf3272c4779578a0d70f7492655fd939e272c4bd89c10d0e317cdab89cd019a512cafe906b1396273c4e096db28962f945e8905513864a04df6934b16ba691ccd3938d33a64e5c7d589c7137e15dcdab87b912f61a1cbe48db31b8a1c5467c9263139a3f64a239791285e437ca2589c7138626fc4e09b570f723f64bc889cd0342068c4e589cf2f92033491695ff384a6234b0695dd03b66bea86fcd3521be7094c46970d390a26fc4e397911396273cb6d89c30aee1ee44bd86872f921c54e12988d11b65c34d57981b1f6e1f5474098031d9e47a49548f95261972161ee8ce5390a606c7f48c3330de352c4989a4333166a2cc2594f7332a354c9ab88ef35824584acd9386a6af26fc4e388db139e272cbe487b9384a6234bac90991d0260944d2898d26ad41aeac984b120d6270c4df87b913965f244e3922d067e5284e12988d1f36568cbc88f0f2ab63c94d609a6731723edcd7190eca0d741acab855fda896270c4e089c7137e6d5c3dc89cf139625ec34389cd019a27241ec90d9384a) (ReplayFast.packedGroup 6 0x84c0ef81d135296b669f2884b30a161968d784ff254a61944e55533ae1654ca75dd45131b1714685c9c50b52b0924d4a4eb59d6a3aead87c0bf361d412682489c317ca4a04d6c4eb99d723afc10e5b5db6ba39d4a8389c7248e724cc6c8a752c4e2724bfb897925456d764e589cd13261474a8389c707ee12fc2099b5d05ca11acb058e7736d139d6a8389c713260fdc172851d139a12fcdb48e752a0e271cc6c80cd354a6364ab889ad28a209e44c99507138e2734b138d35183e5d6c4df8991134a22fcdb4923d1162586cb5f84bf1dfa033462f8b5d19f6724c6a58dc50a3a39dca2390171b66449c809900d19ca30cc5f2873f29fa499caca968f3316312c9d08bd1225e5fd4d2396c1250e446c9d791cd2cc96a961ee9aa49ceb272c2099b5d08d639dcb055571939a541c4e383f731b21474a8d8353069e55c473a94612ad23a94deb5571aae2636273bd103082639dcab4575b939a5d6c28e89932a0e271c17299ab07ee12fcdb491a32e16705c235960b1cee44aa8dad1af12fe46d2badc51d1326541c4e382e53356273425f9b5d23465c2a923d247139966ae1a999aaa48f14744c99507138e600c9239b5d2ad212fc17283f736d2582c8958e779d4a39dc80b57db817e5f6a903c0cd13920f6486c596f9f66553ccb759cba99e672a75dcebb04253bde08e83e501e555fe0e8957eb1670764c595507b1b25db4a838ef7392629d441a92072eb66ca48705207a40e4382badc9cd097e6364a2882790a3a46bc49e89792eb6272cdeb9247258a068ca23843d087e59e4aee94cf2971438677b88352a0e43844e19595138250c44e698d9019a09e4e498991131a1474b9189cb12f25d6445f89a5115222c445d973113863f647be89bf393a1ee42bb97910e9e62bca17901d28a6403ab98dbaf2ee24424ac981d9096212ac24f97312f9225e4c6c83dd106a033413c89930a3a0fec9f8828f053e405c7dc9677006603ec08197db2b125b7cb2a90272b16677c18887d30716427cb92983aae6326fce4e9c25315e5cc42bb874f29163e6c86994330d063deab98d51713867274d3398af0e9e5b5480e94531f6d5c8e4e698d907ba270c066945104f2658420996f7094a5c8c7ec81a30342511c7be973130fe6b3cb9d94cf2abe26fc03e96cd242e5bbc93483811fca3b0c77f52079dee20d4a8390e1138656544e089cd3926636453a86ab36de26b44e5975b2dee3df425297313499541ec0195072dee6364bb689cd288e3f64a83893f129643844e1943131b2033479f83dd1efa1294b9183d12e6226fcaee9111240e1ee47dd94bd290e606aa83c9cd31b2541c4df8f7d31b25db4c6c8279019a43844e189cd375e541c4df89cb11de56544e097c9128e600c77b9c9314ea0f749a899b12b2643b425e84ab26ca5ca4a4594871f7215d49a096092cb2513c3629456a6cb63644df83dd3362033413c9365342e1814b0491092cee00cc07d92eea6cb63644df93f106a6270cc0190ed07ba66c413c80cd375e0fec4a58a7526ca3a3c869923d0ade59dc89f9017299e5824b08997b27ee3edc8cb92549d1f63641ee80cd04f214747f2874f1d1e4a64ae09b7f2dba533cb08907f24de4d62a83c9cb11de43844e1959513825f2449f894b128e600ca188ef7139a63640668279392626444c68a750f7215dc1ee957111b6553ca8380cd2ae2272c4e18fd91efa4a54e1294bd315a1d3cb9488c1203a3cc481f5507a1da434c3a7950727ca6f64dc0550791b6270c2bb87ff0d5a2304a179507211943864e684c103363bdcc6c94850852438477b89cd0982066c89689cb1b66521421498031dfa564cc6c94512e7230cc4c98e93183e56545e89055276250c469a80cd04f2724c6a58dc513225db4e19975918be5d94c8d943b117e269445889bf16ba485c8249b4133a657a42559b252cee7004cf0923d036a06bc9ae9af72d422f9c5fc96bf0e7e691c9718c4b33465b04bea50e1ac1270ccbb65431ab2a63641ec833f139a0334a1889bf1f5a022477b8279392643844e1819b09825834ab894a7347a70cc4e597592c12646c45f96772b7e00ccd4c935ca1c32704c6c89cd1dee43847ed9265286226fc2e0874f0f720f6404480cd2c1a605cab895dd106a564c25884a513965f24a4398252d3e4784dd485e7128e568ca198683324960964e695dd31b2033413c95c136fe5c2cb048efd2f8e3e12870d8d9286226fc2bb87b907b20cfc0668fad011209e4e49929521c253b4ab89825384a20d42fe975b34e649fa77bd8d9019a514413c8c1f139202241ec833f286226fc5ae8fad1dee596ce1689c317ca65f43dc8577332256544e08bd12502691c94290612fea1d54619968eb85b5654c6c945104f203344e689c9286226fc0cd93f92e7230cc7498ef72cb60f6419f8b5d0112307c4c8898d13822f448249489385a6364a288c1f139a5ce4619851d14ea264c4e4943116ba2f448249489138209e406689bf03364fe477b965b07b20cfc7d680890aee6644c2597f518be1aac8308fdb0b826eccd8f89cb2f924de4a34976ca6f30f64066948717a251440448279183e2d24c95937932e266d4477943310925db2e16cbe7348e70b462f95bb16ba2f44d2389c113920cfc1ec8089183e668c9e18bf917f64df47ea96bd1692071c8509b852602272c27e84f913b2))) (q (ReplayFast.packedGroup 6 0x4d6c289904131b20d4487484eb03ba671c0668fd932f65d4cc8e89c1052e69b48bd50419ece6a3482089c10de24cfc7f294d52bba4d42844db251386637cdea81dd2f3e42241a894d7084e48942139293139642241a891b1110e220cbcf98d903ba6f54c6f9b251386535c8428f211e3a26fc2bb929d209a3c844df88dd1396270c2ff97c72ff23ca40c7892f12626cc4dbd504da09a69547ec89c11ece1a0c7b594bb278a3b3cabc97ed23966ae4345972727ca255caa7958ca36363640ee9b2513865e7cdea98df29ae4b94c6c979f137e237428991b107ba6c944e1908537de15dcdea8279019a516cbcf89bf0b8e3f6c28991b1210a6c944e1857737aa3d24c6c81dd04f26b14e2489c132f61bc499f9081084e544c7f29975259e080480c5ac5b1b203347ed9ac52f3e26fc2e183dd364a270c2bb9bd51e92077413c9859312264acae09af922fa5d544e0947332f652ec345996ea8b74a54ddf88ab28b6413498a89c11fb270343789034a5270d4497298d8a10b5e7c4df88dd364a270c2bb98df37aa3d24c6c945103ba09e40669085252616f47db8fc70faa40b40ee9c57212140b628991b107ba6164a76932322ce68ec816821d22723ab47da83c7025a22ac90a529383ba4a4ce2b9090a527637c84298d92f3e26fc46e851323620f74949979f137e2374d9289c331be6f54c6c81dd084e5d449129bef2676659ca595293b64a270c2bb9bd5252a4a4c7a4945103ba09e40669573137e195cc119966aae73edc7e387d530b253b49919167025a68ec10e8fb522723ab4ab98385259d535e4df88dd0aee27142e384272676535c8e894b338ae4412bfcc9bf11ba272c4e18577245a5fe47b697d12ca61f4c7ba5b7bb51a3b3c8209b7aa113109c84489c513960d44b149c5731b24d6cbcf89bf11ba6c944e1857704f203341ee92e528e642943c29bbf28c61cb4871887d10ee6234cb88fb92892703477e8eef35394296c6c80cd06a269b487484eb03ba671c8529271256d4226bcf89bf11ba272cc6c9b25138615dcc6f9bd503ba520c3c38427209a69540d081a31fb227048449519253a5a348829c57273a659ea5e976cb64b0d44c6c9739138a09e406681dd2f160a74146819b25ca6c94c6c80cd06a269b4cb3827903ba5e2c146819b30d21294d5f9536b64b6c944e558df9e92637c1a898d9019a3f0478c9739138a09e40ee978b053a0a340cd9b2530e6272ac6fc35131b2514413c80cd139213cc1ec98de9e335db4c6c4fc1b1b2270c7e0997b13823d24bcf89bf1e323c6c88b97a304f20334d4b5117af3e26fc4e1856b37aa3f04c6c8fd9209a1e2490a80cd32f6270488b97e9138d3f06bcf89bf138615ac7e09bd52b2a270437a9445267e6a347f284272256109c0d081a321126364a2881dd04f20334862850f29aa5a2caee99cb00fa3ae47da5bd5b1b2077413c80cd2f3e26fc90b9bd52f16270a7a4d8d9019a5e7c4df8f491e323c6c8d689c70ada445ce2e9c1d03366f544e15c1db83a3d24bcf89bf235a271c2b68f1b1e326364e2e919f0336571c4e15c5db1b209e4066979f137e41349fc9c5ca35b67b4c6c55c78c1e17948269a551fb2571a7a4cf49383b602c4e54f499e92270ce0e835113926364b9c89c504f203340ee978b053a0a340cd92e5364b0f749089a6d364a46b4e2199c6b64b6c94bf74f499e9227040c784af2b253d261a88f492f3e26fcc6c80cd37aa44348f09c1d13921e64213997b03ba4244876990b1f6e406c4d694b50e5e6facda14f4986a20774882910d138a5bf4c8551e1a3c267b4c6c51e19e4244343cc979f137e1794c6c80cd28a26f54213997b03ba271c2bb91171d16185430e861923c263641ee979f137e179421381dd019a3d241a490f937de3a6cb5b89c49e9363640ee979f13920d44972929d116a3d228f0d1e12ffe5eb4a25965f1d9e06840d190cf211642e433e97771fce3e4c7c4930ca21b636482681a1034642249089a552f3e26fc0669bd5084e65ece0e90ed221a143c4e4897938ae642c76a89c9118e26fc2f394992eea3e3caa8861533393b56a848ed522ba271c2bb9080b7ab485c3da90a4b2175db4c6c50eda1da0d44bcf89bf0c926364c8599ed138d43b6c6c80cd2f3e26fc87699ed31b143b688b89c6b21726fcb0a85e725c95e7eca098d8b2f73f64355904caa2f545ccbd8fd9209948b6d46912aafdf27648c797eeb62b273cdae9b14a55b4ab44e7540fae8217fc135535fa8a2271413c98cb011246040d081d91cb6397c06683d92ee24d7cb9c940f137e270c90b922d2e165e7cc8590b913821aacb2990ed37aa270c35587790f3258549e98f28b7ab6f54e2090192c0e5b7a9e9d4ed27a64952ca8c135231d632e0d081d931965dc2e00db413801632ec659951138e03340d093ed03b2397c72d970b1392273c7de827927f209c49a8965324765bdcd4689c30d5615dc76c9305217255e4bc69341251e04244e297672bed4d064e489cf12f24d04bb652adb6ba4ab29a0c9c7138615dc355934111b660cc8648f28b2a3068425f9950aba3273c4bc95d12dfd5d9e4e7872736ba20d44d69850b197273c4e489bf319625e413c976703b2273c39389c5052a059490f5767a6be2714dae92a5135a5db29f6c9c1095e4fb2758ceb11d5a5d9ad4ad45104f202240a684ff3012) (q (ReplayFast.packedGroup 6 0x46bcbd2932f1d060decdad532d867e0f641fd89cf2ed6147443d932d2aaa517497d9a00ac7f273c4e4963f12f221d4bb55895b12a272c4df809f07f656642f9860734ae3d0445c88bd11565d04ca089cf21c64f941ee9643223e71344df511f939258fc4bc87d3223e4cb428e82e7337e5554d3c5895937e0fecacc9741312a39fca0f5895a8a20f74ba089bf07f6181cd2b9895139e438ccb0935b0be6713404f88b911566aa473695ef0a363ebc16e91571e0e4decb1f83a707423b74a869174b553273c8718fbf137e077c8b39aa9235e13dc75589bf0106045ca66994d075e5c6489f98d52b1258fc89c82a72a1a39c4a2e95b924fa4b9c77892429d573ed428d9554a457438c4e75aa9a2ce26fcd5491b71f6a41fc7d8913f1ce25622a76d74107b2022413c94ec9faf09e47eb51b783a646da947cf7d251d578eba085e704f2578ad2bda571e92273cdae89c507ba147445c88bf2e8248ac4df95990c0a181c2f996431d565bdc4e49183284a0b3c16182c91396459c9f2940928064bb4b33919927455096b7b89c92e820f7491589bf34ae3d244e79b5d138a56642f996430c0e181445c88bf284a48ac4df9a571e92273cdae9952a84b62149f2942525454e8e9d18fb0a5db590c4e28fb536b6057c8cc81a332d24bb407d80f925955bde91589bf34ae3d244e79b5d138a56643038605117222fc811827913966584755974107ba48ac4df9a571e92273cdae89c52b3217ccb2196f70a3a69449109b0534d6047408d84f705966fdcd3b8fb49d575d041ee922b137e695c7a489cf36ba2714acc85f32c86181c30296f7117222fc4558089010627cc4e49023360a3aacc42522badee695c7a489cf36ba27141ee88b9117e5d042ff85f90bfa179ca2882792456449c14b81a3034257942ff974134ae3d244e79b5d138a09e489381a1034648ac14b81d128da51442f396f707ba3f4484b9c151e3e3ba4dfb918f258957964e4902313961294cb095e500fa3ec416292e708e65a62af2c9cb03a257949119268ad3311c4b4c96c4adef695c7a489cf36ba271428e88b9117e5d04c0192a3235e5bdc4bc94093176272421584292b7e10ac4e489c507ba5d04acc91830be65c2c97681a3006665a408b80f901f64b2c0af963b1dc20c42adfc9bf2b7e3ec48cc906704f2543ca0755bfae82179cadf56f78826272ad2bda57117222fca288f4925566144c0189cb2dee068cc595a57917222fcd2b921113963d2495292ab235e5c8c45f8f49139e22e4952897712e64aac9089a572b2a2704c0189cb094a270c45e88bf11666d8c9629a8d27ae271c7e989cb2dee0f749264fd3937e15dc7e987b9303650bc7a98f512a4216eca80931cae472714b91827920dd590e08c9642ae474f5c4e3851b2e4541bec019b04a42322e445f8f4930a1695e45c88bf0336695c4e59851242217fcca089beb4af695c25289cf20de4aaa9e5d3cb2ef9608e1fd9552b60b17fc4df85f32e820f74d289b5993966d64d829822ad4b26fc4e3857711b65a949938f871e6d3c1e7838f052b9972c64e384bf396158de28d9636aaab077c39397c0a7d703cc32892f09d5746bc75554b984f2110422182c5299e52e47d859d983a227140ec89c90112066c13c83e733b2533c8bf93eb32d256fc01989bf247a55542f380f30ca2586ac32d8652fad4b96c6c883506aa4b92d5ddabb26fa63644e6976d1e92273c4d6977925025e2c8dd528193864a04aca89c0aef3636472f9778b57727340c7819b3576270abc5d8d917f20324cb481af22115d2eba589cea6fb4df44e192812b2a2702997d7a51dba4cba8fad3e523e96e3e4b889cea6fb4df44e658b384f22724c599b8ea9632374a58537da6fa5e2c4e48fd521426364044819b07ce6d9c92899b9138a48ecbb683e7011209e4c22917f27d656fc0199677137e179c079923d2aaa658a928d78b139263641f392512c495e2ec6c978b361a0d549725b0d819a5ce44e28f49361a600ca42578baf163d24cf6578b9e92273acf6d9ed17f220d413c819b019a5ce4b43978b138a6c540d8980326a1608e25290b6b3976d74ce559ed83be20d40e889c536ba6144d8f89cab0171c9cdae92a4b397436c9524f8d87ea3e32c59c08931656c364e79b5d25566c54d865845a2fe6114ce55a3b9fb21aac133551d883a5472bbcce591cc25de2c2dd85b2d893d264e698d928a2077413c80cd1e9268ecc6c980b33da271ad1dc9c9069213cc1ec9a3b0112697cc1195fb1d3a572ac05d80b31b20334bcf89bf2082444446d95f6a083272c82098df2f3e6364dea9b25138642241a8945103ba109c94e968d220a715c7d68fe92b36371428784e309d634d4ce391611a9636cc60f8b5d343a4ec4cbe9b4117ca3d245a4905b019a4b94cf6996b34da33e41fc97ff24e227045e8912f347265ec9409abd26ea6bdcb6094ad275e4eccc4789c325022764d1c9451240226fc2bb8be504f2307c5ae9a8526ee317c61a8c33377e17fca21828b2f861d4499f92c8b11f3b2c6a99a63311e4ea49048dd729ca41149e48ce532bd4cfe37c933e9f5b26fc06683dd25ca3eb4a5e5041884e272cc6c9b2537aa41044e2951713827124d2a818f13861a340ee8351253a5e7c4df8577220a1c9ca83947f2672549c7b79bad25514106c6c979f137e6c944e1857737aa) (ReplayFast.packedGroup 6 0x5bf2a5acf4929696dbe7a49b6eb6ef3d24dbb57299e925ca28bbcf4922ee273a89dcf492275408e7a49022b4e73d24d3958bb9e9262eabe4cf492f915d367a4974cae373d24b8d57599e925d62ba5cf492e9558ce7a49632a9833d24a605b759e926dd290ccf4924316e867a49ba0a1b73d2486d522b9e9248aaa14cf4928516f9e7a49be69d773d2475d50bd9e9242f2ceccf4933b152167a49484a1333d2484c5b8f9e926e3ae31cf4938c55c067a49700a55f3d2495752ab9e924aaa99bcf49266d3e467a48a83139d713e7a49c4ea5473d2495151a99e9246a2cb2cf4932c969164e38cfb19ca69127fccff9138d68aed158f91139145c60a6917122bd4fae1ee803327d539ee7338e7b229556860e895a11399446e88d980d38b1668e04483e701e55fd6bfa9abb3345404e0b398d9138e146c8099cb2a297452c4e3539d80fa031c978528b9382063c9455b0f84f26c3ab70d6e111ba4e72d2fda5f352a273a9b0c0c51cc24d82d2fc27928a2697aa32d46513795b16b6289bca1ab0cfc86a56b58d565ad2a99d533139952e6a2894b8a3eb6d748fa89ceb2df6234cb7551daa3a2732bedc2792fb544d689a89bca5bb09e496e56f18a225bc2b6fc2792dbd59e61a79678ac1f0764b07566b83b659aad2dda5b1d95526e3dc949b27f1444688888b107915776aee9770a8a35144c6c5971a8a26362a06c9cf0e5e5032972d2e5139d602ec0589ceb5b36b644e75993b326273ace5d9cb139d6d76dae89cea73b4e744e75a4bb496273ab7ed6fd139d52d6a5a89ceb17762ec4e757c9af92273ab8dd71b139d58ceb1989cea98353044e75219a432273a86dd0db139d50a642489ceb7cf23bc4e74ebb9096273acecc72b139d521639789cea13320d44e75c6391e2273a99bc9a9139d46a639689ceb6976d2c7328e692351506e4df89c50b76506c99b5a65938627143469a649e53270c4df87b51e513bd64df87b5315d452e832914ab2833f94b765b59938626fc2bb87b9384a434c347988caf735ee4dac567f84d659fc0d0917eb63f56544e05a29b4525ce44e25a299e9268a40cd9b1f36ba6504bb881df1dea6d744bc9c6321313bd64e4833f03be03344e48ef53006521277acef5235e6762ca0da293282066cd8f9b5d1d7656544e08727135a5d9cc288279139203341aa88b51092212c1ec808937ce50a4c9599711e1a44c4be498651fca6d44b0c8eb5098209549185941937e6c7cca089bf2eca03041fd97672aa62722d8fdb1f1395695ed2b81df2c7e2714bfe8f7d0e4e5d5a7bed7fd34ae077cbb881a303423df427f9b832e5a26fcc22945104f2695c0ef97712c7e27147a489cf0e52553c7df95dd00fa5864bfe84131e821294af14f7db4ae077cbb8963f138a3d244e787291efa26fcaa78fbf2bba5d0413c826b242e56c44e181a31fb25ff445c88bd117e22ac45995951382511c9b08fdb1f0246bcb1f89c534ae3d244e787291efa26fcaa7945104f2077cbb88fbf2bba01f4b0c81a303425ff420994ab1e821294af14f81ae9a3e047c18f4f227242dcbc89c5f2a3142de85b94932c5942de9eb90eaabc7578c85b4f7db4ae077c7be97709e8358fc4e28f4934ae077cbb88f41117222fc9f8963f138a3d24d2b81df2ee206840d1974104f209acbfe996128a23d0445c88bf07b2022483384ff301249a4de3844327e60dd4d398efb0bfa17c44df909724e2651a9f8c9c934e617f47be89beaffb5ff4d1456edadda270abfec3dd13965ff4d2b963f138a1c54044872703be5dc4a238f4904f26d747a088b9117e4fc44df85fd2bc64f948fa9a733062601c8d78e831d6e60d2bfed63f138a695c39381df2ee2511c7a489cb1e8222e445f89c934e64fc42fe89beac7f695c7a081df2e8256544e0963f0bfe17f42f397fd04f23d244e1977104d6273cd1d946d0346485c14b935b288e69b47eb8fbf05c63ecc7b18f591eba429c4e59ab32c7e17fcd2b81df2ee25d041ee93beb567271c80e96ef0dea6a34b85851b2cf26acc235945d25866314ab098fd31766b4a853d7412c7e17fcd2b81df26b63f5c1719771288e068c93e91e6ac7f26fcca089bf2c7e429c4e1563f937e56642f9963f29b25d041ee958907f639e2b1fc3dd137e5664d2b89cf0e4e077cb1f851b2f8158fe4df963f13964e7caca89c12e8222f445c9a5703be566430385f30eea1e0cc4a9451139e438c76d89c92bde459ccb088ab1f6a41fc7e194cd2bfa56244458281007646944e487df0f9e540c4a19138a34b54248d29331200212c47f191b52e6e51748ba846d1dd6490a76dd5ef0826695cacc945122ce658430389cf21c63efc2f981df2e823b6c04484ff23063ed483f9323236e3ec4a6683b1076e0a040d1950d37ee4b529cfd63f139639b4c4a9a57137e5664cb089cf0c0e438c45e88b32e824e7c20995ef1f5e271c3f182dd2c9a6e6ca24923d35aa13dcb0983fb22416b564df959905ba58fc4e5841335aa27ccd825ad5b12a26fcacc860734ae273c871963f13964e7c4e387e31cda3ebcaf7841328a265840ef88bd11665d04b269b9b289248f4d6a8509074e51e2d6ac9bf35aa584c1f99120ac7f26fcacc9a57312a3d0430389cf27ca438c396872728a217cc0ef88b9117a22ac04f963f07b20cfc04494ed265a273c9f289790fa65a0cbb5532da65a)))) (q (q (ReplayFast.packedGroup 6 0x4efc89d541db1b242f44e2941d137e4a3c4e6541d939a42f44e2941d046608d48d489c720ca0b9425f83f725655246c6c94912606270c4e68fc72a126f6c76f97212d160c44019970aa3536364e2791a92b662724a429beb0bfe0f7498189c30aee236c85e89c5283a08cc80989cb0a3656544e086ab04f21ed44e680cd0eee4a3ca488e8b2d8a3f1cb7695091fca6f6cae48edf2e4253cab62d6c531b15076c6c9c4f217a2714ad989c92132146c4e69303138656544e086ab04f21ed42ff91a9290a077ca0e8fe532ca623446d857707ba6f04df5901d2dde45149668931267a3f3c0af80cd251e0964a4895932dda127c2558fc7052e616acb2d965217a27148a39303183e56544e08bd12b6634d44e3941d139a057c25f94f9186a4154e01948917ca5fd4d2396d716b953e6a7c8dc531b242f44e2941d138e273425f82e502be09e42ff81df2466352c46c9b3b20e20fdc9ad9b6925623fec9ae80cd04b2020c9f59532a46756cc4e4930317ca42f49199965183e3facc3c89c5228e30d4aca89c117a24154e019489353e4e5c67295f51a6a691488d90131b6650740b289c7139a12fc0af89c30d563f9492c89cb1aa648acc6c89c71f720f7480b9c20a45748ac7df8e6526b66362732cfb11cca6684cbc9386a187270c3da86ab203a430c36086c52af24d52732c9c71cca452aa0ed0bd138a146c4e6930303be270c967809d3782271ca0e98032ad150764e389cd097e0b940ef90bd2026272c4e295b31392146ca0e97012b2a2704e0b84631f7248ac3e99649090a60148a5c047229556cead998d9217a659498189c32b2a270413c81df25ea3ac44e28233280a56dc7338e6f01124604b0c91af260e404c4e595a936423f141f39189139a4b3c7ed809d3782271ca1a98d9139a4c0c4e187b50bfe404c4e58fbf37ce3ec40d18033252e636476397a3026e5054ac884b1098a4b4a94bd297247a5184cb45435a4563ee4e0b5b3ba606270c3da85ff139a23641c29b3b286956dec6c9965217a271497a823304f2077c75895b731b2659485e89c526064bd47338e6f0112270c13c918103be3ac498391a9290a3f6cddf89c71d4e00ec019809d1f623efc9159355115e46aaadbc51b259d4c1e85e81df260e42f414a89c4a5eb63641f3827925ea56dcd2e8ea720fe636497a89cd07ce56dcd2e9303138609e475394b7097e17fc73d92f5217a5a5c4e24e7b9dea39ec7da4ea7b1b25784cd155b7b1b24bd44e684bf32ca42f44e293032b2a2704adb81df13861aac13c80371d4e00ec1f3808923121ed42ff90131396459c7368fc705920c9416d96171ff646148bc8fef096212ac8b99509257e56a41188f8ca2cf42f47da969713893a9ec6c83e7011227148c48ea71f6a459c74b94cd01266c8483883b106ce0a4415392e8ab6f6364019803700764c0c4e1959513821aace2782790bfe42f48d494852026272c4e6988d11b665bca1491452b6e460ca4291a9311a713c98189c32b2a2704355996f2852451480989cb37ce50cc2ff88db0f6a15dca1790bd138a699c77a8f292a123e6449895c92fc66e3c95396f1237d4bd6c6c9303138656544e086ab389e09e43da85ff217a27148d4948503be404c4e589cd138e623446d8577285e4bd401d8037006665bca149be728664514adb9183377e699c77a944b1fb65bb4a848f9912623f94ae497e3371e4a9cb78941d067e591297ad8d92606270c4e3857711b60f9c04485ff2b2a270485e89c5235252144e692f539363efcb6f90772a226c1a97ad8d92606270c4e3857711b652148d4988d07ce0224aca89c10d5609e43da85ff139a492497892f534ce3bd4a5b8fc705925bb41888fe5365a0ccc7719234a307636404490bd138a077c8c1913502ca03fc90f55b7b1b2271430e935f23063a2a809d59531b2404cadb930313862704e278f03138a4264c0591af37865bf413c89cd082652fcc6c83dd2f71404ec6c9303138627048099c4f1e062714adb9099301646bcde196fd04f2273420994bf39623bd425283dd301e39a4b625cb1b1b2713c4e695b72132271c9818f03138a0fdce589015082612fc96282e5301646bccb8827922063bf412f81a322e23a6481590c52416017ab62d4b72d893c0ec6c9c4f139a56dc84c81d12606270c4e086ab04f2129420994bf27ae0f74de192c51e066a34b7e980b349a46bcbdc54bfab6e5d9c4e281d12b6e4f5cbb398d907ba273425284132606270c4e086ab258a3c0ec6c89cd094a62ec4e3930313862714de09a8d097a466c4e2851b1e0652fce3658bbb1b24c9627d9324a0276364d2b89ccab6f56dcc6c5303b1b24c0c4e289cd3452404a981d8d9139a4c0cc5d981313954c0ed1489c6b1776364bb389c93176589c4e358bbb1b268a44e652a3b1b2713cb458edf30066dbc95191af31764c0c7728ed708c539a67368e6913960b2cc425a2bb1b2713cacc56e9add25b04d1551839f7e460c7d856d7938a0744b6b9953020a6d2a7a4cf4928194b967a492e4a55b3d2495657679e925d9ac05cf4930156b667a49ad8b3273d24cc951f59e9247d29afcf4926bd632e7a498caaba33d24ae859cb9e92672adaecf4936b955e67a49579139d5b867a496e0a70f3d249c356659e925992953cf49254d61467a49850b7d73d24df589ceb4973d24d2556fd9e92) (q (ReplayFast.packedGroup 6 0x6c3ca1480bf09fe272c73192dd2bee270c1f38089235e4c0c13c89c51fc2077cba58eb123ea5d34c409803264649bcdb090c49fc3636473189cd361e4b74e279619139213fc4e595f7138613f427c83e7011246bc05f930304f22714dae92af30066dd49a898811fc16c3e4e489cd03466c3cb0694ceb61f713cd8789cca70f354c9c35619b1b2398cb0c9823139a02fc970980308265c2ccbb89caa5c363644e68e6325c26364e2789cd017e6ac4bb18fb92f295d8ec6c9c4f18be514473197631866307c4e6960f139657dcaca8bd120aa700ca44984b017e6ac49388db31b8a564c255979531b2713c62f94511cc65d8c6198c1f139a57dc5f28feb2166674c9c793972e8e2f447338e6b339a608c05f955704f26aec4e281a332da00ccb3b92e52852442467c810701f66dd41478b5f33466784b478d3531065b04ccd9a5b22365ba49d7966534c64f2c6a99caf1a965c6c5a45593b1b2713c4e680bf3562564c0d19794ac2307640d09610a5c327040c792dcac1f636473189cd029a11ccb0792e1094a113ca5c81a32b254b867318473029a4b82cbbc1a325c95866c6c945104f2076cb0c5823b1b202fcc11561980fa5862731ce6313995e56c6c80bf07f6405cbca5325b1b20fb49924e63b1b20f747319977249a66c4a67524db1b2713c9269770b61f6c3cc6c52e5b1b25c049818279138a6d7495792e52eb157dec6c80bf03360a6c8845b0fac1a6c3a945d8d904f24a2a77ec1f12e95398e73198d9034602fcb3b80fd01f63bf4e2795f69dfb636405f9108b4e75c0498189c534e63c4cce54e63b1b2398c77e89c7138a396472e8ebb034602fc981827936ba3a1491e804d1ce2270cdd7951f2e0261449579803245a44acd3298d92e024c0c13c976d07ba22ec45488b101e65624a8a902723f1547ec6c8e851ce2068ca8f83dd1cd25f6c7da4e85acee636277ed99f31b1718e98189c536ba5c04ae89c63255d6ac6c6c827903b206841334ebbb1b2077c85e95dc9cc7636405f9822a1b7436cc285823b1b2608c4e44e5fb1b2397c73181d92bb950a6c6c80bf053e4422972c1df2e954c0e98192e51391407ebb698d8a6072734c6c80cd26060d5480f5303b1b24c0c4e394291d7622e445a88ad2b2a2704d1489c3291663644e39a29138602240668279138a6ac44df9c9d29363f6cb0a98b924ca4facd468efd1d094c0eb1398d8b2ef65dcc6c5c4fb1b22734e2793031386404c4e5941d2bc244ecde089c536ba1ec4bb39b7704f261444e483551d7650a4044943d32e23ee430387ff32423bd43c780bf2cd600ec3108ef725e64bc4b85811920fe046c1f590a12ab20b741fd85150a0e61f49379bf71d5d65c6c6c901313965074e279bc1138a6d74c288ebb2606270ca14943d32e209e43d895e1139a47d4d6c9ba1235e5ad4968868f138242e499c8f47203a4f6492b92dab78365c4a0e901313964c0c4e19c4f37826d74bb3985113923aeca14943d2f3a636480989cb283a713cde09b5d30a23aec98189c3285250f41aa9b772ece272413c87b12276578430387ff32423bd43c780bf00761884979851b374d5e76d6c979d37416f06c6c913b2bc2507480989cb2606270ce2789cd37823ee430386b70ffe648413c803b1dea0a54de289c921326dbc1ee985130061474d8f9249010601f4af791972d5e49dc7da811b24b6463c11b9b191cc60afcd4e5b1fabc24c0c4e19881363d6f16de0930313865784de298812b2a2702de2d8d901126f04303930313861adc77a95e10ffe648401d827907b2492277ad8d92606270c35b86072bc21ffcc90803b04f226fc77a88db0c326f14787808907b24bc2787d8d92bc226fc46d930313865074e279bc50d6e181c3ff99211dea18647858f0f313e1ed401d82790aea3c3489d90131396272484c83dd30a256549ce96c50a3a2704a488fe521856f06c6c95e1283a404c4e593031386713cde09c4d13924264b9498510a3a692c1ee8f4931b24a3c4e64f49937e3bd47a482792c9e4c0c4e195e1137e15dc46d87b51f7644ec3559bc52d8a3f1cca09490ac9f56544e05a4ba83a404c4e589c936de5c0484c93031386231c2d395953496593c7c789c1120223f4a8486ab0f324aeae26d8d937824c0c89d95e1283a404c4e589c3389a26fcddf8ef50f6a236c1ec8f45287e56544e086ab378a425ca5b865d1f8e3ca47db96ed351a52d47f29ba10a364a8aa1fd303138626fca0e9c4f287e56544e05c4db89a6362de0d8d934ae273289dd97131b2507480989cb2606270ce27913b21323aeca1489c9287a0224de089c536ba1ec413c988d0c0e58ccdba92d10d1e5f5ce28588db1b25784a0e9bc12026272c89d94292606270c75d943d138a1ec484c89c9389e1e3c066959513825f24dd0988d324200ec8b25bc1a606270cde098d934ae2732de0dbc10f6a58dc4df5bc1b1b244ec98189c32bc26f04119909913920224a148ebb287a713c4e6827903a23ac4b0c91af0a3608bc967829504b2727495689bf0ea2600c7c29350af3b6364dae97c925a25f5cbce513ba2766364d2b89cca277404c4e5941d389e6144dae89c50a3a44ec4df81d12f8144ee80989cb283a713cc289b5d138a1474af093031386236c2bb81d123795786c6c89c72c4e271ca0e90131396713c4e689c921325c04af098d907ba) (ReplayFast.packedGroup 6 0x636475d99191392713c0e880cd217a695c788909911824f7cbb881a31cbe405c1e84f119d766364e279599137e236c9df89c6b2332734e27960d2b6142f645a89cd217a646425f89c6b2333aecc6c9c4f2b3226fc85e9a8d03a209e43fe84c1097a6464788954f21b657b4c16928b31766d648cd9a75242e09acbc7917eb4eb3aec4df89c30aee0744d3a90d31fb63f94e3850dbb1b23aec3fe9c4f2b3226fc3ff90bd0982270c2bb8a7d1396436c28d94469e233aecc6c9c4f03a209e47889217019a09aa788cebb31b2713cacc89bf217a3c447ae8f611f093c4675d98d9217a13044e188bd389e5664d3a8fdb1e2264644df8577097a1ff43ff962713926a340e89023139660b494598bb29166d64869919b28b23d7c28e92aaaf1f3aecc6c945103a209e4c16978f317603948cd9268b2330f74c6c5627b1b23aece2781d104f22734b139217019a09aab13d62732325d04d9e5919a17a29f4c8c5627938e589cc6c59199d766364e27827932323aecc6c9c4f2b3226fc0449a8d03a209e42bb9a75315e699c7ed80cd1fea5dc472f93eb24ca3c7c13589c11fb2123424495dd062e5e0c9fe82c32a120b9cc9e9242b23364644e15b3d9d7663644e69c4f21de6cf47eb50bd9d766364e2790bd139a56643ff87fd258a272c86d957f137e270c2bb8a7d0a36511e75d98d9389e56640e88279019a5dc445288bd07ba56c41359447237a10a4b3c9217305245dc90a86152d8955fec6c8ebb217a713c4e687ff0ffa4b144e590db26be09e4abf97c522fd4b164e6982d08264b12ad8cebb31b207449ad95dcb0c727342529862a17b713c4e389cd277f3aecc6c81d1019a5dc41ee93bea1b76d7486d4ebb939a6364bb698d9138a3aec85e80cd03be56c44e196f9137e48fc6a585c734ae708ce4e923d36d13aeec6c96f9137e48fc6a58ebb253e396c4e589c50b8e033413c949b26066d74a60920731b248fc6a596f9137e03344e282792936171c90c954b34ae5db290cd8d9247e352cb7c89bf019a271413c949b24323f94a608ebb1cb6272ccb085c726066d74a8d98d934ae4a52a8dd51b3522271ca5991d10aee104c4e19695033613047498ec52929481e4e4920701120f64b139a5f34ae5e6487b9465138e4544a589a9aa53f636446c88dd253d3aeec6c8ebb34ae5db275dd23f1a965be44df94471cb6272c75d88dd22593aeec6c923f148e396c4e58353067e352cb7c89bf019a271413c949b069e3aec90c8fe5345249f4a6089c90b8e6d74a0d954b2dc2271c25f92aea25b271c25f912cb4536364b7c89bf019a271413c949b247e352c1a9834f1d760cfc4e488d92f324a5272dd8d9247e352cb7c89bf019a271413c949b26066d7472d9a29069e0cfc1a98ebb1392614486c911134ae5e6494a5a29b1b2396c91f8d4b019a5be44e29a2903be42f491695b1277e270c4e3948334ae4362d14d8d92df248fc6a589c53452636472d80cd2df226fc91f8d4b366e407cc6c96f9137e271491f8d4b0b8e033413c949b2a96695ca91501fa52a695ca915a299392589c4e39a2931b2695ca915a29a906270cd14901ea52b6364b7c89bf019a271413c949b247e352ca6085c736ba506c94a96e138bd396e1ee98d8a47f6364bb698d9247e33e44e38e5b2df226fc06689c504f2526ca288c1f16ba68749d89c4f2b2a695cd148c5f1cbe27045e8912f138665f4e009049202e15dce129c9d315e699cd2c8dc51fb64d84b858fb11f7e522ca8c96d531b2396cb7c89bf247e271cd1489c52b2a2704e278e5f202e695c4e19c9d1fb64d84b859687019a09e4a4d9c251f623efca4592c534da62bc7f2868f29aa3ecccb785070a2a620401d83dd32a25622b6ad6d51fd20b8c67291e7376253dc4e58db3139234d481998ed332a566c8b09386ad0f636491f89c72df226fc06689c504f2526cdae9a8d2d0e492caca9a57345227044e19b590aee6992925d76d31b149f6c6c927d24966364a239017319647f44e55687b1b26a3491f89c72df226fc06689c504f2526c0ef90bd245a5a1c7ec89c32dde15dc3a3976d31b2695cb50523fb1b248fc06683dd277d48fec6c9627139248b425f923f2e0244b44e5522db1b227140ef90bd2ee1396e72d922d1cb63ee44e28e591cba3aec0d184bf247e5c0489689ca9f73636472d89c51cb2397475d81a31f72718cbb6522d938e12fc957c9c51cb2397475d81a3247e5c0489689caa47f4c0c4e29b5d247e4abae31d8d92df226fc06689c504f2526cdae959534ae68a44e089c30aee7094e3189cb082648b4dac9a65b4ca5a9272dd8d9138a397472d96f9137e033413c949b1392022486a9b11138e695cd1489c327d662bab7cd8d92eda5be44e3999f1e7e272accfd8d92df2271c4e6999f2c320764bca5619b1b25be44e389cd2c32713c05f827904d60a3c14f91af09f213f4ac78ff8a35f63644e696f9138e667cc659794adf32734b7c81a303425e52b7cc9cd2df263648d78e63139a02fc97298032c22636405f9c4f221258644e6979507ba59dc07d9a72adf3272c20996f8b4e7636413c8fb9006669cc77e80f2a35f6364b0c91af389e273405f930304f22714dae89c9011213e427e9b0f22120a3ca148f0b1e266764ce592af2e96600c9a89bf71dee00ccb0694cea8536364b0c9451139213f427c9c4f139a))) (q (ReplayFast.packedGroup 4 0x225c7c488911f263e5c87599932c924074c0198c8a273272472f8f9113965c043ea88a922715bbec6c8ebb389e09e472f95a1138668ac4df85771fb23fcc4e089cd03a242f4135921713923e4446d89cb2e02444c28d96ef30363d9ca228fe505ca12fc7db956708c624943ea9058a17b0334c6c501db1b23aece278e5f345626fc13c95a113861ebc379901caf933aecc6c9c4f04f2397cad09a2b1fe627047ec89cb138626fc4e697c90f7242f475d98d9389e397cd1589bf04f256844e187b9384a272c7f989c12f926d747ec857711b627347c89701266e5d042fe954f2ba26dd47df94330e923f5cb7690ef22254cde75d98d913965c04e278e5f345626fc13c95a11fe627047ec89c30f727094be49b5d0aee4cdc7c89c9d34ce1d443a5901d2dda57441ee87d5324259c479880cd2b1664aa85ec9c921de42f4e4e87511f0a0334c6c8ebb0a362734e2781d104f209ac7eb82210852535285ecebb31b2397c4e69c4f345626fcba0954f1f7e3f5a7f9cebb31b2713c4e681d1019a3fca7eccebb31b2713c13c81d11fb203341334e5f939a636472f90bd32322724d2b8f112132230446393df389e636475d81d104f2033413592172e72270cbb881a31fb256641fb935b2b62146c4e398b905c65854d4696792e160afc75996c49cbf) (q (ReplayFast.packedGroup 3 0x6a34c3157c99cbe22ec75d98d91cbe09e44e689cb2f924d7c0e890bd2e96068c7f990ef2c1a3ec27f9d8d91d76397c4e69c4f03a209e485e826b242e5684d158ff32f9227047ec89cb138626fc2bb88db1f222724b8091130a365bbcd46942f2dda3f94cf4964931b23aec4e58e5f1f222734e2781d104f242f41359217345626fc46d95a1138615dc4e4970122263f647f989c1285e5bb47f296ef351a146cc0194d52b615926b2489cd389e5174b3c95b0ac935924b25846305c656c2a17d8d91d76713c13c8e5f2b42270cd1589bf0aee3f647f989c1139a074485e826b242e272446d89cb2e02146ca1787d52272) (ReplayFast.packedGroup 2 0x18d92eda3aec4e39c4f277e273275dcebb31b2713ca288279139a47bc0e893d72cfe5f247eb807d24d21294992829707ba466a8f7d8d927ae5f2406480c523dd4f5ec6c80cd2f924f5c75d98d91cbe2734e2781d104f209ac90b95a113865f24a8e89c1347639747309a2b137e236cd2b88bb3172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000001000000000000000000004000080088024000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000001000000000000000000004000080088024000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000001000000000000000000004000080088024000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 74, 77, 87, 91, 103, 122, 204, 230, 234] 0x44000001000000000000000000004000080088024000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
