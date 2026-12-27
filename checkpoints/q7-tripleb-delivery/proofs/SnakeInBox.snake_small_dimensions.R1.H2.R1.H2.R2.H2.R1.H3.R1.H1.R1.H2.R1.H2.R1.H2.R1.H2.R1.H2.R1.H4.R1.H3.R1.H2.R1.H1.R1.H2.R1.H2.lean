import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1622b41882d)) (.fork (leaf 0xe21b43584d) (leaf 0x15687c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10ae0e41a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd95ab248)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13e675282)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xba56d236)) (leaf 0x1021e43b869)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13a8c4)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xf25dd256)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x15aeae292)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec568ab)) (leaf 0x3c03886e0d81a028030)) (.fork (.fork (leaf 0x9611421803) (leaf 0x11562326a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x128820)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x14968b514)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xca58d240)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x133e6027c)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xffdf83ee)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x14e8ec)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 25 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 11 6 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 60 [59, 64, 52] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 7 4 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 37 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x20238440861)) (.fork (leaf 0xe21bc3582f) (leaf 0x63e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x110619430)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xdf5b736c)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x144681286)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc357f23c)) (leaf 0x2f43e83f07c0f61a82d03a)) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x12be50278)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xfadee25c)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1626bd296)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xb255d2b8)) (leaf 0xf21d439865)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11c63126e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xeadce252)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x150e9a28c)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xd1d9c336)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x140850)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x105e04262)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1528f4)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 42 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 5 4 (by decide))⟩,(low h 61 [62, 63, 53, 45, 29, 125] (by decide))⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 21 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(prev h 0 5 (by decide))⟩,(up h 58 [57, 60, 50] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(prev h 9 5 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 24 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xbe15c27847)) (.fork (leaf 0xe21b43282d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10de14266)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xdc5b1360)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14167b4f4)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbf57723a)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13b8c6)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12d82a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x15e6b5568)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c6b8d3)) (leaf 0xf61cc31853)) (.fork (.fork (leaf 0xca13422843) (leaf 0x11862926c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe75c738c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x14ce92522)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xce595242)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x136e6627e)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x102dfe3fa)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1508f0)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 49 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 57 [61, 49, 41] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 8 5 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 23 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c4f88f)) (leaf 0x108a0f)) (.fork (.fork (leaf 0x10b13f) (leaf 0x1358ba)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xe2dbe24e)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x146685508)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc6d8623e)) (leaf 0x20220438861)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13065927a)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12f82e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x165ec4298)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb6565234)) (leaf 0x1ea1d432855)) (.fork (.fork (leaf 0xa212423809) (leaf 0x139842)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xee5d53a8)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1488e0)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd5da4246)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xae15429813) (leaf 0x13b66f4dc)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x108e0a264)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1548f8)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(conC h 3 (by decide))⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 6 4 (by decide))⟩,(up h 64 [56, 48, 128] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 1 6 (by decide))⟩,(up h 58 [50, 42, 122] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 17 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 10 6 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec1f83b)) (.fork (leaf 0xfa1b43582d) (leaf 0x15787e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10ce12266)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xdb5af24a)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x142854)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xbd5732e4)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0xb613425843) (leaf 0x125e44274)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf45e1258)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x15d6b3294)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba354668c5)) (leaf 0xea1cc29833)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x116e2626c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe65c5388)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x14be9028a)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x121812)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x134e6227c)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x101dfc260)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x14f8ee)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 3 6 (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 19 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 57 [58, 41, 25] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 29 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 37 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023e440879)) (leaf 0xfe1bc2782f)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11161b434)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe0dba24c)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x145683504)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xc4d82302)) (leaf 0x1021fc3b86f)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12de54278)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xfbdf03de)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x10aa13) (leaf 0x164ec2298)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb4561234)) (leaf 0xea1cc32855)) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x11e635270)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xecdd2254)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x15369f28e)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x123896)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a66d4d8)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x107607262)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1538f6)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 55 [63, 39, 23] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 13 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 42 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 5 7 (by decide))⟩,(up h 63 [64, 59, 55] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 21 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 51 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 1 2 (by decide))⟩,(up h 58 [57, 50, 42] (by decide))⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 46 5 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xb215c2a853)) (.fork (leaf 0x1da1b43284d) (leaf 0x2b9))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x134838)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xdd5b3364)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14267d4f8)) (leaf 0x1ea39471865)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xc157b2f4)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x129e4c276)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf85e925a)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x160eba296)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3cc738e3)) (leaf 0x3c83d0760e81cc29032)) (.fork (.fork (leaf 0xca15426845) (leaf 0x11a62d26e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1298a2)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1468dc)) (leaf 0x1161ed)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x122894)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x137e6827e)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x103e003fe)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x176ee62a2)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 12 7 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 41 6 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 4 7 (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 50 4 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 57 [58, 59, 61, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 45 1 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 23 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be36c4f89b)) (leaf 0x1021c437869)) (.fork (.fork (leaf 0x1021041f821) (leaf 0x11462126a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe3dc024e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x148689510)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc8589310)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13e8cc)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xfedf63ea)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe619431823) (leaf 0x168eca592)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb8569236)) (leaf 0xfe1dc39837)) (.fork (.fork (leaf 0xb212422809) (leaf 0x12263d272)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xf05d9256)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x157ea8290)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x124898)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1418d2)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x109e0c416)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1558fa)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 56 [55, 52, 64] (by decide))⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 14 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 43 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 6 7 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 52 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 59 [57, 63, 27] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 40 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xf61cc1d833)) (.fork (leaf 0xda1ac3284d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1338b6)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12581a)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13f677282)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbc5712e0)) (leaf 0x1021e434859)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x125643274)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12c8a8)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14a864)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a8b3)) (leaf 0xee1d439833)) (.fork (.fork (leaf 0x9611c21803) (leaf 0x13683c)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe5dc4250)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x149e8c516)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xcb58f240)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13466127c)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x130830)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x16ced229c)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 3 4 (by decide))⟩,(up h 60 [64, 52, 44] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 57 [58, 59, 25] (by decide))⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 15 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 7 6 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xf61cc35863)) (leaf 0xfe1bc3582f)) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x110e1a432)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xe05b924c)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x144e82502)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc3d802fe)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12ce52278)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xfb5ef3dc)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x14c868)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb355f2bc)) (leaf 0xfa1d439865)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1388c0)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12a824)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1478de)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd2d9e33a)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xe214426811) (leaf 0x139e6c280)) (leaf 0x1151dd))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x106605262)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x17aeee2a4)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 55 [53, 63, 23] (by decide))⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 27 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 13 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 42 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 5 5 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 21 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 0 7 (by decide))⟩,(up h 58 [57, 62, 50] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 9 7 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 39 3 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xf61ac2d84b)) (.fork (leaf 0xfa1b43282d) (leaf 0x2b5))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10e615266)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xdcdb2362)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x141e7c4f6)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc05792f0)) (leaf 0xfe1ec3985b)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x128e4a276)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf75e725a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x15eeb656a)) (leaf 0x2023f4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac728e3)) (leaf 0x3c83d0740e618829032)) (.fork (.fork (leaf 0xca13424845) (leaf 0x13783e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe7dc838e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14d693524)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xcf597242)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13766727e)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1035ff3fc)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x173ee02a0)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 41 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 4 5 (by decide))⟩,(up h 61 [63, 57, 45] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 49 7 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 57 [58, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 15 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 23 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc4f897)) (leaf 0x10c16f)) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x113e2026a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe35bf24e)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1448d8)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc758730c)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13165b27a)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xfe5f525e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xd619431823) (leaf 0x14d86a)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11b806)) (leaf 0xf21dc39837)) (.fork (.fork (leaf 0xd212423809) (leaf 0x12163b272)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x12b826)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x156ea6290)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd65a5348)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13be704de)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x10960b414)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x181efc2a8)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(bitC h 54 0 5 (by decide))⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 59 [60, 57, 27] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 32 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 10 7 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xda19426845)) (.fork (leaf 0x1da1b43584d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x10d613266)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xdbdb035e)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x140e7a284)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x11d80a)) (leaf 0xfa1ec3985b)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x126e46274)) (leaf 0x3a43c86b0d41a630849052))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xf55e3258)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x15deb4566)) (leaf 0x2023e47a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de39c678c7)) (leaf 0xf61dc39833)) (.fork (.fork (leaf 0xca12422843) (leaf 0x11762744c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe6dc638a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14c691520)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xcd593242)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13f84e)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0xea19422825) (leaf 0x1706d929e)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 12 4 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 61 [62, 57, 45] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 33 7 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 19 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 49 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 57 [59, 61, 25] (by decide))⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 15 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 8 3 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023fc4087f)) (leaf 0x2dc3b83f0700de1a83304e)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x111e1c436)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12789e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xee15c23817) (leaf 0x145e84506)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x11f88e)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12f65727a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xfcdf225c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1656c3298)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb5563234)) (leaf 0xf21d432855)) (.fork (.fork (leaf 0x109147) (leaf 0x11f637270)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xeddd4254)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1546a128e)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd4da2246)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13ae6e4da)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x132834)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x17e6f52a6)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 55 [56, 53, 51, 63, 39, 119] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 21 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 1 4 (by decide))⟩,(up h 58 [60, 50, 42] (by decide))⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 17 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 46 7 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 10 4 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da1b42682d) (leaf 0x2bd))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10fe18268)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xdedb624c)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x142e7e4fa)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x11e88c)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13c848)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf95eb25a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x161ebc296)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb155b2b4)) (leaf 0x3c83d0760e81cc31052)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11b62f26e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe9dcc252)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14fe9828c)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd159b244)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13866927e)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1318b2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1776e75cc)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 20 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 121] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3945a8a5)) (leaf 0x1021c437831)) (.fork (.fork (leaf 0x1021041e831) (leaf 0x114e2226a)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe45c124e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x148e8a512)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x120890)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xde13c25847) (leaf 0x13365f27c)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xff5f73ec)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1696cb594)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb956b236)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0xd214424809) (leaf 0x12363f272)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xf15db256)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x159eac292)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xd85a9248)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13de74282)) (leaf 0x2023846e8d1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10a60d418)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1857032aa)) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 56 [55, 64, 24] (by decide))⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 14 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 43 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 37 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 52 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 2 5 (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 11 4 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 40 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xee1cc1b833)) (.fork (leaf 0xfa1b435865) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x133836)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd9dac248)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13ee76282)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xbbd702de)) (leaf 0x1021e43a869)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x124e42274)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12c828)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x15b6af292)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722dc5a8b3)) (leaf 0xf61dc3a873)) (.fork (.fork (leaf 0xa611421803) (leaf 0x115623444)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1288a0)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x149e8c288)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xcad8e240)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x133e604be)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1005f93f0)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x16c6d129c)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 11 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 3 3 (by decide))⟩,(up h 60 [58, 64, 52] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 57 [58, 59, 61] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 7 5 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 53 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xea1cc32863)) (leaf 0xe21bc2782f)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x110e1a268)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xdfdb824c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x144e82286)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc357f2fc)) (leaf 0x10817b)) (.fork (.fork (leaf 0xda17426845) (leaf 0x12c651278)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xfb5ef25c)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1626bd578)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb2d5e2ba)) (leaf 0xf21d439855)) (.fork (.fork (leaf 0xae12423843) (leaf 0x138840)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xeb5cf252)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14785e)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd259d338)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1408d0)) (leaf 0x3b83f0700dd1a83304e05c))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x105e04406)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x17a6ed2a4)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 55 [56, 39, 23] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 13 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 60 0 3 (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 21 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 58 [57, 60, 42] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 9 6 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xa213c2684b)) (.fork (leaf 0xe21b42682d) (leaf 0x2b3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x10de14426)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xdcdb224a)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x141e7c284)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xbfd782ee)) (leaf 0xfe1ec3986b)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x128649276)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12d8aa)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x15eeb6294)) (leaf 0x2023f47a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728e3)) (leaf 0x3c83d0760e618829032)) (.fork (.fork (leaf 0xca15422843) (leaf 0x118e2a26c)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe7dc8250)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x14d69328a)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xced96242)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0xe214427849) (leaf 0x136e664ca)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1035ff260)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1736df2a0)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 12 6 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 61 [63, 57, 53] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 57 [59, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 8 6 (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3545a895)) (leaf 0x10a16f)) (.fork (.fork (leaf 0x10ca17) (leaf 0x11361f26a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe2dbe37a)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x144858)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc758723e)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x130e5a27a)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12f8ae)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xd619431843) (leaf 0x165ec4586)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb6d66234)) (leaf 0xf21dc39857)) (.fork (.fork (leaf 0xb212423809) (leaf 0x1398c2)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xeedd63aa)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1566a5290)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd5da4346)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13be70280)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10960b264)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1816fb2a8)) (leaf 0xda19416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(bitC h 54 0 4 (by decide))⟩,⟨⟨(conC h 5 (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 14 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 6 5 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 1 7 (by decide))⟩,(up h 59 [60, 57, 43] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 17 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x20230440841)) (.fork (leaf 0xda1ac2682d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x10ce12422)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xdbdb024a)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1428d4)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbdd742e6)) (leaf 0xfa1ec3986b)) (.fork (.fork (leaf 0xd613425843) (leaf 0x126645274)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf4de2258)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x15deb4294)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c678c7)) (leaf 0xf61dc39853)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11762726c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe6dc6250)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x14c69128a)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x121892)) (leaf 0x15623445883)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x134e624c2)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1025fd260)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x16fed829e)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 12 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 3 7 (by decide))⟩,(up h 61 [62, 57, 53] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 19 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 57 [59, 61, 41] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 29 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 15 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 37 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023f44087d)) (leaf 0x2dc3b83f0700de1a83302e)) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x111e1c268)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12781e)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x145e84286)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11f80e)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13d8ca)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xfc5f13e0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x164ec2582)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xb4d62234)) (leaf 0x1ea1d439865)) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11ee36270)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xed5d3254)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x153ea028e)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xd45a1246)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13ae6e280)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x10760740c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x17def42a6)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 55 [56, 53, 51, 63, 23, 119] (by decide))⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 21 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 58 [57, 50, 122] (by decide))⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 17 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 10 3 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 24 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xea1cc2a853)) (.fork (leaf 0xfa1b42682d) (leaf 0x2bb))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1348b8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x12689c)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x142e7e284)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11e80c)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a64d276)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf8dea25a)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1616bb296)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xb0d5a2b2)) (leaf 0x3c83d0760e81cc31032)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11ae2e26e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe95cb252)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x14f69728c)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xd0d9a244)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xe214427811) (leaf 0x137e684ce)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x131832)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1776e72a2)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 0 2 (by decide))⟩,(low h 57 [58, 59, 61, 49, 25, 121] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 16 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 9 3 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2d4568a5)) (leaf 0x1021c437851)) (.fork (.fork (leaf 0x1021041e839) (leaf 0x114621440)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe3dc037e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x148e8a288)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x120810)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x132e5e27c)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xff5f725e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1696cb29a)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb8d6a236)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0xb214424809) (leaf 0x122e3e272)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xf0dda256)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x149862)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xd7da8248)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13d673282)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10a60d264)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x184f022aa)) (leaf 0x7a0ec1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 56 [55, 64, 40] (by decide))⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 14 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 52 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 2 4 (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 11 3 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 40 3 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc1c837)) (.fork (leaf 0xda1ac3282d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10c611266)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12589a)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13f6774ec)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xbcd722e2)) (leaf 0x1021e42c839)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x125643484)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf3de0258)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14a8e4)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5b8b3)) (leaf 0xf61d439833)) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1368bc)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xe65c5250)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14585a)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xcbd9031e)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1346614c0)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1308b0)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xd219422825) (leaf 0x14f86e)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 40 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 60 [64, 44, 28] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 57 [58, 61, 25] (by decide))⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 15 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 7 7 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 37 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023c440871)) (leaf 0xde1ac2782f)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11161b268)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe05b9370)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x145683286)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xc4581300)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12d653278)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xfbdf025c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x14c8e8)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x11a804)) (leaf 0xfa1d439855)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11de34270)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12a8a4)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x152e9e28e)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x123816)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13a66d280)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x106e06262)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x153876)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 55 [53, 39, 23] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 13 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 5 6 (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 21 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 58 [57, 62, 42] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c2884f)) (.fork (leaf 0xda1942682d) (leaf 0x2b7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10e615428)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xdd5b324a)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14267d284)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xc0d7a2f2)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12964b276)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf7de825a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x14b866)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac738e3)) (leaf 0x3c83b0740e618829032)) (.fork (.fork (leaf 0xca15424845) (leaf 0x1378be)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x129822)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14685c)) (leaf 0x3d83f0780ed1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x122814)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x1376674cc)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x103e00260)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1518f2)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 12 7 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 57 [58, 59, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 23 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec4f89b)) (leaf 0x1021c43786d)) (.fork (.fork (leaf 0x1021041f831) (leaf 0x113e2043e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xe35bf37c)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x148689288)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xc7d8830e)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x13e84c)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfedf625e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe619431843) (leaf 0x168eca29a)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xb7d68236)) (leaf 0xfe1dc39857)) (.fork (.fork (leaf 0xa212422809) (leaf 0x121e3c272)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x12b8a6)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1576a7290)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x124818)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x141852)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x15587a)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 56 [55, 54, 64] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(prev h 6 6 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 59 [57, 63, 43] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xea1942a845)) (.fork (leaf 0xe21b43284d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10d613424)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xdc5b124a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14167b284)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11d88a)) (leaf 0xfa1ec3983b)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13b846)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf5de4258)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x15e6b5294)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c6a8d3)) (leaf 0x1e61dc39833)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x117e2826c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe75c7250)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14ce9228a)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xcdd94242)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13666527e)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x102dfe260)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x150870)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 12 5 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 61 [62, 57, 29] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 34 0 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 49 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 57 [59, 25, 121] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 8 4 (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 38 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3345688d)) (leaf 0x10716f)) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x13583a)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xe25bd24e)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x146685286)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc658523e)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12fe5827a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xfcdf23e2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1656c3584)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb5d64234)) (leaf 0xfa1d432855)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11fe38270)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xee5d5254)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x148860)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xd55a3246)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13b66f280)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1328b4)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x154878)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(bitC h 54 0 3 (by decide))⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 21 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 1 5 (by decide))⟩,(up h 58 [62, 50, 42] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 10 5 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf61cc2d853)) (.fork (leaf 0xe21bc3584f) (leaf 0x2bf))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x110619268)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xdf5b724c)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1438d6)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc2d7e23c)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13c8c8)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12e8ac)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x161ebc576)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb1d5c2b6)) (leaf 0x1e83b0740e618829032)) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11be3026e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea5cd252)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x15069928c)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0xd1d9c244)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1386694d0)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x105603262)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x152874)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 5 3 (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 0 4 (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 25] (by decide))⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(inc h 9 5 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 24 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee39c5b8a7)) (leaf 0x1021c436869)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x114e22442)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xe45c1380)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x14968b288)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc9d8c240)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13365f4bc)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xffdf825e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xda19431845) (leaf 0x14e86c)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb9d6c236)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a844)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xf1ddc256)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x15a6ad292)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xd8daa248)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13de744e6)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ae0e264)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x185703604)) (leaf 0xde1ac1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 56 [54, 52, 64] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 14 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 37 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 11 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7f43d64d999b321ec26e5c1f90f59372669384889b8f080c3d64dc588ae1eda6e1c287050234226e0c06509fa1ec26d3c2911b4d36fe3d5812703a536f60df81b5037a07043d58d090f12169c68b85551a1536ee101880503f936e61a1833f1a1936de0c287a69b6b17ac2f687c29b67192c426864e9b631c4c38a8d0a9b5f196c32a8d0e9b5b1d843244da98d4a36a26d5c307061234226cccd990d3e36a63538d0e9b4f0a2c6844da580c2162a6d1c0f101e634326d0c7ab08f601dc0e44d9f88f6114a6cec4531b370c0c1808d089b331ec434d8cf50d3d365e02f80ca9b2b0be417b8d089ab319dc6ac4d9385920b3c6864d91982230826a7cd4f14f9363e6a78a7a9b1b353c53c4d8b9a9e29da6c4cd4f14e9335e66b898e9b0f335c4c64d8599ae262a6c1ccd71311360666b89869a7b34f44c04d7f9a7a25fa6becd3d12f935ee69e897a9af334f44bc4d2f9a5e258a6bbcd2f12c135d6697895e9ae734bc4ae4d719a5e256a6b7cd3b120135b669d88fe9ad734ec47e4d699a7623ea6b3cd4711bd35066a088ce9acb35044664d439a86230269bcd43117d352e4588d4b1a6e228a6b1cd4b113d35863cf826a9abf097430687b29abb1e9403c8d5b8742038a6acc6eb0d8d355e17f8d089aab344c27b868109e1354e07387a49aa32a3c30c8a909a9f29c468b8a7299b306043d34c3d8f4a038c61e80e89a67344c33f868b0f62017c02d4c438f5e0aa462182b09a5b143403e87aa9a5f255c68a89589a7b25d44bb8d398f4e04ac3d585570f6934d64b287f512cd34c64c889931a7f05743d34cd7930634744c24d459256035c4964d4d9a9a24f4495892d1a8a35346a48d3b127a335c47889011226353449f891b1249351648287ef120d335e496892b11ce1f9c4744d4d9a9a335c69d89031a9223d46a288e51a82235469f8d311a6a34e469e8d2f1a5a307c60e88649a5b34b44394d2f9a5e220269ecd3d111534e669c88989a6b34d44544d319a6222e269fcd3f118d335e69d8d491a8e35046a1891712322414483890111e223cc47388e911c2233c4608cd71a6e34cc45088a3113a224466c888e99af22c445588ad01ba335a6a6c91b1251352e6a5888d1a22223a6a5cd331121335e29687a49a7723dc68d88f89a93351c6a288e29a8f351c6a48d3b1a6e34cc45988b5115a2284451889d1122335c4474d499a86230a6a3cd4111a135166a28d431a7e23126a2cd4111a5350e45d8d19117935064648d13119534fe6988d3b116d34c669a8d31114d34d669c8d35112d34e669e8d39111134f669e8d3f183a306c4314d3f9a5a21c269ecd2f10fd34ee6988d37114934c669a8d31112934d669c8d35110d34e669c8d3b183630644304d3b9a5a21ba69ccd2f10f934de6988d33112534c669a8d31110934d669a8d371832305c42f4d379a5a21b269acd2f10f534ce69888831a6634d460a8c1310b534d669688689a6734bc43b4d319a6234cc60b8c1510b934ce696886a9a6321e4697c79f10e934b63cd88669a570024416800a9a530024415800a9a4f0024414800a9a4b0024413800a9a470024410800a9a430024405800a9a3f00143e980069a3b00143e880069a3700143e780069a3300143e680069a2f00043e580029a2b00043e480029a2700043e380029a2300043e280029a1f1e843ce87be9a1b1e7c3cd87bc9a171e743d087ba9a131e6c3cf87b89a0f1e540054d058f26002a681c78d001534063b6800a99ff1dac0054cfd8ed2002a67dc6fd001533e637d800a99ef18740034cf58c36001a679c601000533c62ac800699df151c0014ced8a22001a675c50f000d33a6277800299cf13b40014ce589d6001a671c4e9000d3386273800699bf133c0014cdd899a000a66dc4cb00053366264800299af131c0014cd5800e13140024cd3800e130c0024cd1800e13040024ccf800e12fc0024ccd800e12f40024ccb800612ec0004cc9800612e40004cc7800612dc0004cc5800612d40004cc3800612cc0004cc1801212c40054cbf801212bc0054cbd8956002265dc4a9001132e62538008996f121c0044cb5890a0022659c483001132c62408008995f10fc0044cad887a0022655c43b001132a621c8008994f10dc0044ca5875a0022651c3ab0011328613f8004993f09f40024c9d84f6001264dc2790009326613b8004992f09d40024c9584e60012649c271000932461378004991f091c0004c8d848a0002645c243000132261208000990f08fc0004c85847a0022641c23b0011320611c800898ff08dc0044c7d846a002263dc13f000931e609e800498ef04ec0024c7582720012639c137000931c609a800498df04cc0024c6d82620012635c12f000931a6096800498cf04640004c65822e0002631c11500013186089800098bf04440004c5d811a001262dc08b00093166044800498af021c0024c55810a0012629c083000931460408004989f01fc0024c4d80b20002625c057000131260298004988f01440024c45809e0012621c04d000931060258004987f01240024c3d808e001261dc025000130e60028023000d30de0028021000d30d6002801f000d30ce002801d000d30c6002801b000d30be0028019000d30b60008017000530ae0008015000530a600080130005309e000801100053096000800f0005308e000800d0005) (q (ReplayFast.packedGroup 6 0x3c7e1ee87b29e3b0f4c3d94f1b87b21eca78cc3d70f653c5e1ed87b29e2b34740a04f139a4a1102788c1830f4d3c3e68c80549e1b07343d54f0b839e1eaa784c1cb0f553c1e0e887aa9e0b0abc3d74f0385561eba780c6330f5d3bfe31b87ae9a5734ac3cc4efd8bbe1eb277dc58b0f513be638d87b29def1dc43db4ef581ca1e92779c0e30f493bc622a87b69ddf07fc3d64eed84021eb26ddcdbb0f593bae29e87a49dd3344c2784ee78a721e92772c53f0f493b8e29d87a49da3176c3d64e8d8bae1eb26a0cd2b095935d66ba8d41129625344a1894112361e8c07c87a5125624c448f8e8d120a147c4834d419a8224ac76887a31236247c74689050132241a770c21d040938765998e1d16693b7e14a829b1a113b763d38127031e375a76dc7a5044e00f40714ed9876a342276bc0e90f493b566238d0c9d133a244574d419a8224d26efcddf17c93b4e6ef8be29da3350449b4e819d02236a73dce7b11d53b3e3d58079044e39fa766c73d1c32189c2684ecb8c6a1eba764cbc70ec62f22763cae105a22b8a762cd1b09f61aec2894ec3943216ec50d4ec196661aa459a4ebf9d2a0e9429b80e49d7b1bb43d24ebb8f5e0aa464c82aa9d73295c74a8a549d6f289c5148a19143628344038a049d6b2b8432e8ae29d671acc3e14eb18b4e1eaa757c2ad0f5d3ab63d180cb0fd60322755c51d0bad3aa63b387b498bf1ebc15887d7055931866308c5f19b138e671c84e50f493a963d88db91d493a9e37386c69d4b1ec41758379062d39be6d78e6f1a1d3a8e056849d04093a860c487a69d3f1e8c06987d7019d3a763d9825908d20f5274dc42702920ff274cc4d70c653a5e2af85671a153a5674a8e97045a1e9a74bc5fb0f493a563d6821f044a1eac2ff87a49d271eb41048e0c9d231eb410481fb1d1f06fc0de8d089a970d7435487b09a8b15a42b58d0a9a771ecc1d8840507a9352668884d09a8f1ebc3a1863a9a9b1ea42c9883d0b1d319e6338c8f1a1135b63d585530b6a16aa6b7c6810cfa342a697c7a51aa61f940764d3d86820cf43e04cd795c20b7c5714d358d96213c3634e8b9d1634d466b8d3d1aee25cc6978d6f1ada35346a38d491a76254c4a08955120a246c6a289051282235c05987a29a8b237c4798d45120e24144a1894111ce23a406a85270f49351648088ef11fe24544928d45127135b66b6890f1236248a6b7c91b1ade249449d8d4d12a934d6698899c9d1726bc4d68e8b1a6a267a745cd7712de35fc6c38d439a62266a6bbcd771a86350449d8e8b1ade249a6a1c9511a8224d4495892d129e250c3f889409a833a2c48d89229d1b35ac4854e8b9ad635b44884d6b9ad63a2c7468d411a863a246a54e8d9d022372745ce7b11d93a2674487a5115613944564e89915638e44564d2194c634845324e87953a347c54f4e499c921e945b283a516c539265b186f716c93a167428e490f662f043a88bbe9d0b1ebc5df841d178139265df8e271781377e6ef8be11c822f7a6efc7b31bbe2f847248bde9bbf377c3db4d67980234a46014e83981234ac6054d6f9ada24546b78e7b1a9223c26b6cd6d1d063a046b34e839cf623ba740c8d70f5223646e087a29a63264469887ad0ada264a6a8cd510f6939fe0e487aa9cfb153c2c54e7b91ce34b44744e7995b62bbc5788ae115c62b5440b8acc9cef1ec4176824f062d31ae3d3818118d6061273acd0f1ce7346c6864e7184ce0a541244e6f8c0a18ea736c5b70b6a36ba732cd1705123992735c6690f8539a6324865109c2397c68786610f85399e27b84f90f461ec4234837b04a60c3a72fc65f1cbd399612882489cc716443d44e61974a0f945d34e5f8cca343a72ec2e71cb719743d74e598d321ec272bc5890f51395617482e11a19394e3d581d1039201c468681dd03ae1f02728c7af00660ba41554e4f9432286c2e487a89c9b2ccc59a8e050d721ec26abc2fb1aad392e0e987aa9c9311ac72087b29c8f11643db4e458e161eda64ac331192a0cda721c7070e12342a69fcd3f0aca1eb2720c77d0f5138f63d782b118861ecc1ee83d5193e38f271fcda30062033271ecc751a1938ee2f487a3006a033271cc0450f4d38de3d9840707660f5271ac09b013e3422719c3bd07763422718c66f0ce2343a717c1fb040a20242f04e2d974a1cb45d34e2b8d6e1aec6874e298e221ed2713c4190e9a1eba712c7ad0442388e0a28dba9bcb0bbc6f24e218dce1bbc3e14e1f97ce11fc5f44ddf97be2f846ef87750f61387635886ad1a1d386e3fb81869c331c3c3868d0a9c2f272c4f04e158de21b4a709c5010b59384607587a49c1f1a843d84e0d83f61eb2705c3eb0f8138265e78d2517a137663d6821b1bb1381e1d8845c9c0b2ccc1a28b349c072e945d387350e6e343a700c7a5044e03b26ffc0ed0f4937f668786050d4137ee3d287e301cd34b603d8d2d0f4937e65828b1a9bef2dbc6918b709bdb2fac6f64df58f4a08840734df39036116a6f8c5b10f5537be1d884549bb7376c5fa4ded9bb62fca6f1cde30f6137ae234845c9bcf097c6f34de98b6a16c26f3c60b0f65379623484569bc70c4c40783149bc31e9c2138db69bbf2f7c2388be09bbb18cc3d74ddb97de349c5f84dd98f5a06d46e54dd783161e9a6eac6f10d95374e32b86590f85374630c87b49b9f0f6440783da9b9b) (ReplayFast.packedGroup 6 0x386c6db4ed987663b62815c21704521f02814c7b1203240340318de2a04f093c7a35025805202840a38f24a04704840b650219e9a17840da85f50f55407e3db847b1ed640760dd81b91a11406e1298f46a033063c0c98db8a02f05140a58e8ca02b08241098f4ea0270944684811f077206e4808c1291e79403e0b287f902cd40360c781931a19402e056839b06e940263d78259082e3c9a803c21b041205141024e419c8211c43d950058066064c0b550038056057c79250018a2a3ba27ffc38d0dc21ec27fec29d053e34227fdcdd30b7a36ba7fccff90db20e243d84ff98dba1eba6afcd5f0c121eba7fbcb3f168238145938b0916253cbe3d18f2f0fc23caa7fac0631ea13fce5c48b989d032df45ad8e809fe32cdc5a44fef9f3a2ca27f6cb0f16513fae5878b229fd32b9c57e4fe79d722b427f2cabd15a13a1e55e8ad69b17362c7434d219a423a1a7f1ca1f14693f8650f8a3a9fbf3a245044f9193e628227ccc9f3141d35c66b889e09a6334c44de4d89934626f26c2cd31136d3e7e4d189b69f473e847d18b389f433e747d08b249f3b3e747cf8b109f3b3e6c7ce8afe9f3735447cd8ae89aa33ae46a88ad29d733ae46c58d851b122a1a75cceb9157d362e7cb8d8b1f3229327cbcf951f2e28da7cacf931f2a28827c9ce891f26282a744ce891f2227d2744cd711d12278a6b8cd791ae227326bccd311af226e2698cd811a62269271fcc3318621e8c04b8e3e9fbb30946118d11007e370c0134e7585d2198c33682e11ce934a62f68d290dbe1d4c3bc87969fb71be43724ddf8f2219d26b3c23304613a161d4826c9cf710c42174d779aee24c473d8e85129136066bb8d811ace24ca704ce091bbd3e9e7048fa69f4b3e947d34fd997462eca7ebcba117653f565d18bb09fa72e845d84fd197062e527e7cb8317253f365a98d369f972cc45a24fc9965e2d127e3cb3116853f165978b429f872c1458e4fc1960e2c6a7dfcadd15e53ef656f8af29f772b7c57a4fb99ae62b226a7ca411a9d3ede5218d4e9f6b285c5154fb3942a28aa7d8ca1714593ebe4f489fe9f5b27ac5004e8b9d1627626b5ce8b13ad35de6bb8d6b121935de48489209b232fe46c84d7597ee36426bfcbf917f9361e5fb8bfc9f573eac4e04d439f5626fa745cfab1d16270a6c1cd83134d3eae7d58d431b0e35fc6ba8d7712e13eae6c189aa9f53360c4d44d9197f636426edcbed1bb5377e5ee8dde9f4f2f6c6ef4ed397b23b4a704cbbd1c113e965dd8e089ac72ee46b14e49976e358a69bcb611a6d35965af8d649bef2d746fb8e4916d137de6fb8b749f472c847d0cb0d1f3f2bec7cecae51f372b3c6a8ceb9157535ce5468d729af72a2c6bd4d7d951235f2743ca851b093ae66c48eb91d0e2a0c6a88a929d0f3a1c5504eb995562ab26a7ca531a9d363e5288d8e9b1b293c6c64d219496362a6c4cf991b1234845248eb914b134866908a669f3328cc7cbca1d1f2b281c7c9c9f11f23277c744c9c91ae326d46bccd31134136064a38e7a9a633a146988d811af225a44a28d709a6334c44ca4e85925e359e484891c9ad322746b44e83913635a26c8cd911d06359c6034e839d06303a6c8cd911d0a359c6024e859d063032704ce09179a3a145e24e099c122f526b1cd6317963a145e14d639c122f4a69bcd371c922db269bcdf716f135966b28e4916d535966fb8b769d033a047248b669d0337dc5b94d739ae63a046a88a9a9d033a1c5544d7395562ad26bdcd7b1ae6354454c4d739d0e2a9a6bdcaab156535f66be8d7b1aa22a5a6bdce87154935f65558ab09b0b36146be8d51152935f67438aa29b0b2aac5574d4f9a9e361475c8a609b0b34845374d8f9b1e361475c8a5e9b0b34845364d8d9b1a361475c8a5c9b0b34845354d8b9b16361475c8a5a9b0b34845344d839b0636146ba896d1af9360e69889989cf739ec6c18d7b1ae625aa73dcd31132d35a66b48e7b1d02359469b8d631d113e3e2a887a89f1b00dc3d14e6b96b22d5c7358b5707122d62735c6d90f61397e37b83a50f4939a62d985b70b7216d473486111a1e13843258e5f1cd53e2e3d787a3006a033406582a70fbe39526cec7b708f63672759cd1502ae04a408d4e4d96662cd47268eb29f13344c27a84f09f0f1d2c39e4e719a2e39c2733c3071ccd3e16689809100e6016a7c1c7af09b218e2703c7b708d2381a6f2c7b705de11a46f2880508b93e066f287b69eff344c02f82f100b53df674a822e9ef71edc1828d9e9aab14842c18d549ef30cec3f283349eef1b2441c86d09c1b1eb470687fd03fd3dd63d48593106616427b9c7b708b6207c22b4f718f6e117440284569bf737ec7084dcf9b9e1eca7b7cd1b011d3db622d87b69ed7114c3db4f6988ba1eda7b3c5af0f553d962d587aa9ec7163c3d44f618b1a1ea27afc5930f513d762d687aa9eb716a43d54f59861e1ec27abc7290f693d56693878e9ea734a42524f51819e1e8a7a7c5dd0f593d362ec87ac9e97346c2894f498d3a1ec27a3cd1704913d1634f87b09e8718ec3d74f418c721eba79fc3d50f653cf668a811a9e770c343d84f3986221ec279bc3130f613cd618b87b09a47348c1d74f339a3a156a798cd1300b53cbe06987a29e5b032c3d14f2b819a1e8a794c0d10f453c9e15487ae9e4b34440134f23830e1e9a790c2a70f5d))) (q (q (ReplayFast.packedGroup 6 0x1e94078806f1dad315e7968c571e55454e3d6849f014643aa833c3ff20cd45463db81b51b3d453e17580a3073243fa8a6c7af04b210147934ee582ce31c40b44ee38f4a3b8c41a8ee4a29703d407b87c0a29332846864f7f80ee3dfa6f7c7b708d237ba6c0cd771b02440c49551478a321584840c4e3207d3cee3d88f3b10323d62855c6f10a3a1b1a63ecbad1c923b4a642cc8518fa36da870cd1d1a1d3b2676490e09cd73b2473590ab15e22c0c57590809b07422c4d987a7133e431c6c189bb139d41e676490789f9b39ac7e64e81a15639ac7404df79cd637da7d4d08b1f5134868528d209d73422c8528e831d722b5a6bed0a51af935ee8528d7a9f7342947dc4d43a116350a8a2d08b1b0534c6741908b1a613eae8458faa9f3b3a0c852908b1f3a2c8a6a8d08b214a3a0c6a84d8b9d0642948458d8a9fcf3a0c84590a51fcd3f7e8458e831fbd3e4e8458e831f253e8674190a521163e827cdce83211642947cd8afc9b0b3a0c8458d849f2f422c7418f969f2b3a0c8458f95146935c68458e831ae135e68458e831af136068458e831b0135de8458e831aed3a268458e831d12283a7d7cd6b1f5d3eb66b58fac9fdf422c8528e831fdd3e967648fa49c133b247044fa79d923e9a6b1cec91ac539267648e489fa342ac7e84fcfa1563f3a6b2ce6b1ac934de7358b551a6d450e8558b7e9bcf42ac5c04d5f9abe379c3d8514182aa0564684513f9d6e27b44fb513d8b8e170c6874f299e521f547a84f459e9221247a2513b8f4a025c76b51399936343289bcf110ffe375a89acae11cea2b8a899c73b1e9944c61a483510f8137066e087a8a25f0a241478d08a25b1ea427d85c51cad44ae3d8837b1bc5433e3d88b0b1c0a433a894c7ad02b6449e10d8eeca24b3a0c84589b31ae1448e16582cd0f81448637586d2a23f1b5c364511d89ba134c6a4511b956e2b0288ccec9173e437c7ec8fa71c92445e6ed8ed31bda444288acf5b10863ac2889c57f0f51429e2db85011ec93a2e2f287a89ad7422c6b58e8b218e26c2745cd431d1542ae81e8b7aa117259484589650246259a845c7b31f1e259a764cec90f693a0e74187a2a14b42943d8908b21561eba735c7a31cd6429c3d7511197fe3642887c5170a0a3ba2886c7ad012a0884856510b829e43da884c38107161f02811c18f2045441e1c883749c4b1eb404a8e24a20b43248258d0ca207250c07c8940a20300f437887a4a1ff0dec1ba50fd8f4a43ee28b851b1a1541be83787aaa1f300fc87bc0291e4933867758ce11dcd43d63db87851ded427e1cc8e5f1b5e427c81c50f38ea2389c3d950f180d64232877c47321db118422f50eb8f5a08240a88dcca1d313843d382210f4942065808b191656420284ed09d1e8542be3d7865b215d439e16a8d0ca1cb01a484650e387fe1f02843c7ad0436421a870cb9f1fb241e486fcbaf172e2e6a7edcfdb0eb143764e281a5138d436e69c8f66a1b328642e08a1aa1af05cc82650d588da3722869c7a90b6e13ec6b450d188de3d4a867cb13164e2cea6b4c7a91ec220ec7b14e138f5636bc7368e129aef246c6bb4e839d0600dc6b450cd95822b52865c145218543263d880630686378a863c9c5032e271a862cb3306aa2cd2861cd0d201a4306017904ca17f361c6ba50bd93de27da85dce11192a368a85cc0f30f4938ae5998e2b166933c67ae8cf11d6142de14c82931a1142d60d881b31a1142ce325884b0c9942c6270864aa15f1ebc26d875520e542b63d68209028a3732855ca7f1bce2a02854c2531a11429e5ab8fff16b1429653f8d5f1501428e50c85c3143542866d18f2aa13f397c1cd8db309c21e92840cfcb1fee3f345a78fcf1aca4202848c5b3212142764178f409a031eac2da8d009a8f1ebc3038d46a137138c6d950999b823cb284bcda301dd42564a18941020a042c6865093a1261e926d4cd0f1b52183c351509384423bca848c5b90f85423e5958b3ea11b0174798508b94fe414c54050899a263422843c15b1b9542160209024a10732a43e050819fa62e0483c907f971e41f65ce8baca0f7185c3b086509a97352c68650799f4a39246ed8ed31b0e37b46ba4e258f5a082471250778b6e343a83ac29905263a3a839cecb10923bfa838c4f71dd141be2db85031eb93bbe3d68dcb0ff63bba6fec4d51a9136663d88d991b5213ec6fe506d8dfe1eca835c4071d3541a62838ee8a0cf107c1fe506589ee3d82831c7ad040e08546dd50618f4a02b41108ed69c831dfc72087b0a0bf19ac33387c2a0bb36cc3da505ba0621eaa82ccf6b08f61eaa82bc09d0142342282ac5e520861782829cd5f04b61ec2754cea9084e1922828c7af081600d47934f0d9e1a1fdc785504f837606e47fe502ba0563a82680c5531ecd40be0da902e99fb33f4680873ca09b05a43f9816ea0971ec412b833f1e693fee6d785bf1ff54126087810d0f81411e74688411e9d41161cd809706e9410e2b0855d1a1541067a38e7104d2192281fc4d71a9140f638887b49e0b3c0c4068f04a0773aa421390389bd31eac2a98de8a073343c6d786110ca140de38187051a1540d63d590310f6940ce2f285630bc139be73787aea06314042db8df19be220fc7ae502f8146401a816c199033e36e2752c7b10f66096479f8f1f18ea3a92725c7ab1e0e1fa47254e1b8f4e) (ReplayFast.packedGroup 6 0x49863d2809501f23b5a92fc2ed24bb098c7a34ed99db210141fe4ec9972e1ed49058b9d1d923f645c59079170e38b45d64f25815600f4792525b88ce3d4a92cc7a3005e3cba83fc33b18aa0cc2874cdb321d240e27e0cac115b639e47dd8b031f822c5c7e28b2b1f9a2cfc7e991f320fe41e292bc7a50086424a92ac6f10a3a1b5c365511196262cb47e58fcd1fa63e946ed91111bda3b4c7248bad173a462c8f98b3f1fee3b0458f50bd944e3adc76190bca4a71e940218d2e9cdf1ebc6d78e6f09b641ca928ce270e2e40f479f513da27a1ea2894c7ad22521fb484350a3a1461ea2927cae10cda2b8a926ca2513da3e42925c40d21e61eba924c7b510a63d5a923c6d70da13fce5d48bab1c5a2e1c7f950e7974a2e9c39b916c99af2b845718cd721cd49167c78f3e9cff3fe436b905098db1eac10e8f0b18da39fa921c7b31a761014920cc751e3d48fe9038efaa47b087473f4e3195c238c4571518f871e463a91dc5211a8948e603c839b066148de3d587810b723d9291aca47240e29127d5cfab136626ea919caf915ee0bcc34187b0a2db2e948b68ba6a4631d843da522f8f66153c3038ef990a63be2677c5430a8a343a674cce919de342a916c37506fe0ddc3e04d978f46342482b8d96a4571ebc20282511e4d43e60a990f89d5b1e8c1c380351d5948a62c387a8a44f145428c8d0aa44b06540c887c0a4471f0c2dc87771ec5488624f815b0409487e74791e51e7948764cf8d89139e274486389b11f3d34ae3c38d2aa13f16dc2da909ea4373a5410d8f5ca4332cec59e8ec1163e3faa90bc2f30cfe1ec290acba91ac5484e0cd81a31b7148463d88e0516163a1c5788b03162e2cac59f91f323162e745d68fa71bb642fc6f68ed31ac62ea45cd8b8b23a6433c580920f95d63b1c8ac4fb18bea3a327dacfb51f62286450d8a11140a201c501520da3ca11a47b84fd18dae19fc3694d7d8b7239b4710864a9bcf028c7fdd15b1e9940c63d590311b6636bc7fd85531ece1c943918648a0571e9c1a0833d203240aa717ce2f1e9934de69b8de69f9f34dc7e74d8d9b1a35f26a1cd4313a53eae7d589d49bcf379c7e8520b9bce2e426b9cdf7166e2d326bdcd7b214a35cc56552099af62b1a8a1cd7b158937de6fb91429acb2d446b251e9815e47a2903c2130f4543f68c387ad014a373411090fca40b161c2b185e52041406e76f8d091db2406a853d0a70f5543e604990f8a05f127481750598b0a1edc2c3857720b140062c184f72001400e14890029bd71c2c3db86ff0e2237ac3d951d9807a4762834c68920d1480e3318e550cda43828b6c3ef22d948061d982ed04a639c2776ceed0f593d167a287b0a26f44dc3d3510b813e442a8ffc57b09e613fc7745073a0e61eba823d0470f593c1678287ae9b133ea46c451fd9d2a17d46dd4ff59fea1e8a8f1c57b23c5445688a87aaa3f71dcc77b51f999561f028fbcf471a1147d63db849b1de138ce7198f46a3e72d3c6b251f1a07a1c2c77851ef82b247b60208f24a3d7106c7a950f58f6e19e43b9857d21e947a60588d08a3cf332468551e5876e0ee46844e578f52395c77d51e389ee372a8f0c39d06e933266648cc51c31477e7c68f00a2b7456c3d151dd8f4a3b5c3ec8e109f9b3f347e751db95722b028ecc093028e43da8e1d1c3238a1f028ebcd791ae2385c86389b09bff1e9476b87db1bfd475659d91d3a2862d2c6fb51d1938a069c4e351cf8f4a010c6fa4f0d9e1a1eaa8e6cc37186a42543d151cb8de21b1a8d8d1b70d921b5c8d851c98bea1e928e3ced1108e3d328e2cae11cba2b8a8e1cae315c20b8c8e0ceb50f5d46fe570881715c546f616c82dd0f813fc67f88e80a3771e941d080431c2146de34191b6a37334d48dbc2ef0f6146d63e08423032a36da8d9c7ad1da23d3474a88471e1546c617787b0a35f1eb47a78e950bea1e9c3d280431de93db63db8ef1103a3db28c4c7a702b646228d6c5230a4238628d5c0f90f45390672087a8a35305340a78d089e533ca43d14e579086395a8d3cc9d1a1946963d58a031d8628345114d818f46246c6c051a39c9241fe6f3907e98fb2e7463e51a18dae1eba8cfc6850d12342a6e5c6890a123ba28cec51d2339438e20190e29d6f28a475b8a0314193bb677687ed1b95467634386ed0d8d406e13382ed2035447e33f911ea337342471a8f249c172e945d38e611c15466650c913d1435465e1048168a32b06b40d787c0a32701d479851918122024c684516d87da1ed4686873522d9463e1c187c0a31b2cfc5d68b4f173a35948c5cde7171d46262138cd8a30f148c2908d0aa30b1ec412b8f38a3073bcc3f58ef4a3033fe436b8f36a2e71eb42919172a2ff1c2c3da517d9a5a3ba26afc33710220cd2829d0531abe1eba79cc7b11e6a1f8479c5173998e330c8b987aca2f717d475851799ff21b228bbc079066d45d603c87a49b8337043d151738bca410c7a651719a320d3c686516f807234328b6cd191a1d45ae3d787b304b238f28b4cff90dae3d6285cc525217245928b3c20f1a7942e628e90b90f4545963d185e9005e3caa8b1cf8f02d545862f285e902d1457e03c8ef4a2bb354c6288ef29f1f048c7c787b2987b455461e8c951a19456e04c851f0f4945665668aeb15da455e75a8ab91fc941a628b9068a227444c0db87aaa2ab)) (q (ReplayFast.packedGroup 6 0xe6c04b91d919624c6c912914b0432083c0b691dd22aa408c861811f00ea49746844e7f8a3a1bc481d5331a6224c3c3da87a307ee0fd43d793310f4a4c2473f9320a67711846c09339a44a4cde1078168a66b178c2f391610f86349c912533380de4772998d3110f460fdc96b90aaa00700f40499002a65f489c6858e8389c635227b1cf631ec2481c741532d8432354a995c1b9202139c67388d08a65301d46844fdd80563f72993c2fd06fa028c1ba532580f2460a852c7a51cbe1bac76b8da3188e429297fcef31c7219246e88617066142966498332a64346b436450418bca1ea281dc6d70da540d63bc87770f854c8e5ce8fd9217d44a62839000a6234c3c3da87a307e60fc41fb83f907ea48c43d6931104121e9c2108425225244343d587a51cfe1bc49919063215a3a4c8fe87a902fe444c0de903521ee40ec7478d9b1bd24104990852d0f66429497f53238146456c97f53218dfe1ed298fcfe51fd140ee378903aa63b028c04a915b23961e92894c7ad036a44a298dc2fd073632c4916531985fa0df48054f558d6a3d5281dc427207613846d9866d1b5e317a81dcd0f2076184462f93178cc63a02852c2fd25be48b41b08391214a1f0298ac5790af6342a989c7af06fa3c9a988c70b0f694c3e3da870b0f6d4c368c187a4a61702e405a8f269d831edc17a92889cfb1ea43bd8e7c9f4334847f192bb94324aec50d5235a46a3e8458f8ec11fe142fe5cb8b8d1fe62e6c85f530985fa0df482250bf975e42fa659cf1f1e3639046594d9f85fa367a983c7ad0ac63d32982ce951dd94c0e8a58d2ea603444c0da8f4ca5ff1bc436752f199264bc297ed2071a9938ae7e9918b1c554bee6b19116a5f34aec68652f7a18a343497acb33069e2cd2979ce210da538ae5ce8b8b242b2eb45cd9215222d45c65998b35218a45c471552f1993a0cca972d2e51a1d43b623a90eca5df3f9c7f44fa38e621ccc3e1508b9c321ed2741cf8f02d943a66d790e8a14b11947a94e818c9a20c432851d78cc6343a7e0cff1246a387e7028b08a17f358c7d38ed31bb637b485f4e719b3639c27f9c7b5172e2e6c7f951f99da637b2651cf271d5e328c8fc4d8188c211943e05229a4523602919d2331c3e3f02888ce1f22213b2670f8ec8a56b4ad491491d69bef48cc95a92291bed484670f9233242148d69199229256a48d474090a51d06422c7d18b48a233387c88c4e6ba466387c7355125a56a48a489250799c3e41e27f4d2331fd13ae695a9229246a3ae27e1d2331f8537e69198df89a6348a46984f9da46648a495a92351f39354691492b51aa1362e95a92291b153f9e91492b51fcd3f7e91492b51fbd3e4e91492b51f253e8691992b5245248d47d04d85a45236127cbd229256a3e5a7cad229256a3e526b8d229256a35c26bbd2291aed385e95a8e169d134ad49148e889f5f4ad47d74d6ba56a35ac4f48a009fdf48cc95a9229246a3fba6edce1f1bb537b670f8deca5db48cc58052eba56a279a974d2b513c94b9e9198b02a5cb184481c88310c994b8e294852b0c914b8637a924589c619226a6cd4d24894b7e3db846108e63da296ec7b71ed2200c77850778b6a41da96dc02d1fb93cf608f8f3ca48b3d8c7ba8e4124894b660168f2499673e3c77d50839e36420c79f8cb31e354b5e3d7837d20a132c63d987b708c23da46588f1e9f374ad491992291aa23fa495e8f9aa22f387c7d39116a5ab28944f78f90a5a71bc436552d1a56a48a46c290c71c2d4b3e26e8dfca59b3e44965cfe11b194b2601a92c7823e4b1620b816698e731cc72552c38bea40ce2bb9032988f316c62391a6a5830e7c6a04c7598f231d40b752bf8f5e105c79051fb8f6e19fc8fd50f384121d0c87987b32046432a95ed1bf1599387e70f87b517ce1e2c5f44e1f9c3e1eaa7d6d2b513ce3eb275bca131d6d484e38587b6a05b40b49098d3ca57716ec0f187aaa57312747a652b782961e9a808c11f20214ad64ed911313b944fe3d58a05142244fa959c7b708d20bd477852b18f6e0bf423d9284a55f1edc24c82f51bdd4a163db92851ed53ffe7ff87ae988b311468652ad967649c2955d18b17394aa63db83b1254f1edc23d8f80a53b0e1c94e52a58f66096469d52a39fc63482950c7b304b211a478f529f98de31ec725529d80620aca94dcfeb1fe14a666dc82ef06314a5e50c81df14354a563d18063070e3ca2949c12102d535e691487a5125a440c6bc52919b0248a6482915b120d49364fc8a0d2499444e88992290f594a3e36b8d6f1eed4a363788652a47b01e491e528ba2862b62944c469076237bc4018f68a34747cc8d152879a1201dc19852859046391a941c5810b06342a7a4c7b11cb2213c7a44e0f8f621b5c70752818a161a8a870c34f0d6e438293fc037006a3d0292cc7a301e6496293ecae11caa2b8a93dcaef1cf22b84571924f1582198c8cc92799b1a288c51c527795c249d69018ae2a4e7047c8975271a3a62e2a937d0fb239549b619888190665483e743920ea4d738e415d8648a4d3047c79f4c599eb2316479a4df7a46a37dc84590a51d063e8c5a64d8da46a3632690d2351a41363e91a8d8e9f6f48d47db4d4fa46a353a6a8d2351aa13f9e91a8fe69f3748d47cd52679c721932850c7a31dca4282932c36906da0cc2870d0e11a19498e879841d0f5d) (ReplayFast.packedGroup 6 0x1ed437f87b2a6b71ebc3d1935d06fa00d49be87b5082e1bfc3d9535d9572267c8a28fab25d627b44fd9229243a4ba44fb8eb7276628bc51e8d8f22863eb47da8fb71f72246c3d18bd70f524e94761935d26b64d743d787a3082e4dda9adcacd21562b643d2892d1f76440c95a8f99144649ec51c92e71b1a3f0c56090ab125a2d1c3d48ec315721ebc5cb87b513da2c7c4cf8bb50f4e26cc8638f931fc634849078fe525da2c645958fcb1fee47cc69b86ff26b32e1c9ac918b174a2e9c88c873707de2e2c89a935a9d5717d4755533783224cda9aecab9133e45147d592eb13da27ec914921d25d227dc75b93b3145e28f46c791431f5a3ed47db8fb926ba2ae44cf91451f564bac4f689fb2452487497489f71d6e4ecc5178a3d1b1e450c7d68fb51f6e3ee43d78ec71f7a4e629aecacd15b23eec9ccd3a5168e2ae44cf91451f564bac4f689fb2452487497489f71d6e4ecc5178a3d1b1e450c3d1891b17ae1ea47618bb50f4e26cc9ba90ab218e3e643d2892d1446440c51c8f931b1a3f8c5608d211cf2483c9739398a7671ebc3d180350f6e1ed410493b305fa0df49ae80a31e561bfc3d98417257e31246558ca5051e0a24747928519760bf48f884650f4e051499d53b3a74a1ed48d693b3274a2d1c3d182091572267c8a28fab1f5a4bac4f689fb1f6a48a490e92e913ee3adc7db8fb90f5e00d448d8bd70f6e1ea47618b970f6a48c45da85cf0b9a178c2f38c8124624a1a640c7b3170e105c6408acd21561b2498e8ea70f4a24b439e8e291a6a3fe471d9103256a3a743778f211f322c246558a23147e363c8a193af19fe48cc6c68fe11f22280c0da91511dc20c0c8d453b3a74a1e8c10487af006a1ea42bb92312766105c85586c9263a1e947fc90991e424ed43d487a304124c7401a8ff9213242ac3d28417256e4e548508f8f193e395c720877b207a3c7a9dad2871c521e9c6598145193e42829d9c7b50dfe1eca9d8c17304094c9e1cc8283264d46a618091a899ff2e945d3873319fe1f0a9d7c7a301ee03d43d98209197207d42478d81229642849d6c3e71e3d32063d784170f4600d49be86d90d913bbe08f8d08a74b1ed438593a4a75337449a953a58f5a1ebc3db93a505fa12749d484170f46028c1be80350412312479592bf051e0a246558ca51d1e4a147778cbb08e632046c091eb0f814eae0518035215a05cc8cb53a98f6a1bfc3d953a7a3ca4aca9d2c7b7255a1e8a9d1d3631fc54ab63da870d0e1e49bc3d28e250f4d44468888b131fee2e945d38b2723e60fbc39b918b22e24ab488c4e9d8f5e00d420b9259070e3a7495092bf18ae048464f8d0ca73b06fc0de8e8f23ca4e729b6c145006a08249b68eec9e3b3c6c4118f1ca7432eb483c539f974a2e9c39b83ef2269475e5708ae3249e475a9cecd9b2685483e55c920f0f5d4e6e5ce8d65231532f60b98cbca10704848415399a5da3f0c9af53978f4e26cc8638f92a6eb267c3d389b3218e4dd29cac20925894e4e3d68e351d25456697691bf22b14e463d680a31d254e3e56a9382a393250c0878940a71b4e3404b91c8a71b456c0518e8ca6074c0c3d2538ba2b607dc74653898dae1b229c3cb33166a0d2c1a987c09efb2b3475a8f7ca58b00d496251a7947a363a870c35521c131263d78035262541fe83f8c49234d4e164e792e8a6fb4df4793528790aa1cf26abcd57250d31f66bf8e1f1b22359463e536986064da2887c4f7221d4e0e57592eca70300d48cb4d5d844e35729bfcd1d19dd4df615a8f209f1313fc7c4537b8f4a430c6d1933298eb1e948268c7502ea05cc6a9914b07ce368a9bcc6d7230e1b228bcd31322f23c9a9bbc2b9057e317a9bacf9f1c2d4dce6298c5d1abd4dc681291d90f4a1b5c7bb4c7da31631f46f6536f806e00d4780536d82e605a29b5cb13164d443e2bd910ea32b2ccc59a92f706a60d2c8ca536980ea0cc293ac1291d9d39ae9988ba69e67154c395854d0b6a3cca919cad91f7637e455c8b1f158248cc56a8b33166a39ac35d8ae115b23eec6fc8ab90f5e2c7c560923315aa431493a8e6a98ff2c7c89a917115de3f149738fcd162e3f4c5958c7ea6cf32dc78a53659c2e27e26b0cc95066237446b053639c2e3e429b0cb33166a4314870535f972e1ed43d98b851c5a4d629aec49d0e161eda9adcfe91c3e474a6b3cfe31a423f9493b8fe8a1c31aec8704cad9f224a8a65eccbd246232b27becad51cd54b564fc92d498ff463483c4cad995a31fc2158f7d1ace10d296aca03234a283496a5359963e2c649a6535797362c4c5c58b2723a94d5651c8d8ca6a70cec83f9148a6a3099c198534f80f231b29a6cb2b1f963fdc7e691f31fa6462c5ce934b975a392488b53499656474c7e58ff723e634dc764534782021f029a2c0791db54d0e1338f46a68344c40358338a3d347a41024f979f2e348299fc0a700ea3bca98dcb2b167e3f3c6b2933d9fa6462c83ed07d20f14cc61f683ef1a194c468c38d589c3f2c5459392191c3e2cea987c7a307e60fc41fb83f907ea1ed498793110f4e108421293310dae4cf43da87a726621c3436b9311084a108498787a307e60fc41fb83f50ac61c2c37f91ad0e1e4c8481d8e5f0de21e9404b931b043203d489d8d2f1a5a38e481f8d0b1aaa1ea299ed3211cfe1bfc38587b305fa1e94822837f06ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2b3427b8739256e1e9404b839b17ae15dc7618b87172e2c7c5da8417194e2adc5608ad515d64bb458c8b2b1f963fdc7e7917d145e3f8c6908fe51fd2387c6b2918b173a3f648d6918320f23e240bf8bad22aa439a6becd7d0f6617348be8ca9196535f63d484f7207a1e943d58577246246b48c18d551f1238e40bf81751a5a47748308cbb229634946548cb31e3e178c2f38e411afa3d8a830c331187a374468e8daf0c9945f63d28097073643cc17e82090baa08848be8ee91d4605d401e8d2d209a3a3c83080c32296402c65d8c8d06614dc63d280970852108c8a591bb1a5a3552879c41508ca43ca8bed0930baa45f263ec221040943ce1bf82111ea532d61dc8cb49a4f1e9c3d587b50f521c2c9d28ded0f464df417e9231275e1c3c2bb86ff0f6617d4800905b207a1c3470c92df244e351468890171d1a405439e938d1a4e498c68887ab05fa0e6421484230fba37349ae820502e608548cb816d245a00dc08f82931a92342426e90f12676347c8794d2789c637f47668e8125ca1c946804cb5a3ca42dc8124ded8f464df43da8cb9207a1c2c37f87b70f660bf42468ded08f61e9c65a93a51cfe4eba65ac7a50736025c03c822723ba0cdc64a8c3d01ea03dc841812119693a762bb8fb0a023050c80852d5806a105c1be912f056548a60dd8da0a1071ecc07a80f72106368a65acca72296360465a8f189bdb267c8a28fab1f5a4bac4f689fb1f6a4df43da870b0f6e12745178d4f0dfe2e1c5eb870f0e1a4ebc3d193a5172e1ea458f9231176a1eac5018ec30aee28445138a3d1b1e35ec3d390c71d6a37b439e8fb10e8e1e94496891b2452440c95a921d1f224ba47f192d51a4228e46c6920915863ef473c92e71f863a749be87b50e161edc24e87a90f564e943d193af0e1a1c3c2bb8ded1f6248c439e873f0e8e4e343d3848d1972108c3d286d7235a1b4c7a68e8d0dde1b9c2f18e950f86349c9294e9d959a2b5474e92ed16322cac7e58ff71f9e1b5c8d686d31e9a1bbc37385e319fe26cc7e98fe71f4a3fa46ed8c7c9a4f349c8a54deda74a3ad43d489ed0f464ebc9be87b50e161edc24e87a7218e267c8a28fab1f5a4bac4fd8fb5145e353c5018a110f563b0c5138a3d1b1e35ec24686ff170e1ecc5eb870d19722e5c58f8bb51a8a26cc6c1900124524ba43d2892d26ea0e6c04b91031f224b547f18a391a42363456192091cf23ef49738fc31bda4df43da870b0f6e1ea43d593a5275e1c346a287a320021e9c37f903d1972108c3ee93709bdb2b3456a8e9d25da2c645958fcb1fee3f3c6aa8d2d23ba03d407b8e0b1fa63e946ed8d7f1b2237b47698e49175a2e748c58d651c3e3fa448d8fe6a3071eac80087a50aee1bfc3d986d7235a355436991ff1a5a1bbc8c18e9502e63d3c80a904d0bc6179c01a803720e636bc6e987811a013ec69138fb0a6e31e9404b8d130732123417e87b306de35549b893431a5a34248ee811f01ea03dc8a58d8108e63c6465a8d5e9dc31e943d48ba5174e398439b83eb07da0fbc8a5937b23ba481c3ea806f22da40342db91631ee940062829000a75f1ed438587ad26fa1edc24e93a50f461c3c38687a7221a1e9487d86f1207531b66b28c6c9b9b41d4812939d20d932f63d68209029e00a48268cbd1b994d1e4a080ff268d3a7675a8aea9d4f374c325533ba0b63404687535b906a35b29aec78b0f064eca911d2230f51435e0a281e521ad4ece3db82fd25094bce3bb92f298db35cc7644cd79a3a335a9bed3a50f6a4df48d693889abb35743d24d619d8628129d1d3a31a41464e02f91929ce72e945d38e0307de0fb47394e85857e4d0a907cd1f19dd4df69d286d71eee1ed43d2870b0f6e1e8c71287a6a74b1ed438593a4a6b348f43d25325a64a1e9298bc611262d4ab650c8a1b25f3077c97c53a5a74a1eac3d792310f6e11ec95682fd0f4600d41be9359082e4afc624937d19560a3c144920f19720d9421684331d0a358403b912f23ca4cac3d353598f6a1bfc3d9532b82864caa9afc2271de5483e3db82fd2562319e80f81bb18cd4c763db81b5093a4a12956cab9133e45147d58fad25d627b44fd8fb50f6a4e943db92ad263a28bc6a78fb90f5e1e8c5a38bd7140a2e5c58f8bb50f4e26cc6c190c725d244fc51e8d8f228642ac48d92290f4a24b49ba91031f2a49346908a391b1a2b0473c8adb241e4b9c7dd92ed1f862c649af8b2b082e3f2c7fb937723e62b3469b8fe50dfe4d6291ec079044e460a98ec7af0f5611ec3d18035246206d4855931d0f4a48f403c821d18da4ecc94387b3235a1b2469a8ff9214a4afa9d9c5d50f4e34d40be8e5f21254ab63db93a50f561eb495682fd093a40f48a852ad8f464ab43db534b973a44647ec8b8b170e38b49a553a58f6a1c2c9d293b326ba4d6c99d87af0f4600d420b8c490f521ed42bb83671d5646b43d28f4d1d1a3a5475387a6a6774d6c91892870f654e668f9918b223132062bb8f4d1d1a3a542fa87a70f4a0e6c753cea7028605e4640535b8f5e4d743d19231274a4ecc9ad87a92732105c624828f0f4e15ac95b837d006a1edc2bb87b506e20d9c8d68e19267613dc7538f4f0f5215dc6898d5523ca165c6a64ea78f4a105c9039161258e05cc0ba8c81a67e44ba99dc7af0f4600d495b85770bea443c80a8d451dca18547c58e80a733) (ReplayFast.packedGroup 6 0x491a9e0c0751c21420e84187b2a69b41c49a653bf8e06461a9decb2d167d362e6b98d651b1547de8ec91f69f8701e48ee4d7b9d0e3ad49c1521f985a30a490f4fb79f6e35ea6a7cd4f1af53ee67db8fb89aff353c7dc4ddb9bb635fa6c3cddb1b0d4b9e9738fc2a0e34b9c58c52eba5ce2c5a6a1cd4325d53eae7d592ea9b1f28fc6c752e993a24ba2674c7b50f1611fc3d550a58de242929d3d3a70f6d4ed69da87b69f633ec43d64e9d9d3a1eb298cc49d2631483690687b6a043444c810533fa67e1e92755ceab0f594a2694487b6a21f1a04887532b87724caa879c48d21e53f760498fdca4bf092c92f4e1f9c3e433a66fccdf19d14b6e0a792da9da71ed476991ad20e14eee0178d2181e6064c01c8f0e9fc73f8c69053b987ce0fa46d15071a0e244846c64f1d9e3a1eca890c6d722414cb63d2914b265a1f026dfcd450e79420e07a80f72296420c6c083e726f942ce3d2914b2275483e4a18941241e42527d1cfa3174d45ee3d5850b22f532061308f46a0e33b4c3da91ad20e137366d18d52a0e3363476987a70f4635643d787b50dfe1ecc20b803526260a24147837d257e4ddc38587b70f521c3481e923120e24cac8178dcd1b5644bc82b8d131c32351497087a5044e3e14039805d190242cc72a81211b7e31ec78d50718f661ebc01a8d5906fa1ed43d5857720e215ac9c693b71f161bac83d50b3a16641ec71c8e5f1de54ede90382091e993e2e95f87af05c2105c62b8f8b201a04840b252d9851e4b626e6c1b9037644ba838d08b0a1241c26dec147028634227cacf951a414b660a392d89b770fa41f38d0c9cd739ac5d24cbd8e622e9a6d5c3091b553ac62bb85e09b5736ac8f2932a9caf288c9654d619ac24932769c7b51b1a1e9c76987a31cae3ac43d6821b041205148178e25197a36ea758c70b0f6d395e6c687ab1cae43d43d44cbd8f4a456c8504e578f6a36343d587890f5a1e8c1048ed30f4e051471287a50a16395c65e849d01464e448fe91131d6215543d287b50e1a43ea65ec6d71eed395e3da8e571da636343d587a30f4e38943d2850b0f5a0514850849d0f524e4488990710f6a082405191fd215a05fc9188cbd1b7a37349704e578dfe1eca850c6d70dda1b329dac4691b2a4b728d4c7ab0aaa15e47b24ed38f6a3b4c38587b69da73b4c3d787ad0f4e05143da849d0f4608240518035272236ec86b86ff0f65472e375907aa5c3185c9704ed38f6a3b4c3d187a70f6a38948e587a49da71c2c3db4cb388d23db27c4c6ed207541f67e9907ca307385c7cc4fe393da3e528bec6ed21f61b32653d0771ec935f637f87b29ec70a049a1531b82da1f540b54d839b064ba2839c03720e5487690e92e8a5db2bb49764d8b9716482c88c4de99d2a3bf2802cda323b949ce9399004a5e740340b55327893a4c9a707c209029a4b226b0cd61144535761be82b2a6e31e9c4d990c71f3541fe83f833aa74b1ebc20b820918924b248974cab99563c826f6c94301fa25029d7cbd71bca2c24919537f928625049bf9094a397472c28b851b1c313eb61c887c0a6fb1ecc78f87f31e314b6e05492da9b1b1ed46c6937d05fa3eb423d93af0f4a1e8c04b839b1bda48c43da93a50f524dc417e847b0f4a48e404b82c11aba1e9a9b8d03d0e1637ac96e8e4126e21e9403c833724621aec7f082270f4d4dc67a284fb1fc2089c3d34d8d8e161eda7f0c7a500f24c9471c9060a75f4e9473f93ae9a4f138c8184fad933e45147d58fad25d627b44fd8fb5140628443d487ab1d86289c7db93af0aee4df43d18ded24621ed49d282fd0dfe1ecc8798b87172e2c7c387870b0f4e349c86387a5125a40f4386839b220635dc96f921d25d227dc8d28a3f1b1e35ec7f0873d1bea2b3475a8fbf1b1a4e949be87a3275e37b417e92310f6a1bfc3d990f30e1e1e9c693870d0f4a0e6c7f093711a161cf404b8209028a088475187b3028a0824931902326f61cfc3a387ab0f521c2c36b91ad0da61b9c37790911c1e38e40ba92f31a91383e6888e8f04c61e9411092630f6640f496f8d53212603e46968e0f197611148a58ca91e3d383e8d68d1f1866498c81e87a90f5615dc6f58f6906764d4c720834f1d8a3c6c7078f8f0c5a3dd46a485cb09be37a26c6ca2f147236349048ad915de4b9c7e18a2f1d6a1cfc3a387ab0e162f5c2bb8ec314062ed436b91ad0da61b9c3778e8d136617bc7268cff12363f146c58fe715863fa456a8aeb25da2c6470f931aa5e700dc8cb4de99bd2343a6fac7a5012e10a421187dd2296354c6fa8e95230e3a329b8d3a524621e8c9be8fe10e7a1cfc3a392630f56349c3da93af0f4a025c1cd87a726e24e949be87a3275e1ed43d28097073605143d484f7207a15dc36b91ad1aaa1b4c37386ef1a5a42448498d4d02ea178c9798f62a6e31ea427b870d0e1e15dc7d886d7235a35543698f4d1d1a34b42cb86ef0dce178c74a87c31de61ddc0ba81791ec53f864cf91451f563eb497589ed13f63ed45018a110f521eac7618a271f6e349c4968d77243a4ba44fb91a5147e363c6bd8ded26fa0bf43da93a5275e1e8c37f87b30e1640f496f87a5012e0e6c38687a70aee43cc95b87391a8a4dd427b8f911fc236349049371159a3ad456c8fbd15de4b9c7e18d7d05fa1ed437f87b321e61eac385903d25be1c346a293711d6a)) (q (ReplayFast.packedGroup 6 0x3b0c4d99375195a35ec66f4fe59fca1ecc37f87b49fcb1e8c769934d0d061e9c3d681451fca1f7415f910b273a3a4c776809b02f6479479e934327253f963d3939f0f6a3b4c7f2868127222d1c88687a50de21eb433b8b1f0cfe2f5c948936d1462431c4cf8d89270a1eac50191451f5627f450890bd234e1ea44f689f7234a4d549048d6b1f6a3edc5668ad91f7644343d286f10f5a05141048cdb176a1ed437f8eb515de4b9c88d8a31218e267c6c493850f56280c8a28fab13fa284485e91a70f5227b44fb91a526aa48245668ad9221a1e943d68145082e4eac9c08b4703264dd49fe8f7ca237446c7be536d8f5e105c9b6803521ae42b48ad8d34a72344343d287ad028a1b149c8940921ae386401b8e8299b730c466d4fe587e21e9c3d681450f46082481187ab084e443466d92f7125628c4863899f269a4a446c49385140645147d589fd142242f48d387a913da27dc8d29355241235ac7da8fb7159a2b647dd891b07ee0fcc21284211da61a0c5068ec3172e19fc33b8bd725be2c7c7f287af156e3ad493d8ac125ce2b547e2938320e22cac7fb90eb0f5a43cc8a980a3042a3eb491650eb968e47cc69b90eb136608540b99375209a32b49fb8e1f23a64c8c4a091c92092030c8745323a4163f0499150eb8f4e1e8c88687a50de243aa874cd811ea53f963d387a3221a1e9437887ad07e24db401a90d721d54f9e14f93e699b730bc61990c2a8172bbc973534d8f6e19fc7695349a5463b0c3d44fc19f3a3f02976cf9b1aa24bb49a45157958639e456a92e722ae4d32769d30f1da5503e3d48fdf281d4e7e9cf87af0dae2adca0583f5176a28c43d687a7218e280c3d5899f228a3eac6b587a913da3b0c9e589fb1f6619dc340867f142235fc58f87b717ae289c4d9849d2522469c4dd937522864e149268cad26aa2b0c73c8adb1af63eec9738cdb19bf41c45958ff71f962d1c8f98d370f662e1c8c591191716474c70f8b97269a2e945d383ed07de1e8c51890c7133e389484a892b12363e6a9cfd40b0f5a4f2c33f87b7093a502ca0386ff0f69455e9c1915725d9501e3d393cb0cfe1edc3d984170f5a2014a0387a29b8f3ad455c54078f5a05141048e2527021e940b986f1280e371aa07cec32545336e3a186071e02336c721540b94621e9c863899f252236249c287ab140645147d589fd142242f48d3940b0cfa4dd49269355241232b45618e791ad63ed47db8adb1f764b9c3d489b30cfe2f5c3db8677163e1cec5da87ad028a1ed4a0787b50dfe4e7c3d387b3082e4eac3d1540f8f5e2adc6bd907116563f2c7fb86ff0f662e1c7e7940f168e1b0466f87dd1fca1e8a66fcb970f6a1eac3d6814527ee387c3d18d65041244349c880a32812337c8c587a523fa435c8748b9d005e333c7ec8e7327413f963d6939120ea4e72a07c7af156e35ec8388677163e2cac7e58ff71f9e2e5c33f8bd70f4e280c3d591f323163b245ce91d31fb24e8433b8b1f1c3e1ea476189ed0f462e945d383ef07da2adc51890c7133e443484a892b12363e6a9cfc7ab14061e9c39d940b14624a449ba8cad176a431c4cf8d89270a49349aa8ac3228a3eac4fe8a11217a469c9048e7915b635ac7da8fb71f764b9c9cf86ff0f694e7e5a3867f0f6e1e9c9cf87a70f66503c3d1539f8f66105c33f8bd70cee2c7c3d68145159a2b549cf8fe5157250343788f7d0f46064c9c0540f8fba105c3d68e0f26da06fc6e1939ca81b1e9488687a2a73f2e1c3d98b970f6a4bb48388b2b1f963fdc9cf4f7d970e1ecc5cb87b51efa2e945d38e730e6e333481c540b8e763b4aa04c7ad014642b29d5c7ad028a4eaa9b6d36d0f59337e8898cdf272234d2875d15321d6501e8ad8d34a1d30884874905b0f4950169ba8caca8071ebc55b8eb515822bbc9738f7ca47f41348b1923ea803126c33f87b6a73b442c9ce53ff8d8a3a329feccad15854fee1499342a7f33b346d953f7959a3ad498f525198c649429facd7b269943369a68f9127064b2c86653f3851a4c22938ce1f24e14fc64fb91a49b234cfc684539f9f9a47cc8c58ec9173a474c7ec8e1f20f23fa49cf8bac995b280c65687aa9bb7376c6c84f898a3a3e22708c06f1c214fbe72f8e391d514fb67478c7ca7cf0a749f35221853a0dc47479220a7d734b49864f1b8f66048478d8c7902d54fa688985851ed54f367e78b271fa64f329abd3571751430697b919521814f7e17e93dea7cf1eb47479390a68f4d1c4a153e59b1e3eda6aec0351ab94f8e6e8861724714f866d792e4a7bf0e6c8bb53dd8de217d482d90389c2b147470a50399b5e40e42708db2a7b72cec6b24c7d812a31f28f0c09723c138c69048ad899af335c7184f8583763e129ecc21124b54f5e3798d2aa2ef11ec8bb50d9a61e3b4a9a4d0711c3e4d2293ac7ab08f606e493a4c7f8aee41dc7ba4d759f3235829e0c7a501224f0296bc7af051a4b5a6c3cd871ae948ce56c8fbb0f5e37e49198c7f21b24b2a9ead1a526a933be4a18cef128131f6104814518f932ae3d7841319554f4e6bb8f9ea7a32b649e7caef25d5449e3d68145224d3cb601a837d1e593a8e7478ea2a093250c8248940a79b41e459d939ba7362eb2927d38325da493c7f29199254532b63d489ed1d8632b29e5c3f51da54f2655b8d7aa78f0bbc69e8336a78b0fd476953c38dd6) (ReplayFast.packedGroup 6 0x3d56918934d1da61a04a03867d1a8a1eac3d38fe50f5215dc7aa86c5276e19dc9d8839b012e1ecc8798ec31406267c8a28fab1c5227b44fd8a11144e1a0c3b78cb10e7a1cfc3a38b1f17ae440c6b58fb3170e2ed486387b5172e349c3878e19125a37d46bb8acd1b123ad49c289f7234a363c7db8fbf1ece34441cd86c10f564c2431482890ca2192c9f686110e4a1c9c71c84df27fe41dc74a93eb1ec93d9e55b914315b22bbc9738f671d6a2b343d58ec31406267c8a28fab13da27ec5088a271ad63ecc863892d1aee36249c289f7234a363c7db8fbf22862b6457792e7172e15dc9db8e950bde17dc8aa89b326ea39347c88fc525962b0456a938320e22cac59f8fcf18da26cc4f690c7133e051466d8e6b1fa641e45d68b9d2316359470f93f712363e5a636ca2f195a4fdc48d8e1f1f3a31b27b3ce8d202e088448d8cdb2046455495a92f71cd63e447e292cb15822b549c1907116562cfc7e78fd320f22eb45ce918b1aca387c9fb89b31f2d3d565a387ab0f4e3f943d48a03133e501c918934d1da61a0433e8d451c5227b439e873f0e8e19dc58f876f17ae4ec48818b870d062ed486387b5172e3d5470c91ad125a34d46bb8d89270a27dc8d28f6724624d347698681280e19f46a287a71fca1ea43da91ad1c3224b45cb876f0e7a1cfc3a38677163e2f5c9d89103170e2ed486386311a92191c9a04f67956e3d9c761899f228a3eac4fd8a11144e363c8a18d6b1f663edc6889103218e3a148df93ed1f7a28bc48d935513664bb27b3c7ab1d86280c4cf91451f5627b44fd8a11144e363c55b91431ad63ecc7db8577159a3ad437386ef1f7e2b64848891b256a3e449658f6728054bb65608e791d724b9c97653418c522b8c3d58ec31406267c8a28fab13da27ec5088a271ad63ecc6bb8d89270a27dc8d28d8f1f6e15dc56686e70dde3efc84889b326ea3e4448d92cb1f2e48248ab8f67974e33fc390871d0bde3d9a9d8c7a50f523b4c9d88ed30cee1e9469387b4a7633cf4963c7af18920a2401a9231269a1eac2fa87a71fca1ea42bb87b31da619f4340851d1a8a405480b8e8d258e4ec49d24f3da4624d343d2884f0a3a4b4a693cfe51da61a0ca039231269a1eac2bb876f0f663d5487985f50f4e19f4340851d27ae1b046a2938d202a405c714873d27fe38648118cb10e8e34449678d27084610a41cc93fb1d1e4d74102933b02f6085468f8f3d245a432c68482bd26813d563d585f50cfa1a04427851d27ae3514365873d1c321ba43a3873f259e1ea484885770bc2178c3e187770f023d9c99d87211ea9501e1f894070f661bfc3da5407a80e3f941d887a7278a4c3c34192df0f5e109421087ff07ee1e8c828803507060e3c99c87c0a76308249c081bf1c6a4ec2a03d4070f660fcc9e287a9261e1a0c658910b0f461e9c21383f707e648c49a687ab0aee3f9498786830f6a19f434086c10d8a35149db938d1d5217d49eb93dd0bc21c3c68085e30bce35bc3c084e31d4d3aa6879842508421ffc3d2839b208a420c8ee922d06ee01d40c8932d02da38e408f8ea91ba247da885cb870f4e109c75a8acd0f561ea47618a03133e45147d589ed13f628445138d6b1f66431c48d92911b124e144fb91a51b1e3edc7df87a307ee0fcc9e28bd71fca4c3c3418b970ffe48c49a68b470cee495458f87a5125a440c8ec92b51f224b2c9048ad915de4b9c88587a7084e3ad456687ab0f523b0c501899f228a3eac4f689fb1422289c6b58fb3218e246c9488d89270a27dc8d28d8f1f6e3efc3d19231269a49543d29103125a4ad47c892cb24122b6457792e7261e19dc58f8b47170e0fdc1f993c517ae15dc3418b970f6a1ffc01a8f1b22da3d1c1318da319be28bc65689b315863f9c56a8fe927062c5470f9071165a474c7e58ff717163f348f98b9b23162e747ec90df217e445c6b18ba9174a2e9c39b91711fe23fac58486950d2e381c91f8329065a05cc0ba930ca2db1e9c3ff83f30f4600d478d84271d6a2b343d587a91d86280c4cf91451f5627b44fd8a11144e35ac7d990c712364a446c4938513ee46946c78fb71f7e48c49a692550f4a440c49692b51f224b2c9048ad915de4b9c1fb91d91fca4c3c33e86811a8a19dc58f8b47170e4f145eb8577172e1ed4212842127da28bc6568ac315aa4e0c8388b2b1f963fdc7e691f323162e747ec916d22b646449db92c8a2db26cc7f38fe91c3e474c5c58b9b21be445c6b18ba9174a2e9c39b83ed22e245b468d85b709f64bf4861516d970e1e8c5cb8e1f23a62e2c85f8b9b21be3fc488b8feb1ac62c245d4838727b245b48419294a2172adc5608ad5270641c45958fcb1fee3f348f9918b173a3f64885820927da088404a90231e8e37441318da326f64fbc697510b9d6a2b343d489ed218e267c9488d89270a27dc8d287ab1d86280c95a8f9125962b0456a93830cee2c7c5178cad27ee387c8e990bf13663f02a03c6ff0f69337e3d29381044202540ba8d2ea7bb1eac2bb93dca78b19fc9874fe5a4261ed29cfc7a3123635e29a6c7a7269a4e7c3d68fe5093612749e28bb50cfe19dc5eb8b1f250e337c9cf87ad269a3f9424d849d250e501a66fc7af156e28c4863899f252236249c287ab140645147d589fd142242f48d387a913da27dc8d2935524122b0473c8d6b1f6a3edc56d8fbb25ce))) (q (q (ReplayFast.packedGroup 6 0x3cf681e839905fa1ea482984270ac63cf421387a90bca0bf482c851d1cf60e6482987b526520ffc3d18ed32042379c0a48e2f040e079c87792c124593cf63d280431e7a1ed48f082fd20b217940ad930702ae056c3d280430ac60e6435e8efd0f463a54984933f23bd478683383fd08060f243d191e1012e0ddc38592df1ed211dc9964f3d8f524ca43da4cada0ae0df41ba4e7b87fa056c98353298f661d143bd854f1df1478e29091e2a7eb1bb428e86c69cf31bb428e8d34a6433a649904cb982be32e2965c7af058e197484ed09d0f5d385e69c8cd8a7971e948a587c1043237fa8efc7af0086414c213839d23be321c7a1882f2795477e3d78d090e96057c8ef8f24a7971ebc21393cb1e8137f68639384a64b1e94021822726493d0e7a187ae9af317bc77e537781ee348a7adcf5b1eca211c3d54f43858e19747a1511da23a342a777c4770f81420e0848f0e9d331ebc4278e991add4b0623b92c0a71b38e40218ee6a34b17949418f4c9b9b1e946358dcc9933324464c82c6a64b1e941d09324997b32f45d24d9184a23b6465cc1571a114f2e021839d0cba0b1a6bac9ed13ee35d43d44ef790b23bda742c7a5012e1e941138079073630f2769cf4d106e3bf27fdc1f71ff543665118d8ea69b4d343d44dbb9286250407e8dba9fcb105c6be534da4624d343d38fe50f6a109c3d590d91da63a1424e85770e1e4f2c3418cb907321f740bb81470296050c81e8cf327f63ec46c84cb99972498c6798f5499731e8c7428fe5073248c49a687a70f6a1bfc3d987ab1da6436424e848d0aee1c3c9e584230fba1a0c65c91a5271a40f467993fb1f621e9484193c124a63a540b98efd22c2481c0148eef02d946962b58d6e9d0b27b4918934d21b21e9c7f287b50e1e4f2c3b78bd70d0619dc33e8681109e38a48d68d6f163e1bfc3d98b87084e48c46a2873d24c61b2c72f8d11168e1eac7618a03133e45147d589fb1422289c6b58fb30aee2e5c3da8bb50fba431c8df92911d0a4b4c3238d890f4a24b46a4938513ee1e8c48d91a526ee4edc6bc91031b1e18c46fe8e171f6e2adc7c8914325963ef45608e7925ce4fd40bb814326524c329facec3218e267c66d89b31ce63e5c9fa4fe5a7963b4c918934d07ea3f943d18e7b0f5e1ecc20b8ed3195a0dbc6244cad9cf62ae43d587a721b21ebc3d984170f523b0c501899f228a3eac4f689fb1422289c8638ed32796213c9488d89270a27dc8d28d8f228635ac7d98fb9159a2b647dd83f524624d3433e86811a8a1cf433b8b1f1c522e1c3b78bd719721ed465691ad1e7a0514247938125a606548418cde9cf71e8c918934d27963b4c1fa8e7b24c633cc7aa4e7ba4624d349e58ed307ea39ec7f287b29cf71eac3d48ec31406267c8a28fab13da27ec5088a271ad63ecc918934d0aee3ad486c93cb1da60fd43b78bd7176a2b3465c87a7218e19dc33e86811c523f9458f8f551a8a2e1c3a3873f1cf61274246836306e61b149ff8a2f1d564ae42f785f7234e1e9449689b31c9a3edc881891b13764b447f38fbf1fbe3e549c2924d1fd24b2c56192091cf22b5497393831f8a41c470f8b2b1fee35947e7918b22322e2c6b98feb1f3a2c2455b92a11c7632a48414e7ba4624d3476983f527963f945c386810cfa35147aa8677163e213c3d587a91d86280c4cf91451f5627b44fd8a11144e35ac7d98eb521b21dbc5eb8acd0f4e431c9488d89270a27dc8d28d8f1f6e3efc73d848f195939ee5668eb50f561ea47618a03133e45147d589ed13f628445138d6b1f661e9c8638ed321b24f2c9488d89270a27dc8d28d8f1f6e3efc918934d168e0fd47f28b870cee2c7c3b78bd7197239ec3d38ed321b24f2c4279231269a0fd433e8f551fca2e1c33b8b1f0ede2f5c5da8cb9028a07dc5668eb50f561ea47618a03133e45147d589ed13f628445138d6b1f66431c9488d89270a27dc8d28d8f1f6e3efc92a87a5220624b45a3873f0e8e15dc3da8b97235a1b2c9a08e5f156e3b848a18ad912362bbc95a92e7219939ee51784a126aa128c9048e7b145e2ed45669231172e10b47309404995b1eac3d48ec31406267c8a28fab13da27ec5088a271b1e28bc9aa920925222d1c3da91ad0d961b9c3778caca80b50148ab4dbba39a36ec9a350d9a79619fc3db53cba7963b4e769867721b14f468a193d0a80f16ec6f84ed39da648c49a694071b1a498c6798f558d02351439e4ed38f4648c49a694071da63d547f2c67d0d024a1e6a292869eab3d549bb87b524624d347f294071da63d543d780350ede2b349d887ab0f4e1ea42bb87b30d0645548798c49012e4b641be839b051232ac9f6867d0d024b1c36086c51a8a1c3c9db8e2927fe3d346b78cb11d2a38ec8a58f8b08ee194432592ff0c221c9439384df194d45565cb87b524621dbc5eb8ab91406267c8a28fab1ad61eac7618fb30f661ebc4f689fb1422289c7dc80350aee2e1c5da90c7168e19dc33e8681109e2c7c6a292910e1e1cf47148d89230e4e149698d35276e27dc72f86e70dde46946c7914315b23eec6568145012a088466d9023232e45540ca93751cd63e4491992cb16124ebc1c393d9254232ec63a4ca79a5a329a656cb970f6a1eac2bb8bb5145e3d349aa93750bc6179c6568cff22ad37d601a837d1e55349e8a587c1043203ba6f8cdf10f55) (ReplayFast.packedGroup 6 0x1eac36485e5234215dc8ef86030c824272917c7b70cfe3bda758c5710ade3c02994cde7052e0a143d787a90f46179414a829b0d0619fc33e868120864ca46f386810cfa410c3d487a30bca0a5414d857723be05248e38eb10bc2126c74787a51d2a02541048204a6531eac992901f0a3a126c76891a5198a4ca28efc51d23be14743d280430a42456c8219187245e345487651df87421e92876c0751dbd379e6f387b70f521ed433f8ef69bcf1e8c6f390ed0f5215dc99287aaa1db43b46f3911323be0ec4990842727d21a0c28e82fd0f5217942bb87ab1cf21ebc79e84050ac6317c1fe82cb059e0b24249849b0916112c8bc8ed100563a546cd81291ca539e636b8f76a7d3379c88991df07624c843d485e50aee16049f487ab0a3a416424c849b091639e4947856121ed39e63d78f3d080a158c62f8e791da20b2c16782c91d2a11ec72981271b2601c49b98f0aa1db055c0af8d9b1bce43b466f87af2642477c2028c5f05920b3c69f815702b6057c6f39113076214743d485e50aee3b4474a91b31cf2477c6f387a90762126482c51b3a36639c2876c7a90aee4c943d553e98aee1eac249847927d1337e0ab815f1b3634fc0ad8de723be337c87b87a90aee4c943d550f78762147476887a90b024ca424c905899bf17943d44de78f46379c3d287a90bca337c8ad8095260d337e2b18cdf0f5217948ef83b1084e43dc66f90ed0f5217948108de70f4a010c3a58de91bce0e843d24de9a45e37a406c8f431b9943de3d7840507fa126c8b98f4d0a4238643da4f438dae010c21391b1064e0b1c1648f430c06461c87b8d151b35337e876815f02ae366a876c7a90bca477c1d8842721da1ebc202856319be456c7fd8e7a99bf43b43d7932123be101462f82cf0592109c1d885631e7a1ea42f28de70f4a010c66f93cb21da1ebc99091df080a317c1d885631e7a1ea42f28de719be478474a92cb05960b3c16484050f4a010c1d88427074e0adc7a38cb91bfe490c6c0819918d23c429e5c3fd0926126c2458efd1d2a4f2c6388d3b1b463d1c15b8de8a7970b2c3d2804308c236049e5914b189e364c6c8819927fe3c72627cc4f190a3a7a69dc7a52006010c2138c711a7637fc6308d0898d331bc6348f1c9bff1e946d18d0d00ce37fa876c7a90bca40846f387a521da456c04a91731c8543b63d485e52042379c3d2804319be477c990842721da38bc87687a90bca379c8ef83b1264234fc9654e2f8ac648bc6f48e2f01ea03dc06c93c31b9a09941638c9d05a60cec23b8d809c5f1e9402183b1084e48bc6f480f501ee03646388da31c5e09941638c9d193e0cec78f847308ee438a6e6c7a50086109c6e653c38cee4f0a638cd911e3231c49ffcc6903194b2e3d2804326864b2a876cde707421e92920d2411e7d390e7a6855d1ade390a717c6772785364663c8c6f031940866f387a50086158c1ce80970f5217946f490211bce1e948ef8563073a1ea42f283b100864c849fd92caa04348bc06c82fd23be0ec424c842720ce1e9407a8097073a4b0491687b50e164b7a917d093245d379e28e8de709361ea42f293069bcf379c28e91df0762109c2b187a90bca3ac473d90210f5610143d78d912711379e28e91df0762109c24c856305fa1ea42f281491d62379c76990210bc2419c3d58e2f1d2a43b410392c1073248b2751c2211d4537a63d28043239e37a46a94cdf8ac6337a721c6d70d91337e3d485e519be126c7a6852122e6390a66fd1df076241aa70bce951c2d4a6e94d90bea3bf1ed437f87b29d6317d475852c38a3a4b0a9fdc2fb27f5364633f8f7a9e7b10041668c5e9cdb049c6864f4380860e847a15257a1f2342273ec4f71cf948de11492c09d7b010c75e50dba122436a8d0c28523421b42645c6431a91500628587aaa23f152c63f5321a6421edc3da867f0f523bde3db85850ee63bda644c19d1a1948be6f48ef2a643158c9908285052e48bc1d887a90f5e1e8c36b85e519124c9428e911f222616142c08f7726523dec24d8ed0a23f0a5c28e83b1050a1ebc36b8f771da6447c341940122a132263d485e52642322414b82850f5e1e8c3d58577084e322c3d2804307424b2c82986d7213a34a491b809524ae34b43da8e6d0c8237c42e98d34a46f1e941d087ab0aee179477e8e950bde17dc9868cd91a5a34e43da92371ba5487e08e8125243d4b2e3d291e119723a5403a930c991715dc28e85f50bc148be3d787a90f661dec3a7922f0f694c862b1842726421e9402183a119164b2c64c8f3d09361ea46c885770f564c943d14d918f4a0e8402185e5084e3bf47fd87a31d2a4c3403a8cb91b994b2e8298c8704a24b2a645c7b30ac64c843d48c8b0aee1eac99287a299173cf424d87a90bca3d343da8705277d4c8628e8f3d093243ba8d9c7ab08f601dc6d091b3024e4dcc68653299a6a4a3c29a903ea1df1bc469a4f3da07a3cf43d4905321de109c79e87a920a61ed499493212226161482c8f6d19160c0c1e48cb907f94c8628e85630bca39ec40683c90f5e4e2488f930720421a0c8fa50efa1de1ed4990815f02ae36446cd90589b231e941d080430ac617948f08e951b2201d498687a29b23057c82984271972364464392caa643414c21383fd249620343d786d719924c82965c7af0dae4b2a8f0c15b1df943be3d493290f69)) (q (ReplayFast.packedGroup 6 0x28c04a8c9d0f4945563d893b188d24412721c7b100c6390a6c6cd0d201a00bc8cb5347841a0812927cad52706493c571515793da3e648ccd29126e94aee95d9198a80b2e7473ccfd51cf148565ce9214a08f126c3d6851d208d40663d390191d41433661b92caa0c3025c8ad86c6a68747946848d9b04a24d0a982cd6f26f1466676191990f56346494b8d0c9bd337a49829114a5cb140c35386a29c27416c6808e1325c94f763d593dd0bea3402613c09f0056309a750c7a71d421f746eb4db18f5a3f462b18e2ea3f71c3474b8e2ea0831eb488990411da53d163d2850b0dda17d428e8eea9a673a3c22f4ed598ae3b5478253b9a772452a9f8c1b50f5227b49f85011841a3d4a94ac7a301e24a529c0c145270141be8378daea59b1eac5018ec325994ad63db8e8f1bdd484e1bd92caa76b00e46975239853e4762647cc8f0f69454621084250f813a6e76f8e9a9e63196c6d94c8f8a42148c70c50ff84420bbc24d839b244243fa616c18f024205c2633c7a51bfe342476e8da29c6f1ecc1298e36a10f3dfc68450b18cb642c276ec7a7028e089c01e8edc9afb498c71784051af93b9e26984df1a9150063d28e9504365004773524fa706493c3318ae09bb3381459d53459d2a08849e14f55864a4c3281fc561207d314605a80bb1eb13bd63d2847b00f2089c64a8ef518a23432965c7a31b464b2c6864eef88e63bba677c121031e4c6a668ccd319a2440c67787a49a87350c4e28fab228a267c40089c69d131ec43d187af070e1b8a8f6c7b105e61a32713c7b31c4e1d5a79bcf370f453f9e7f387a6a02f17d480b5221853e4882997cd45265d309e61391ec9ae335c47444cf399e63d5263fcc7f0f51379e6f387a6a24319dc8904df59bea1e8a90fcc25243d4f661c593d89e5b3cb43d153d78bf24f5a6f9c7b71be63daa9e1d3c30f59321617c8c84a11b02448464f6f80c63dba878c303037e026c87850d18422434284ece952139471e8e387aca10b0a648424ed39da61eb287cc29b21f144a633d91289a97352c5994c3b986630bc86e4c39987230d486e50b5a16a1c2c3da50b5a16a0dbc95887b30dfe1ed28b3c21122cd42d63d3836706de0dac1b890b51a2230ec14787af268a1ed43d38dd9210e1c2c3db4dd99bb21c2c3db50b5a16a1e9c1b3836f06d60dc46338d17185a0a4c6468289191e1ebc79891510e161ed28a8c7b722a211ec3d692390de214743da86ff0e1e1ecc9da87b11cfe1a046b78d4509c641729a2d3450f49421e3878ef30f6211ec6f54ef39ade39fa82ececd20b948e679887a500f2089c91c8ef31c724a3c3da4f318ec21ed27e1cfc30f49319e1b7836b18ce1c2c3da4c6798ce1eda85ac7a706de0dc414e829f216a0a7c14e836f06d63cc481e901ea16b1eb485a90869e633cc482792130f693cc63d38f31256a1ecc1da9010a56b1c043da4f31851a1ebc14b87a706ce0dac1b88ffd1a2601dc79892b526be38e43d18f7f1a661ec43d485850ee63d148fd8fd10a4636c43da4fd18f4e1e941138fd122423bec35d923120c147ee674847b23f54ad6378851d1fa21ec47bf87a2a6831ebc0199340a7934f243d74ee18f5a179482c8f4ca34b1eb42b191a4a6830b3c7824e1d9a3a387292acce11a1d410e82191a49953474c94d4e3b876241aa90ac7b3170a48527f9cb97171a3fcc5cd8baf25f5493662e8c551e11352e59a90c51a9548565c587b5172e38b490a5139878e04841e28f3918b2452279bc7b106f6017c7ef8f291e6e316c89c4ff581e23fd27efc7b106f6017c7ac52e18ec24b8278cc2531e313e2633b8f889fcf386c750803b1cd94ae60188f20987f3a8461f8cd8993b14743788d34a7873b444228e8c9c5f215c39e4e4386863cda719ce331a11321602f8f84a7ff17d43b293d6a63b1edc17e931c9b23381459f4e7d9cfa1ea2627cc2d184e366c23d83309a77397c1cd86ca98e31aac35787c29e23374430b83349daf1e9407b83971dad3a2674493549df7397c37583369d1737047458efa98d334241298f3e9bff1e948c88d09007a34ba620cc411a1932e671c8648a597018c79452579dbe495a815c7a7205636e2846c067211947863d9840724d349a43d950bba1761e92708c7a501e238429e5c05f1e5139ee02f8d089ca7049c7295193a32247648c98d089c7b316471e4dcd9d2a4052815c12720553d0e3d685e30bde3d3a6f4c7ab0bea4452810c7a70292109c6f34e718f4a1eac03c82271d9e30f2868c38b21a146ce42b873c98a3316c62883369c471eb41048e22a3db45048f64d3f8d961e8c03191809bfb3ea43d389b3137637f266fc9f7227e284c85e50f7986a30bc0378db9066d4a3e37586170c9145e6903911303d23d3279ecd0b21f640fa7b7c34300de03c47b74d619c4e1d2c0b64e89a5223ea44dd938513f23a246b087a89cf32eb49f4ce49222d3d166e0805f1e894cce3d280f126654c865028f949f473e8c5d2535f8f4a01cc9af50ed84ae40329fbcab727ed322616d8f12a02f15dc80b50dd938a271c3d390dd1911427669685311de531ee63d8c6f1e113b3e3d581271d9d477e03c8c94988b41347728c44a34336e479c5329866e397c3244de7832600ec70d52939b72406494950d1882a4342917d03d0f521ed49178de7050a1ea414b87af0f461b5c9948f77264a) (ReplayFast.packedGroup 6 0x482c9a5515f8f4a089c8af4f7d8f620bac8824cf7a01a0d1c1a69224a71b27b47c951898f4e08848c44ddda0a60a8c3d784d71bb93af675e938c99eb33d467b8efea27f3e6489f50eb893234d26adc0431ab54f9637586890d8d35d61bb932ca2934a849209148a75739ac7ea8fa51bb647e47248bad172e2e729baca0d21b135de6bb92e913664f4a741cd6b1f323ed488d8e829f7735ac7cc8fb5227e3a0a633cc670f4d34c69fe8d30a5d72bc4975507195e241c2973caf125cd3fa657790709aa335447f45209a4123eea9a4d20915b5450e8a18fba9b1f28946c75355944a4d527d5cfab13f53e667d589fc9ad73eac6b55125a24a3e627c8d1251f21362689289f8a5234a446c44d779aee362276ec0931db936360a28d8ca79730ac9e54c6f850a31ba9a1cdc326854f9e40a93e69b5b18446d651e9837e47a26f0cde10f4d45fe8bf92a8a4570a749154d9f9b3e1edaa01d4030f49449e89387aca46f10a491b4f6785d63d9a7facff50f4550061109400a08306d48204c27850e309a723c7b708f606ec1818e46a21748c4885521d9c8e1eda92dc38524b5487e0aa921ea27b333c89e4fa99a263862856d0ad25223ea47d5921d26924dd49d58d7527c942b63d390ad21d61edc7be8ab91bfa158c3a581b51ed6401c24d91b30f6937f66fe92c30f5537f648d92911f523eac6fe915325a24eaa8a9c91b25223ea47d58dfd26924f949688d74a17b1b5c6b78e14a15b246c6a792911bfa28bc9488fa91f5642b42bb91990bca158c7694d4f945e4a447d48fab1bfa4d246a791a725a24eaa9c3cd3d1abd42b69a490aca7e712649f952d193661e9c3d2892d22064b426a1ca2f1366350c3d58a03270e4a446a78dfd217943ae38587b4a4f7360c4d98d4327564a449ba51999366350c6c19349145e353c8d39199275548f61cd923ca15b353c85691a69d07469c6a750bda17a469a856c9fd227d3df67be89b31a853df66b589ed13f63ed47dc8f7d19bd3c960158159051e3c927bed2911bf94ff66bb8fa8a75727f44fc8eb6a2371eac5018ec318b94db612a8c5ea69335ac4fe8fb4985b105c61650bd93fa284485e525585da49529c3ca030f5635ac7d98fb51d8627bc4fd5195a32a06a40d593869b2f0a3c6cb535ba6b6384a796c2091e593e4e7c99348a7ef4fdc3d74fff959a2b548ac4d9786f60a2401a8d9699731e941138cb89d3f1e8c74f8fff1ea14bc63d7825525e23aba990cdd30f861d7432851e1a3c2495a9a4d349264132262118c88a1db1ecc08f814324d243b498d4c698f6611a4677814723ca31a2886c11f26354e769ce87b0a72333bc6d1539385ca45a29cec33f230945a610c822b19f13b2e3d78eff1d96414c8b44d41884a350290ccfed24313d9e1bd8f669e333c643d9534f8f561e9403c821d269e30f2742c2fd1d094fbe1f193b8a5fb3b54090900ea47f1eac03c82271d9e3ef46d18ea91a194a5e3d2839b1ce1428e4d98d431ad6360c4fe8fb525224dd44fc8eb7234e3edc7df92e715de2b649048d7526a946863d882ef23413e569518f9521464a5a6eccb0b0f623fb46ec53cb8f46415c9e552338aee178c9194ce399c619228b8c7ab0aee17d482d5159a2b24e0a90bc7b705fa12647b451b7a36e485c3db51eb871e08448f551e9985630a424e91e8a5031e249404fcb86b60d5c912516d851a12641fe4de1808637828d5c9432356250278dd15b1ed63a3289eccd5227946263d38043231147de12a8d0c9d4f462ca025215972e3f4c90a4ea9807203ba780d0531e0133ae3d3814519d5391e72388251b89442e71c82c50c9132e63d2940319724c3299cce5f0de24c32639cc730f554b0621492c09f7b1eac0388c531e15352e67587a6989f313c80e50658f52160c8324e1d9c3a352a638cc711665496e105848f0836496a7ddcfbb1f7a4af456c505193da337a966d291243a4dd49664c9b8de2185432453519a12366c9a84c4f874201e41338c4ea4bb098c92e8c9b1ef13e7e9488f9ea61f444c4028f4ea78b123424a87c0a807010c1ce930ca5db0f0c1e3931aa12f03c403780eea7e31eb451893f126a93b763d3803d1dba089c03c90969923324464d833aa0f326ec9c252479ade491a636d1a71b1e4fc451752cd8f5227b46ba9355259a06d45174cf98f6234f479c534fa69e1eaa682cd0519f2340c3e153eb85163d1a6cfc4991b3d3d9e85a904499ff17dc8484f778d060bf47bb4ed59e563aec76a5127836a449a91bc495246d3be677c87b2a4571ebc1be922a988b3cac62b8c4498eb4e1c10790c0997711a438587b69eaf1ed442b8f56a75f1eb42fa8f4e98bb2844513538f959a3ad49c74c5398a6317419b52338bde1782653c1251bad4956133902699d7049c0c78ea09ed732ac3d986ff0f6937ce6f98f6b0f621a0c9234f3189c23cc27a2c7a50a1617d47a24ce399c619427a2cf450dda33ac92a4cf18f5617d42858cf09903092c64051378d9621443644c7198e22cd2655ccab226e1edc1db83b91c6a1e8a89bc70b0f694a5e94b920e987f1e9c6dc8c3f007210948169136996732cc3db52ff8e963f42655ccab0f6207dc0f992ff0f6e11a47b652ff8e161ed2639c12718e540263d78387006a4022637c405084e0ff263ccc7918de3a827c5c25327f532c60c7904ca58f093492e4cab8f46))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c5668bb526c6395c5608ad527062c4c9cc93f713663e5a6a1cfff0f561ed43d886ff0f6632ac5c3899f228a32744968d771f32446c3d28221161205148638b471d86280c566947917ae2ed458f87a312364e7c8569103276a30b46c492f713da28349b190d91cae4824a448df916563f1459f8fcd23e6462c88c8b8b23a62cec5938b13263226cc7cb4fff945e267c8a287ab1b063e6488d91a71ffe38146a18ec3140651e45eb8bb528ee1bfc3da5477970e26cc51790c7133e2d1c5668b1f0f46246c7cf89ed283a4d8c9048e3125462b0c98c8ad525ce41c47e28b2b1f9a2cfc8f9918b22322e2c8e990cf1c3e32743d2892d220651dc7594fff8f561ed44d98a2f133e45148638b47140651e45eb8bb5163e1ec45848c9d0f4a24b46bb8f991d06446c8d393d326ca4f5490494891bf22cac7e487a31236440ca078ac31ffe2c4c7fb91f31a6e335464e892d0f4a28bc5a38ec3176a1bfca434cd5a7ee1bfc9cc54879366431c4cf8acd0f46246c881940f13da4c6458994872731333e2f28ccf19aa447a9d1c9b3274552265668e3128c9521ea3b8d66a90b01c41a18d5ea907309c3d8838705de4d0c620d21f22a9421e8428f8b2656407484354179b26505c6865313806a105c1289312a6530e6413292c71aad3c46788932898931ebc62490b506fa00d47828ebb188152063d282270f464ed403c8d0d187a51fc7b781d903c20e8c884547f8f461e949da92caa8fb4cac6cd4e79973a439c73c4ea7972e3a9aa3dcfdd268551e638587b49d47246c9488f9f26ca4f543d187ab1d86280c3d2892d220650f4a078ffea6332b0c56a91589e4b08240a28f2526320a247514c2d841200d461654779b8e4bba6bcc5e31af151d66969350a6e71eac038937326a206ec78654738f4600d41be82510242415c76a5471a0524132939c7af082e33bc3d8825920120dec17591051fbe49ca97ec7a30f5e0df401a90b525f951be3d1837d006a105c9649057188949fe829927ea27b286c89e8a18a8db333466791d6a8d730bc618927ca71b4e345614f3b9e763144a34c0b72099519e3d58a031d86516aa32d3cf1b8e5102a1ed43d1585518e703876119d24f72a30cab727923a1c838545fa89a42746b6545da7ee3faaa2dc9ed1f2d516628e93ae98db1ec41778387006a105c79a8cdb252541467cc905118d9359e4d9891b0f463e7c9b89363239a33446b3533da3e62f5c99e4fdd828e3f72962c3cf25893e5648d8f9f0f464d8c7ca5087a0ae421aa2bc6ff0f6951563a28db0a57f1ebc01a838704b2402440992bea6d7493c9b55453a8964582a28cd63222e1c2c5eb4d8594064d8c4d98d84a3ff467c8ff53e58a424f92890d187224146968b991a49b5736ac942523da47a1e9281dcd6f20754d563d587831c2547fe8ff8d0aa307460c9aa544f9ac24dbaa26c7ab0f123402959d1130b0a4acaa25c14502964f0aa11ca05284537f63d78283059e37f2a24d0851b5531be0a48c6ea6bf4cac9af8d08a87b50f49514e538ac64f0a6c7cd8f1d864362781c70b1c524a9a6c7d3651b1d38ee14b84991c754d063d784170f564d047818d0d05960b347294fcb8f620de47e5544799424df262dcc5b1bc546365cb918c9b1f2814506943d1b1d511612c846918b1510e3d8838700be50c2a20cac125d53f2e3d8825908d23cd462c8fcaa8474d94a114ed3829605147694fa99a2e3512624c7af216a31248128fa920253e2e1db8f8aa87f47cc8e9918b24294bae9a492ea994f063c653518d9fa64632a1ec9ed26c53bd63ad87410e79375e1f087c0a2bf457c249848b0f4a0bbc8bb8341067a40b46db8dd722a2049c07d8ef4a5e746dc3694f278f5e105c75d8f2704a2342408f92f2a8771ed483b85990b2a33fc3978f56a87318fc3655437877249a2a1acda707f93cd63d8825908d23cd2a19d3b7201d50c63d8825908d23d62a17c5f70bde40d2a16ccab22b64c1aa08c7a90aee16ec7ba4f1f8f66479478f4c47988e324ca08542b9ff20dec36854298dfe1ed2a13d2630e79509658993989d831264760518da31a4fa2a11ca0d26a9508635d9276a83f2c4c90ccfed24322d046b28fcf1d4d4e665c392191fda474c5a08b8b2731507651787a7218e360c9b2915726a9506e2038cee9d5336e46d18ea8a51f1d8494751759cbe1bc437591751929477e64e93111a6a1e9472f91de9a1f3b9c68754198a3a0dec7fc92d2a82f064c01d8f0ea82b11cc2318f70a39f3dac8e7541388d24b72637c3b118dd5046199881d067137663d2822124a54d1e2479346a7631ec42038cef276140163d2839b20093ace8d58f9a984b309480e8eb29a6711a46995219a4323762a06cb13162a4c7c58586d7157147063af8d2a9e5b3cb43d1538582c21e9a698d1031a624e148d38c6d18fa28ba93ed27d23814e863d7828d20114b9ea0592bd25cd43a63d78d0d1b2637f61be8dfca7473e7c9d152eba79e4bac95ed2bd15a947266138d08a6db1ebc164936ca1ab07741f490d49d5f1ebc16482551d5d4c8e24d83b107f94ba67c7854f0f6611a495253b58f4a03cc9da5291a5224ba44d98f9ea10740348418d0ca6ab27b49aa87a89f5b4d8c4d993d2a6ab49e49aa8ec3140a4d8a7e5cfcb20194b463d8825908d23f7a8a9c47508f2448a6fec0311e094e168639384a697) (ReplayFast.packedGroup 6 0x27b45668a030f563b0c4cf914525223e6488d94790f6e1ed46a18ee526123f9455b87af08d20bf44fb8a0d21b24a2c6228ee51c0a2c7ca3c87b70f561ed46a193091fca1ebc75a8acd14063b0c4cf91451ad63ecc48d92911f32446c55b8fb91f7e502c7e286ff170e2e5c0a287a30412336c234849d01460dec86382fd0ec215dc5eb8bb518fa440c7fa92cd1cd62b0456a93831fd22cac59f8fcf20fa462c6b28e1f27ee26cca338d971259311662287a4993f1bfc3d94c458ec21eac2bb8d97a7ba38a46748f709fcb1e8c051820906f6051496480351fca09646cb8c451aba1bfc64f8e2925414c26a3c8ee50f6a4c244cf8e05218e2f5c9c989ed163e1ebc75a8acd145e280c3d58ec3228a35ac7d98ab71afe3efc9488f992236469c945940b1f8a1bfc5c38b0b279e2cac59f8fcf176a27dc9ea8ac115aa4e0c8678d65231644645c58d731fd64e8c9fb5393a8f21ed44cf90c71dca4c247028b1f0f5e3ad45668a2f14061eac76191451ad63ecc55b8d7f1f7e4a447cc911b234e4a2ca058fc50dfe2e1c2bb8bd713da27dc9ea8ac115aa4e0c8388b2b167e3f3c9c9891b0f461ebc55b91030dfe2e1c75a8a2f0aee3b0c5668bb5163e1c3c4d99299125a3e6c7ce8e1f1b154e4e3d2870f25314c26a3c87b51dca350c98493930dfe1eca94acd7326e23faa9c9c7a3006a0de43db82fd0f56105c2348259273a40a437f926928a717d42bb94590a3a514a934c2fd288643cc3d2926925b24792934c7a5012e105c7529269276a4e4c96a5309a6124a543d28ee50f6a350c3d5870f21c14c263da86ff0f6543862fa87a30aee516494c851d240e43848045295a52a51e43db87ab1a863b9498487a30f6a15dc387929920e54a565da947917ae2b346a18ee50f46025c94a8a2f0f563b0c4f6899f1406246c881892d1f224a8c94889f727aa4c6458f90c7273e50f456a91451f32446c8d38e3120e22cac7fb8ec90aee1ed437f8e05215a48249738fc5170e3f3c8398eb506f226cc9778e1f1aca462c9d593b51c7e3a548d69014a61317d43d185772612516428e920721c3512c9648d96a0e70dbc8044ec9959a28bc4cf891b252227b44fb93d50f563b0c50187a3220624b47c892a326322c7c77290c7273e50f456a91451f32446c8d38e3120e22cac7fb8e05215a48249738fc51a86025c94a94790f6e00d43da8bd7176a4c244d986ff170e3f3c7648ab91d6a0a849778e1f1aca41ca764cb871366246c5668b1f1ace387c6b2918b1d924eac6b9946b1f3941ce8c58d2127554f3658f8b131fee4f32888cb1f16563f247e68b0922221ec28d5ca030f562b3498c91ab281d4bd666d87af218a4bd497b9361201a33bc32d904d24c641ca772cee50f5e1ec43da87610f5615dc38790e10bea4f5c3788e7f217a33cc2718747206143865848acd14061eac761899f228a35ac7d9891b25223e6488d8ee5156e3ee43d78eb51f7e37e487081450f4608243da86ff0f66336c6a194790f6e2e1c24e80a3218e2f5c5da8b1f0f4a24b41cd91031a6231f4999928b259a39ac9e78ac116562b547e49383162626cca3393f7172e4862772cd4328f21edc87087a301461ed438782090ec23f940a280351dca0df462b8d8d1e4a1e946fa8f2d0f621eac2bb86f10dfe1ecc12a93a5217a4f743929244a74b08247728ebb1e424e941b38c4b188d4a6685e856b1d5533fe9038cfe9f631c347d84cff8f4600d41be841726263aec6de946ea2c70a249895195a32a458a870ca2f0f621ed43d5857713664384755910f0ad63862870cb1f1612267c8a2891b25223e6488d91a71d06431c7cf936527aa48246fc948916563f243d587b51a861e8c37f8b87159a3b0c50187b313da4d8c95193191fee3f3c58987b128f22f5c5da87a5125a0e6c04b91032666438455c8eb525de387c7f58d65231644645c58d7316662cd435d90e7172e48628b1cb33166a1adc677916322c24bdc68c8c7ea1c32c243d88acd163e3acc70f8feb1aca462c88c8b8b1ae637dc5998b3528d651b48704d438f6a1eac2bb94790f6e350c2f285630dfe4bfc9618fd1235a38a477a92330bc21ecc3d792630e924c1c74a85f7195633fc234825924821e8c1c393b523424a6469a8dc10dce488a67fc7b51a86158c8d687ab1dea3f443a487b11a6a17942bb85e10dce33fca1785751cc5350ea3c87b71a861ed492d87af0dfe1ecc23482ef1ffe05143b087a30412336c7cb9171193a1bc4a0c947720713e5e566925b0f5e3ad450187ab1d86267c8a28d6b1f662adc48d92911f32446c7dc8fbf0f6a1bfc3d18d4328f22e5c5c38e05218e2d1c5eb8bb5163e1e94496939f2206362450690d92516502c7e28fcd13da1e948819291125a362450687af1d6a2adc5a38acd163e4d8c72b8ac115aa4e0c7f48b2b167e47cc9a591d31c3e4fdc4d98f96a8ef3474882525b9a863ffc92d87b4a73305141048c6ca4b73f94a3c87b724b60bbc0a287a3070e08249c08035032a064437f87b3195611a46368f2b193a1e9407b8eef207a3dc26a1cb09159a280c3d58ec3133e45146b58fb30f6232744968d771f32446c6a18ab71f721ebc75a8fbf1bf21ed437f8b870f4a431c5a3947917ae2c7c3d1891b273e440c6c48a0d21b24a2c9e78b2b1f923f344f68c9d125a35dc6c48a0d0f5e1bfc75a8ab7168e)) (q (ReplayFast.packedGroup 6 0x2b549c1907116563fdc8f9918b22322e2c8e990cf248e397c99c90f700722e5c7359404a7c310448a552479a6a148c9235299a53215a4755513d9432286c89e85c727c15096a1487af0f6a1d845848a2f284a1ec43878ccd0a3a1bc473f8ef30d0234442b584e327f133363d786ff170e1d845668eb5156e267c8a28d6b12364a447cc8fb51afe3efc6fc87a328f21edc17e90c7193e11ec5eb8bb5163e1e94496939f247a3a14113807927c60e6c9ef9103012e362471c8039186a048489d8fe11d6e193473580f9199a469c9b0928b1f8a4f3c5958b3f1f9e2e5c7e993e9175a2e74762918b140a508c6b289ed15822cec9b1936a9d8b1aec3d786ff0ec216dc76285a50b4613fc7ab903d0e1a4cc46a28dbf284e188c30f8f171c8211a472c84fb0f5150965a38b1f16122b34a1487af1d6a28bc55b899f228a35ac3d88c9d125a35dc7cc8fb51afe3efc6fc87a50f46440c48d8d891d6e469c94593cf16563f249cf87b50dfe2e1c7e690c728f22f5c5da89ed23062b044d993971f26493c9fb9424a6f31c349bc5005945e26cc6b84fa980f2089c23d8ecf18f604840dd91e507bd50a6a3c87b728520bf43da8761082e327c99587a3216a3ea423482592012357438786ff0cba40143d187b5285251e43db8c9f216a1d847d49009082e09646ae865d0e1e00d417e847b0aee311474085f51f62374430a814b1a8a489c9d78cef202a4584636900f20fe40047c7909f0d2a4192622c7b50f4650a4a3c87b7193e3ea437f825908d20bf423d87a5188a49a2802d0051d0237447ca86f11b6540163d2900524d13e5671c84e3204a386468991e51cca34227d4cb090f6228bc4cf914525223e643d189ed19be469c01a87b5285251e43db8c9f216a42b41be82fd082e431c23d8acd17ae2c7c3878fa9140a40143d2892b13663e7c7ca941d15864c64718920929124b9c5958fc918924c5c5cb8ebb250e3bca98bcacd0f461ed4a3c87b7193e50a43d8870f08f60bf485a8fa9200a1e944cf891b13663e7ca0e90c7145e281449589ed1f2a4c6458f914525223e6466f91a7161252245958ff7215a48247188ac325ce3f2401a837d0ec2105c5eb8bb5172e4a1c85e8ab91e0a4c5c95d937f1ace387c7f58d651a6e4d2c6b98df716662cd4862942098931c3c85a8d2d00ee01c46aa8c49029636f47178d17262618c49974c498de2147401a90b506fa105c6778c491a2215ac2718d4919ca3c9a624c70f217a3122672c62b1b654a1e378851d16121ec43b08bb51986331c2b584e31a924914943871f1b6618ac6728dd1170e2e9c728936124ca4f32802c035216a0bf43b0841708f601e49f1809707364b6464a923f2226407480286f126261474922903a9f531e8c01a837d082e15dc62287a50a3a516480b9299240e4c4c75d946e988b15dc3d180350ec2105c03c93e3012e0e6c64a90051d5631148878fa8a00b401465c8cef02421b0c0a59432a8a74c047815429968e1ed44cf9145218e28bc64f8acd28f22f5c5da8b1f0f4642b494889ed1f32337c4fb91a728523814a298a0528fe2c2c6c894790f6e50a417784690f460e1c64f87b528a651fc8258b0b140a3814517899f228a4a447cc89ed19be469c4fb8035215a2d1c3b090c7159a2f5c5da8b1f1ef226cc7cf918326c64824a448df916563f1459f91f31a6e2e5c9a591d3219e4c6495192bb255a4c5c6904f798f46440ca3c8b0b1c0a267c8a2891b25223e644f68cdf234e27dc8568b47218e2b345eb8bb5163e24b49cf9183241252246fc8b2b1f8a2cfc8f98d37172e4d2c8e990cf263226cc7f14d918f4a24ac4d98f9f1f2a460c56193191c624824a4492e7219e2cac7e291d31b2247cc69b8b97269551fe3d1838704b21edc17780350e1e1d8420b847b193a1e9403c947f067e45d47888f791a6a337464992471e4151fe64e87a500f2089c3d183870f6e0bbc23d947f222646b43d18035082e34d477d9339061600e4756929302964edaa3fc7a5044e1e8c3db932b08f64a9c76783b7232251faa29c7a328520e1ca3c87b708d20bbc7028a2f133e451448d92911f3227b466f91a713ee00d48568b470f6a105c8638acd17ae2ed458f8ec31366455c93c920928a628bc4cf914512364a447cc87a313da337c8d390ad1d8627dc3da915724f248245668e31136615dca3c87b728520bbc7028b470ec2431c64f847b17ae2ed458f8c9d0dfe1e944968b8722063e4c561931915aa4b9c8388fc516563f3459f91f3231644645c591d31676387c5938b97173a3f649f48bad174a2e9c65e8e610e6e0fb439983ef226a520498f940d22b62ae436486cb1e86388467954539616412c81494891bf2514c5958fc50f4a24b459f910323e63e4c69b9319219e474c5cb934a9c431d1c7105429945e267c8a292911f321e8c4f68cdf234e27dc85687b5218e51e45668bd70f622c2464e939f23064824a448df9172e431c4cf891b25221e8c4f689f70f6232749cf91830f4a440c4968b47176a26cc7c99319222250a45c34c458a3a1e8c2bb85f5202e4054a3750aba36e42ac18083030f4636f49c88dfe993f327c2b187b50ec2311464f87ab1fea350ca3c87b726123c943d14ff5a5861e92622cf870f5d3f962b187491c5d4c263da87ab193e17942bb8ee4a75f489c9d74ee5a35a4c1a64fc7b5193e) (ReplayFast.packedGroup 6 0x3d411081450aee46d465f847308c24ee47b891b706364e246e485d3280d3dc63db846108e640f47b8539b963e439c66b939aa2331bfc3d94e11859e4eea938c7b5133e45144968d77145e3a0c7cc911b234e1e943d585771d86280c863947917ae2ed458f87a312364e7c881936527aa482493887b116163814a1e8df925d63f145958b3f1c2244643d194790f6e327c67986ff0f65446655b86ff170e3f3c4f6936325464f248678d652316446494a8b8a9c2349c43d88e05163e267c8a2892d1aee3e6488d8a2f234e280c863939f26ca4f543d58ec3287a2c2c9758b2b167e3a0c9048df91f8a1ed464f91bf28f22f5c5da8b4723e634dc4d987a50f46440c48d892d218e267c58f89ed1d724e0c86791d3172e4d2a938cc9f237e267c8a2892d1aee3e6488d8a2f234e3a0c863939f26ca4f5490494790f6e1eac2bb87b50f46246c3d2910324e2010c1d080971c221bfc3d98cf3156e2b049a4940b0f5e1c3c8798b871d86280c5eb8bb5163e26cca07946127922cac7e48c9119d211cc23b8b97267e1e941d080430f5615dc2b5814b0e1a48ec6a2903b1aaa1bbc3738d2d213a46ec7a780f72296179c9128d250846436c791533fa35a4d1499f9253276a03d407b8e6b236a36f47c589ed16124dc4a0f4c91a8f21edc64f87ab0aee1ed43d280430742025c37f87b319e61ebc36b90f30ec2324464f87a500860e8404b8e11210a51e43db82fd02961c346a28d131aaa34b4a018d5f26a20cc485d822b19ee04946904c919c5246b4a1393c3276e4d1484e933f24a64ed46aa8e19192236f49fd824d20a6368c090900f006e322c7c14c918f66421417e83a1008633bc9c8826519224d4c9fd934d1e3a31846844d2185863c8a679c7a500860e8404b8e11050600d420b8cf3029633bc6c98d2123ee3572679c417006a1e941d08043235a4edc9a2900f267e047ca3d5271933e45146bb8f99223628bc8d38e832412327c8df87ab1d86280c863947917ae2ed458f8b471366503c561934928161bfc5c392710e1e2d1c3b091bf218e267c5da8b1f13da3ae49c1907116563f247fb8fcd23e6462c88c8b8b23a6387c7cd8ab9248e191c9bc86bf0d0219f46b78cf31a8a18c46a45271956e51849e48b2b1f923fdc7e691f3231627b488c937124e1327ea3c8c9f28521ed47bf87a328521e9404a8c9f00f237ac2b185e50f6a51e43db81b5043611ec37f87b3263a3f448d68f031fca1c3c77a870d0f6234d472f86ef0dce4ce476d8e3923be15dc84890330b3e355470c8d490ae63dd27bfc7b7036a11ec37f87b3263a327478187b09bd71e8ca1494790f6e327c23d8deb0f664c740da8f7f193a1ec481e92a69eff50a4a3c87b7193e37ac3d9932b195606d410d8f7f193e1e9403c9429028a08246f587b319b632aca3c87b7036a401c10d934708f64c743da870f26561d8493087b319563b5c3d287b7092e051420b803527024cdc0ca92251b023c443d984172156114412a93ac9e2340f47b852618f5e491c72f93391db64ccc9308e391b363c4461e934f06623f840908dd11d8a19327bfc7b105de4a9c2348f7f273a0edc6334deb8dfe1ed2802c2fd05de32743d85429a85240143d792ff0f694016a1485e5193e51e480287b11bd61ed47c085630f6e410437f87b3207a4a9a7c0c7a30f6e1ec42b1847b0f4a089c37f8d7d0f6640f423482591f0249048d091131ff64ed26f5d4790f6e40143d882ef193e11ec6f587b4a00b40143d986ff0f6940163d187b52852158ca3c87b7200a1d847c385e5193e11ec7728fd1235a38a47f2870f2226160c2bb870d1da2386474a8d1123be0bf485a837d06e60da47b992971f7a3904378932f0bf217c42718db31f1a15cc7829203225a417a8efc47b193a34d43d28e5f00f249d476793591e16366c01c8c5323be3432802d0050f661bfc3da5005a8521794a3c87b7193e11ec3da90050f4a32749d991131dc940162f28ee51c52160c2bb90591c3249d46888d9aa84b28145668b1f28464d8c560924f15aa41c45958ff6a7373f4c9c193e9219e4e6aa14d4290f661bfc3da5429a8521ebc3da86ff170e1d844cf914512364a447cc87a3284a381475a8ab7218e28bc566947917ae2ed458f90051366428c7cf8fc526ca3adc8d3928b20ba27b4a0e8ac115aa4e0c8388b2b167e3f3c5cb93e312561bc48588cc31616433c6b2918b26962e746b98fd91fd64fa49fb8bad1f263344701505da8522adc5668a2f133e45149488f99218e1ed43d7900513663e7c9b28eb7234e4a2ca128e05163e3ad48518fc50dfe2e1ca3c8bd7176a2d1c64e8fcd16164f3c5958b3f23e6462c88c8b8b23a6433c9c18ad5283a2b02661c6f10a3a1c3c3b08ef3198634442b584e320b94f8ea3c87b721e61c3c37f846905de327c995847b044e01e464293e307364f7c7b38097192a3b7419e8341092a3aa48f28d091862048468b8f19244e31ec1f190170de2349c885902aa00b1ed437f87a3284a51e43db8c9f265611ec3d2822700f2321480290f31d0a0e6c9ef8f67024244ec1a0849527c231a2802d4251c0a2c7ca1487af1d6a2b345178ab7133e45146b5891b25223e647da8d7f1f7e1e8c3d29103125a362475b91a72516502c7e294790f6e327c03c82270f6a1c3c37f8b8705de431c23d8bd7176a2d1c8028fcd1582))) (q (q (ReplayFast.packedGroup 6 0x3e2ca3c87b708f6327c1cc87a3210a1ecc9958cc51d5e51d49a093c30bf217c471787470e7e393485a9329210e2c24517899f228a360c89f91a72332431c4d9891b1f3e508c9048df926e62e1c5028bd7176a2c7ca208ac120e22cac59f8fcf27d230c4a359095172e27b491b91130b024ecc1b9923f12563f8c6bd8b13164e2cec6b2934b1ae63fac6a88e4f25761d84779861109c6374c94652378f46331451787b3170e327ca3c87b71f16421c584847b073242149959373259e1474757899f1366246c7cf90b5265251d49a093c31d2a17e42f88e2f0e8e1cfc7268d83218e508c5608b1f228a44fc8d3944116562cfc8cc92091bf241c47e793e9005e48dc9318fe7140a3b4c8b2851d276e15a42b59341207635542979014a2cb38bc93194790f6e327c7c590b5210a4cac994900d210e2c2491b8399136611ec863899f17ae2ed40b2812113da343484a8b9722ca11ec0dd901d189e4d448f282671e8e24ac0e183c71fc628645d28d7b1f36507a8b2d3b306c60dcc8b28107021238a47b983c519123602997c67d265d4fa65028f8b218e51e45eb8bb5163e39ac95689ed26c64a8c6bd8b13164e2cec6b2918b1faa4fa45d68b9717393f9e80687b71a963f9c98d90c31a1a1f742118163041e45e47148f731b02420e16b9082a8eb344ca3a8d54a6530e6423d826526520edc6ab53418ad63862757c7b708f60e64842932b26e643cc85a92370f5e4c4c01a837d082e4074757936d28963a549a04c5380e2314c7864eafa16a1ebc20b8eaf0f6e4cac91b839908f64d0c9b98077037640346af8f0d276605a46418cb7091a0d8c8918f04998b4b3c7c58cc528f21edc3d1902f193933163da92cf221e331470c52cf993e3e2c99287a29f171ed47c586ff0f653e2e7c586ff170d3e2e7c58b47259e1ec47028b1f28f21edc3d18ecb028a08246368ab71616267c8a287ab2232360c7cc911b1d86280c86389b31f3e4d9450690d905de4cec72b944116562cfc8f98d6b1f663ee48a18df91f8a2e5c8b88bd7176a3f34a0c90c9231639e299dc99f13663e7c86389ed26c54b3e7c58c9d22313e2e76587a3193e4464a3c87b7093a4c9c8428f8b0f5e1eac887851d0bea15dc3b086f10e1e40ec2b584e31d9a4b3c94686110e4a4cea7c5c7b70f6211a417781450412336c8428f8b06f63a3c7be8cb3274e408c1df8fde9fef3fdc95e8b2aa0e32c7c7e48fc5165638145849440a57b3fa495e90709d973b2c37f87b2998b3314663856b1d393b2e88c87ab0f4617d42bb8c9f28f21edc28e8eab289640547658a2f133e451488c87ab12364a447cc911b234e3a0c863857713663e7c9b293d5241217d428e944b0f4640547558ec7125645c464f947917ae1edc5da8b1f278e1ec45858c6d1c0a0bbc6fc8ab71f8a2b04a208b2b167e49c43d882ef08d24e746368cdb218e267c58f837b1efa432481494711a3a048466b8d61281e4e0c8678d651a6e4e6c37f8b86a7372ed45cb939aa4e32d1c8f98d3724e2506486452718f620bbc234939d18da431c4cf8b1f19ae4034861904d1a3a04846b0940f2706433c8e98b9726953b2e3d78c6d221e351468b8c9d28df1e8c3d78035082e51bc141837d1d75503e01b8ab714061eac743940f1b5e250405f8ecaa78f15ac3d5910f1c313b1e76386ff0f65484e61b8c35185e1e8c04b9212997f32fc23993c69d8f28bc4cf914522321eac9488f992236469c74187a30bea15dc7618a03218e327ca3c8bd70f6e2ed458f851d1d56405c80a856b1366336c7cf936527aa482476387a30f5644642fa85770a3a405480b8c9f008651e43db92710f620bbc234939d1c8640348618c79209a037c049809118a2329c8544c798f4631b43d882ef08d24e7463c80db01c23cbc01b821904561ec41778469273a0e8480690c30242408c6b08411082a45a469e93c720a611cc7778eff237a44249bb4ec78f5e2ae495f8ec7082e3f7401a92c915822c24677934313da4d2497392eb25ee02449b18b2b1f8a2e5c9518b3f1d0e4e0c5898b271676359469b934b23a62d1c141837d1da9390e3d887ab1c860d0c7b785bb1be20dec2998d3e98f30e840219097201a430c8268121194e31e401486ff207a386478c9088a4e31eac8878e18a2331ed488c86ff0f65446688c87a5193e0e8402192711ed6424c03a822122ba473ca3c92db0f461ec410490d124194b6ea3c87b722321e9464f83a1008649c47b5909300ea08848ae91cf091e07ac3d1920d8f6e1ec423482ef028a03d407b939d201a4e44826841100523bbc9065119a2321e9464f83a1008649c47b5909300ea05148e794790f6e1e8c96d87af1b9232d46c791b7235a4e226c7d479193e1eac3d292710742473c0218f6b21261edc0a280750f464b6c3d78dc9196a1bfc5c38b47133e45144968d771f32446c6b58ec314063ecc863939f26ca28346c78fb7156e450c63e92cd15824d2497380f701ea246c3db87a5028a0e84021909300ea4b6c55b8c7d259a2b0411092c1220624b4863899f17ae2ed44d98f7128b646d4a3093c921a22e5c8884cb58f4a31f43db8221258203dc1d08043212601d40a282fd196a43cc83a92df201635d491280c30822465a96dc20925b64b249a14dc9a8f2327c3d587a524e20e848e780431ed6424c69687b7091e127424b87a301ee) (ReplayFast.packedGroup 6 0x51e40a487a32836101c3db848b09263b0c7428b47133e45144968d771f321e948818b97218e2f5c5178b1f07f647647ce87af157240248568035161227b499b89f719be469c8a18df9232a3f1474387a328f20fec7ce900916121ebc8568ab9145e267c8a2892d1aee3e644f68cdf234e450c6fc8b1f02921edc249848b080e46547e289f7006a4cdc7618e85168e1e948818b970f6a2f5c72f83a1072e2b347058d351236449493c944116562cfc8f98d371fa64efc5178ec31aee27dc892927915824e5c92753bf96262c9c59d91d324162e745d692fb17522e6c5c593bf170d3a1e4d9915724f22b04a208b2b167e47cc69b891b1f263a1c8ac8b13164e2cec8e9920b173a3f647f98ff11fd64dc4501932526b211ec03c947d22ee2b3401c92f1263e34348e29130a77f1c149df5195806a46527cec7a30f4a51e41fd91d90f6e3a143da8f9d236e366c68a93789f3b3a1436b947902921e8ca0d87b70916124c2bb8b470f4a440c4968b970f6a431c4cf8bd7145e2c7c7ce86d70f6a46b469d4f9d9f3a456c0488f4327121b2c4d986810cfa35147fd938b276e4d1493d85e7123617dc86091a71ae23ad437f86e7170e3e8c85183fb07ea122c24988250f4a05240218de1261a01bc8068cf7258e326413291e108860cea851cacd1c62428c7e28fcd1fa649b458493cf27193e763da91ad28f21e8c3db87b51d0a15dc1fd93330dfe3e745848a2f133e45144968d771f321e94881891b1b123adc8d38d4f170e1b5c0a4941b0916124c4128b47172e431c5eb8b1f1e864e2436589b30d0219f437386ef1ae244cc6a29209240e179c9a28df9218643047d18fc5258e3f347e992ef07f60fd424988250f4a052402192531ab6378464c80f501ee01d40ca8d8123c14bbea44938ca4db2b344d9892d218e267c3d29103123635c49e98ec317ae1edc58f926d1d46280ca1e8ff723e6462c5ce8bad25f62ea45cd8b8b23a6387c4f692eea71b2cac59f91f323162e745d692fb17522e6c5c591d316762c9c589938d271d3e761fd93330f4a0524a0d8407104a11a48768f9d08d2476412b925f26fa464c6848c97089a4da27ced0c31a1a481c9da8e950e763bf2742c7b51d0a1bfc3d94e85a8f205243db87a328363a147ce91ad0f693a163d5847b1d093e763db891b28f20bf424c83b120b23e7439d8e8c9f3b51e43d287a30f6a38ec04b839b26660524a0d927d218e28bc74a93b5136639ac97b86ff0f4a4fcc24c899f170e27b45cb91451ad624b46bb8f991f6a2adc6bf87a52206362475b91a722862b34945940b163e3f146b88ac10f5e4e3c7fb8fcf1fa63b0c3da8f9327ee387c6b2918b173a2eb4a288ba917362e2c6b98feb1f3a2c247b38a029a8311f46a05117972e462c5ce8fd9171642fc86f8b9b1fe2445c7f58d6327ee2ea49518ba51cc236ec7c851cd9f3e1ebc75a8acd156e2e5c5eb87b3170e462c4f68b9d26c63f6495193f71c3e474c5c58ff321be2e6c7e092fb239a37b47358ba8987f314c686518393da460a936ce9524da16742d08c3ea4db1eac23d87a500f249b41779177044e0524234840725524a248af8039007a36e480e8c871f5130fe23d87a500f249b46e882ef22ee052423492a925120714245915f187e00f49188121203a492471b4ee59ab61e92a3cc7b50dfe51e43db87a31dca327c6c18f6b0f563dfc9924dd9984e4d0a7b5c7b325fe1ebc9938f6b0aee4b0c3d28dd900860e8411080f3261a34b403a8c27290647949a18d55243e368c7f28fd11a3e095493187410e1a46b482a8d350bee1b9c3d485770ac61ea484885e51a9a3dd427b84fb0a96343c8f34ee58f6a360c77287a328aa3e2c64f8ee50f464c946c1851d1ca63a5497f87af28aa1ecc6d8926328f21edc2b19041258611ec1cc82fd216a37f4629936d1a1a049c639929f1b42392c78e8c7704a236f47504f8b9b06327c99294791f161ecc3db85630a3a1794a294f8b993a1ec2772cd830f5615dc2f28ee49b071ed46c187a31f16327c10d94790f6e11ec66287b105de521467590cb0dfe1eca865c2090f620bbc234939d2195360e3da8d830dfe1eca6c1c7b50dfe28bc4cf91451b061e8c9c3913f234e327c7c5932528f21edc66287b1210e4afc28e947b140a46641778469273a2d1c3da89b31c0a2c2c8638bd7176a2c7c5c3891b1f3e508c9048df91f8a3f34753814b289638bc74a85f90be2498c3a390952656049c090922918d142567d190951fc62cac8c64ea7933e45146c18f99218e26cc7cf93651d6e469c3d882ef08f65214234939d201a421c5a38e05163e3a9c4a18941212a04346778d4b0822105411490491a7a4352753cfe316562cfc8f98ea7174a398473592ed1bce336c79c842922cd51ee37486d50d953f8e99587b105de2c2c863944125d62adc56194431fc651ec4955387993e3e2c99294790f6e33143d8851d05de11a49ce847b290a15dc2fa9017202a430c6778d4b0822105410b8229038e4e1a753cb871d4d3fde58f8ff6a59f0f2c1e08f68998b33147c594790f6e4b3c3d1902f1939331696794790f6e40143da92cf198a3272a0bc7af082e4db46778035282e364c86180c51e09331637f87a3193e42147c594790f6e0e64967851d198a11ec3d9932b1d5e51d49a08e2f1c9a2adc318870f265e39fa726d2cf0a3a)) (q (ReplayFast.packedGroup 6 0xa2c128846522b60ff47bd842519453f26742947902921e8ca0d84070f6e0ec481487ab264a2b34517899f228a24b46bb913f234e1e94113847b1f7628145a39103172e1ed48638bd7163e1ebc55b8eb522864a2ca0586ff170e3f243d787a320521eac9928ab7145e431c4cf892d1aee1edc23d8e850f4a51e41fd91d928fa4e7ca118ac1271e2b348a2913f234e4a2c4f694251d6a3eec8a1940b20e22d1c8f98d372206281448d8f910f6a0524a0d8b9717ae462c5ce8fd9217e01e41138b1f267245d477d8039255a4bdc6dc92a316124fdc70f8feb23a63fca85fc70f248d3f267a18b0913da4f3c5958fc91f9a3dec8ad93b512364e7c97b8f912846509456091f3271e462c5898b9d164e3f6459d91d3171642fc5cd90df1fe24bec7f58ba927ee3e847354f7b8dae1eac03c82270f6e11ec69a9389236234ec99c91751df63dec198803d0072343480e924d191a05f41fe4ff39fe23fca814d029170a46543d88e0516163e747428b47133e45144968d771f321e8c3d29103218e28bc58f9365205246547618d4ea6cb2b349b290ad13da337c8d393bf145e267c8a28d771f3227b466f91a713ee1ed456687b31c5a2e143d88e0516163b0c5a38bd7163e3ad44d991571f7e49e46fc94891f8a2cac7e68b3f23e6462c90a91d3219e4c6448d8f92a77f2ae48a18df91f8a3f343da87b31c5a2e5c7e98a2f133e45144968d771f3227b466f91a725161e945c28ec32206431c5eb8b1f277e26cc560921112363e4a9b2cacd0f6a1ecc7168b850f62381458591451ad635dc7cc8fb517ae2c7c3d78ab71d6a35fc4d98fbf27a637e49b291831f8a3adc5608fcd234e50fa814c7b50dfe3a14a3c87a3232a246c3d88e05163e1edc1d88f9d19664b34585899f228a3b0c4968d7720a205243d2941b21a20bbc703847720522adca208b2b167e28bc9448e83241237e47e28b4723e634dc56087af080e11a49ce939114062f5c5c38e8d22b6445c3d2804307424f0499990ed1d35445e9c790cf23a627b488b4e8d8aee3a14a3c87a3232a1cec48d87b11c0a2c7c3db83b11f3a32cc9668b0b133e4514761892d1aee41440a487a5283643441778e0708ee40a455b944116562cfc51792891d0648246fc8fc5168e47cc69b8ac10f5e101c234939d2722280c88190c722f23a3466d90c3136636e40378d3f19b23afc9e48043239935063db83b10f4a400c0a4932b044e01e4a3e8d9d25ba407c76b92df0376119414591511db146568ca91ad0f693d0e3db82ef1c0d46563da91950dfe1eca8cad195170e1bfc3da5195a8f21e947ce91950f46400c01a814908164cdc7a18e850f6e34d472f8d41145e267c8a2892d1aee3e644f68cdf234e2ae48638ec3277e42b48a18c6f159a4a2c56092e720e22d1c8818fcd14062b345608a2f228a35dc7cc8cdf234e4a2c7618b47172e2c7c4d9891b1ace46ac70f8ff71aca462c5ce8fd91d6535063db83b108160524113947d25ba350480f92df08ca30ac145825119463b62759cacd1d862e5c3da8bd7163e3acc70f91d3171642fc5cd90df1f825144a35946d1ce62ea27a1c7b50dfe2e1c742919528f21edc7ce8c6f0f4a1b5c364867d0d0226cc75a8acd0f4642b47df8a2f133e45144968d771f3227b466f91a7218e05247618577277e38c4a058d350dde1b9c69d8f4328362d1c8818b970f6a2c7c8998d451236481c2f38e8d19b2336c7d18ac326324bdc7fb8fc523e63f3c8c58fd3173a49b45d68b0926ae51428cac7b5232a1bfc3d95195956e431c761857728f2267c49687a30f4a440c8ca91b71d0a1ebc9df8ac1145e45146bb8f991d6e469c5668e31271e3fdc6b58fb51afe3ad47df92e720e22d1c8f98d371f3a1b5c36486810cfa26cc69a86ef0dce34ec7a18b970f6a05245eb8b1f0dfe44cc6a28b871236481c2f38e8d23163a1c97a8fa3173a3f549fb926d1c3e2c246544cd993da3e4a8dbd1b70f6a1bfc3d951b7945e267c8a28d6b125a35dc7cc8fb5156e35fc3d193252236469c8a18a030f4a0e84a3c8043084e1ebc7ce85771d863a145a39103172e05248638bd70f6e2c7c1d8840728364e248ca89b3236e1a0433e93d527a635144f68ac126c64edc9a2934925ce4a8c48d8cdb19b24c3483893c926e24bdc03780751fee387c7358e9b23e6474c6328d37241637bc7e98b9d16124a6a6a7cb851d0a2d1c3d88e05163e2c2c51790c70f461e94881899f125a35dc48d8d89273e460c6a791451f323adc8d392091bf23f147e689ed0f6a1ecc7168bd7264a280c6c2943d25464bac5958b3f23e6462c90a91d3219e45644d98eb8a87f4e3c9a490cf1fee50fa7cec7b51f3a1bfc3d94f9d8f6e51e424584930f4a05243d1941b1f3a40a43d78f9d0f62381458f94790f461edc9008a2f218e1e94881899f125a35dc742891b1b124e7c8c18b0b159a45147cc8eb7234e38c4a328b2b167e3ad46a78fbf1bf23f145a391f31a6e2e5c5eb8ab715824e3c86791d324162e747ec8ff31fe23fac9fb89b31d0d40a63d8846905de31b41c38259041e455467c82e52775480620387a502921ec41778469273a4e442458493008643e41d092012782342408f931b205206540c8900d07021f040378cbea77f267c4968d7713da27dc517915724f1449680e917e9d0f27b47c951959aee4d944d993d29f3b) (ReplayFast.packedGroup 6 0x309480f5275a4ea36742b191ad26013d0e74287ab0aee1ed42f291ad260d4ba6a3c8df30f6e1e8c3d29003187e1ed4974847b044e01e48928f4324ea366c73e87b70f4637cca3c87a5200630fc97491251e8649d46cd932500f2089c23d83b10f6a391c88985811d9e464468b828b24ba461c8758e5f18a546463d28ecf0f6e400c93a8d9b080a34248c8908d1ce24ed472f8d0d21d609548c3861507f61d8462f82e10ca1391e3db87a31be651e43d29003187e4ba48928f4324ea366c1d88079044e11ec245849327e6101474285e522e6391c7208461088e3b3c7858f851a2e0a2c92e8251188615742a48ffb1eea4ed497c4c439ade342c8c384f70d9235a47fc8c429f0b366c3d28079044e34248c88f85211a4ed476b8dc11b4a34346b48f8f04aa076c6eb8f1c9c8f51e43d187b71d0a17946f98c3f0f4a4ba480183b11e8649d46cd8079044e11ec20287b51c8e369c684925d04a24fac9218c5f1ba2368c3b0942d214a49ac6974e7d8e0639f488985811d9e461c8758e5f22ea314a73ece850f6a17948b98e7d206d314e62993389887310c97c51258f4a400c20283b10f620bbc1c38259224a3cd4a18828b204e0c74985914d017e3f0a7a1ce850aee1ed42f291ad260d4ba674287ab0aee1ed42f291ad260d30fe3db9479187e4ba423d8f430f62367c3db94790762451c7424d9f8f6e51e41d88c3f25d21ed474285e50f46367c8b6d17322d951666649187260d4ba63d58e850aee1ed42f2917322d930fea3c87b71d0a30fc97494590f6245fc2b19040a5d31edca3c84990f4637cc61f847b0f4a089c03c900325d21ec48b791130b0215dc767924724ea397c99c8d9b192a314a8b7ce850f6a17948b9916c98a7314c8b752e9987e51e43db83b10f4637cc3d290031d0a11ec20282ef070e0964974846922fe44949f591131a2e0a2c92e8e771d0a1edca3c849922fe444c8b987a500f2089c23d85e50f463dd498793050aba3fec9da92f91e123dbc7364e779cee5114a18831d1d164d6401c8719229130fe3da8e850bca1eac2bb917322d937ce3da8df30dfe1eca6f9cdf3187e32b43d78e8528f21edc23d8f430f620ec42f2851d0dae1bc49799059260d451e36b851d0de24bcc8a38ee10aba42f26f9c7b51be632b43d18c3f0f6e1ebca3c83b11b3e3a143da85e522e645b26f9c6ff0f65367e3d28079044e1edc23d9479222615dc82c8d9f1be649d46cd91012671309680e8d9b025230940ea8f8f282130fe65687b51d0a1edca3c8c3f2456126428e8c9d0f6248148bf522b8dfe1eca61fc7b5187e48ac3d89479195a3a142f287b522fe444c8b9916c987f1bfc3d9522b995a1e9403c82270f6e51e424c87af08f61e8c91591130b0215dc767924724ea397c99c91010072366c8ba8c3ea4573a148b985e522da1ed2987ce850f6e51e424c917300f2089c2f287a322fe4c3c03c82270bca51e42cd859f1eea35542a4922aa61f4c3c77e85210aba48ae68592471a2e4ce48809124a08f15dc8234cad8f6a1eac2bb8e850bca45cc8b652b195824e3a823c5f5208d45b698385211c3135fe3d28227272140a60a48cdb27613a1674294570f654f6620493d89d0b3a14a3c90291afe1edc74287b105de1e8c234939d28f20524a0d9029093214746ea8ff92192430c94c87ab22fe1cec8bc4d7f8f6e1ec417792890f560ec482c873b1d554a662bb85f520293a16a3c81490f46101c81487b51d0a1eac94c8035266e35fc64e80350f6e4cac23d84070762052417e849922da0a3495892170ec2108421281bb1b020e44656922b1cca09446e892d50cba3a026bfc7b728f240a471d8c9ca53340a464e94790f6e3a143d5847b20521ebc94c94591e862c245668eb5145e2adc4cf91451ad627b47d58fb51afe3efc6fc83b102921ed42038761140a1e8ca0d8b9717ae2c7c17e90f325624164966904f15820ff4378938f084210948588b1318ea44f45938fc518ba2cec8d3928b1fee359469b94790292431c4cf87a3145e2c7c28e89b322661bfc9038b8719b639cc7cf8e2b26c635cc951945ca8b3126464e5299a8f21edc71d8c9d20513a168148e85193a51e40a487a3080e00d499b85770f6e0ec417e849921e645b4146837d25be4544883929928b2027467f4e85a0521ebc2bb9298a05351e43db87a30f4a40a43d59275044e3a143d88c852722515c3d953918f620bbc3d28149080e506c234939d272237fc12991a119b6064c9da80bd1e753a163da8e850dfe1eca742d47902921e8ca0d84070f6e0ec481487ab08f63a143d28fc9200600d4a3e93371a8228bc4cf9145125a35dc814913f234e1e8c3d59325159a431c3db8e850f4a51e47e49003273e508c7188fbb241227b48818a0512363e440a48407006a4cdc3da8761283601e41138b47172e2f5c58f849309160feca1294790292101c01a93370f561e94801947d283646b436b94790916124c3d58079044e11ec0a48d35271234ec37786e7267245d477d86810cfa00e468691311a8a314c1a48d25266a4c02a12cab920122b04a128b0925ce493c8f99071162634dc5938f7b28fa4c943d28079044e11ec72f933922ea3bec1988c3d1c7200e46868dd1012244c432690131cba317a7bdcd3522b64ed476b92f71c162cec8e98e2b170e1c0c38791869a83407c7b492df1a82)))) (q (q (q (ReplayFast.packedGroup 6 0x185c3b086eb0ca240f46be92412292395495c525180620b3c79051a39fa64f3c8d151f1a8ae1ecc3d891f124a23b0496187aaa4a31ed43d887b705ea0deca2b87b308d24bfc2b187af04b25114a21925122d547c63d280970f6a1ec43db94570f66158c8f883b1255e1264959870d235a46948bc90fea3e3158c3d882f506f6515c3d9846925fe1ebc12c9445288649448b5c7af1afa40f48b5525186de44bc717925123e13ece5c58fb2a67b3f148478fcd26793f567048d869b8f094c79c4e099c9247e28d1cfa5211e376c8d191f89f672e1c7d990df1c9247e46c38e09172e3f5a7dfcacd1f7e371c8a14d73967635ca905d20b1fa949569058b9ea317462c7ea4fb3a3162e7a6b5cd6b1f653ed66b58fb49f4b2f5c7d24fa797ae3e9a8fccbd723f13ba66e08ee8a36b46d43d34dc39b86495270dce1b1e4535e62bb8d78985b05146165445a88a1ec2695c5f71a5550561779414a84f101ca134c2998524f2a808c49120214f6624593d89d833b043db4c239846309a6c4d2911b11396e1748e5a9d9b1bd43b086171c3214642718ecd0ca544a6865912925c23862a34d12925c2386296ac7a501e600e46975437945e1eac7618a03254627b49b189b327a5517e3d5878928bd40263d987af04b211a48048417286d511ea239184a3bb1e9404b87b101e2018c8ee8c55225551e637a8f310f5615dc3c49478a86f50dc89752d18f661ec423482f5082e4b4412c94370dd64b5432e907aa6271ebc995931320ad3206689932b1cce34228f2c09d210a1ec417a837b265611a48f29057216e32041298c5118b23d6480694689f971ebc3d882f52012105ca218fcb051244bc6de910c98e3178c2f38c70a5631ebc55b92b0a0df1eac3c4944d20dd410e8b990429b6f4fd43448db727e9378674a8de0a39347247554db78d0a35147554f239e4636dc69c8e952229472628e86ed0ad215ac8cf86c6a86f50dc3d953758f56280c76193749b5736ac3db54138f6e0bd4a0950cba07a432a92ad2552391432e3da86ff219551e62fa8e12a023100c237838b2021411e3d992412209432e86587b4a12f0e840219096a1971c2c3d990cb208e1edc0da9479093632ac80387a2a1971eac86592c30f4651e482387b709361ecc655815b0f4a088492587b11bca32cc23482ef08e611dc0f481bd037e4e746ff80f501ee368c871924104a63a3c01e8c6b084245448848f529bff1ec46ff82531e720c7c19091dca4971ecc3d587a32196492c6678c7d27e61b5c69487b50bca15dc2b1874b19924de4923867d0d021afc6b786e720aa40fc26b8ee70c7e191431e943b20a61a4c6a64c7da8f2411c3db849b0f6a1d849f987a50aee332463e87a5200648bc3d98cab04424ed43db849b02b607a40de81bf1d1e366c6d38ed91a2e4b1c12893eb25be108421290fd18be374469a8e5f266634349218e4108ca434c981920324cd333e3d987ab21961e8c9f987b50f5e333c2bb874b19924de46f98e9921a5492e3d987ab0f46432c9f99479199e17942bb8405249642bc3d78df319a6434c63f85491d324de43da4e998d223a629f9d479208e1e9411087b7093632ac0ad82fd27e60e6c96f87af242e4884822932306ee0dfc3da8421084a4cb485991ad1c7234b481f8d551c314886a3c87b70f4a4fcc3d786d7208e0bf466782210aee48840f491f51c82434c3a58e6ea42f51e43db87a527e61ebc36b904709360bf496f839b199e08842f285771956492c20183ff215e39bc66990d318fe39042a48f6d242e07a40de81bf08ee4884859914b26064114696832d1bfe00f46aa8e331a2e377468550cb8f461eac2bb9479208e1edc24d87b302b6506c20390cb0f661e8c82c8c9d28f2101c823820902b64b5ca3c87b71c761bc43d5910f0bea411c64784070aee056c36b8e150cfa3a143d5857728f2411c3db849b24421ed40f7876126ba4f72742d3230f6a351474293ff0bc248cc3c085e70e1e374c84d90bca5af1ebc96b93951c1e0a34a395059a08e51e464787a30412056c3d9941b0f6e126c65587a518fa06f40df90591a6a397c9bd90f10f6651e4823815b0f46506c1048cab0f6e126c64790591a6a397c9bd87a518fa06fc0de891b23623a6c8018da720093a6e3db904728f2323c3d1849b0f4a31f40df87b3080e06f474d8b47170e056ca0d820919b64bdc58f87ab1d86267c8a2892d1aee41449668acd1c6227b47d5911b1f5e280c7d98fb7241232ac69a8e5f266649f4a058fc51f9a39ac88190c7156e2b049c78ff723e6387c9fb89b328cd387e5c38bd71c3e474c5cb8e2aa1e31ebc8018da71d1e366c96350cb8f624e648658cb305de1ebc87887b5037a07bc9c88e9b28c541663d2820902b6506c17e839b26f6126c63e8221041248e49109005a58e3a3a6eacff906f637526bfc7a5265632146bf53d1956e1ebc5668eb527a1411e3da870b208d3a16918842727b937ce3d786d71cdd411e3da90470dfe1eca823c7b728f20ec48238df31d0a401482c4e859be6147474285e5260d411e6f994790f6e3a1482387ab208251e43db8df309323272820c7b122fe158c8204df38f6e51e41d88df30f6a3a142f287a30f4a400c9748f4324ea51e43d187b71be630fc7a191250f4a01e411383b108f64ba48018e850bca30942bb87b51d0a179468b9458984b) (ReplayFast.packedGroup 6 0x46b46f787a50f6e515c3d99439228a38ec3d890cb0f5615dc9ec8469226e3fe46f08c2f219a024417787b100c6101c0a487a5008631646f1825318aa0d7c1ac9257023e4c6c91283a704564c326f0c1492836430c8068de1202945163da91ad228a1ec4a2b87b3287247743db84691b4647748658def0f62515c3d99439257e44dc8a287ab0f4a1edc23480430f6a1e242bb8121031e33bc9318e2f0ad215ac8cf86c71cbe37c42848ee91c363d6c2dd82ef1ff23d648c083c31e2a05ec7aa4da39b4630cc12b91a09b471ec43db82ef0f4a37bc3d894570f664afc86587ab1b4644dc36d86d50f6a1e242bb93b70ad215ac8cf86c71cbe473c68c8ff921921eca68ccd0d2186403468c9207202a46bc6968f5b2876184c83b53b79bde1eac3d894570f663fe43db84690aee4edc66d91049be31ecc67792631c5e15ac70c4f5b9eb637c469c8e951d4145163da91ad161637bc4cf9145125a35dc7cc911b0f4a440c3d894570f6650e495f90cb23ba246c6c4937514061eac7618d6b1f6e051451793d5241237e43da90c7286e2b0c975814b1c5e1cfc3a38d79168e2ed42bb8b87289644dc7a685f70daa18bc6388fa327923f1c5898fcd277a47cc8c58fa51bb647e47248bad172e4aaa8eec7b70f6a1eac2bb91dd28ae37bc3d987b10f6e11a417a944721e61e9404b837b28721ed40a58145028638bc93194031d2a08ac9a28efd21724b2c0908c691b9e4fbc61451dda35a515c3d987b105ea50e43d2839d23ba37bc2349447201a025c02185771b9a37bca2b87b30f6a33bc9318e2f219615a42b5919f28721ed46e58e189b9b368c8618dcd1aa5372e6f794570f6633bc20881210f620bd48798097210a0dec23480430f6a432c3c485771a26372c2848ee91cce386c8958f291eb23424214914b078604949b354038f6e0bd43d28097073a1ecc23480432806354c07a80f71b4604846348dcf189a0fa41f193c51de1511e3d887b304ae511aa1cc7b50e161ed4865943925c24a3c71c87b728f24f943db87b50f62515c3d990cb28260dbc812870d1c324a0c6409068a7cb4f9470c54398f6a1c2c6f787b52196185c37587610ca24a3c71c87b128ae1ecc3db94391afe1e943db87b1190a1ecc234837b05ea43cc04b941320120dbc1b484950cba40946fd93bb26be094c9be93b9227232bc79f4d7f9afe3a22a1ccdef0f6a432ca2b87b30f5615dca1c94570f661ec43db84690f4a1ed486586170dd61d843288def05ea484c04b8eb70292101ca0d93a1247219749dd8d0d1e6e095c8c28ca11e3d3ade3da87b70f4a3adc3da90cb0c2e1bac3b086511f96025c6f787b106f61eac2bb94570f6611a40a2820924b247a4804906f0ba2509c6778f7c9d6f46b43da8761176a432c30b86eb0ca21e943db8fcb012e2c2c6f7899f228a246c9488f99220624b46c48eb71f6a4dd47db8fbf1bf21eac69594570f661ec42348b9719c6431c5c38a2f286e4f544d994891d462c4c67e92b725aa39cc70e8fc7277a3f3c7e98fa51bb647e47248bad25564f6c7f693f725a249ca67ecbb5012e15dc3d987b10f6e11a45858b87284e33f49db91c724b231c47398fc7277a3f3c7e98fa51bb647e47248bad25564f6c7f68ea527ed50e674491ad27ca1edc30b86eb0ec2194494786c7287246e43428ff91a8a4edc8144e898c2e1bac3b08651251e3a2468354798f6a432c28e87611bde515c3d987ab28f24a6480b8c6d0f5d3a269f2856b1c31341e8d68e2f19fa50e46838cfb0c463a247ed8e269f97515c3d98def21e61eac2bb87b521963a54115906f1f95316e62d87b0a5ff1474a2b87b32532405c66d4c5b80c6316c79450cd986a43326f7cdef0e161ed2a15c7b1285643226f7d0cb1bde1bb428e92ff23e2515c3d987b10f6e31ac944849b0d8e1a243429043222645fa944cc6b25fe1edca2b87b30f620bbc9444c6b9bde4b0c3d54def9bde4c94635542d85b2348a635d0cb0dd61eac86585770f4a1edca2b87b30f621794635942d1d2a088477e91730aba467ca1582ef219150b63d58c6b0bca37bc2bb87a528ae1ecca16909698d71edc3d882ef0f5615dc3d285e518d63a5411085631df931ae3d58c6b0aee1794a2b87b3285a4b52635d2ff0f6e1e946f78043084e515c3d987b108d231aca2b87b10f661edc23492ff1bde1e940218e0721964b7497f87ab0aee17949c28ffb02ae057ca2b87b31bde1ec480d8c4d1dc94b7696e921c98d731ac9ce8d0c9c0f432c3d28def00864bfca2b87b30f62381c96ec7a507420cbc9864def8f621edc17792ff0f6e37bca2b87b30f6211a41d892dd09361ed4954911322d937be3db87b105de37bc97f87b709361eac2bb916d0f6937be86586eb0f6a1edca2b87b325fe1ec42348def1b4e1ebc1c3825918b24a926d3d4570f661edc97f87b11c0e432c2348da704a60c8c79c4da7a8ae4bfc3da87b30f62381c3d28da7256a00f46314da78f6a1eac2bb916c98c71eac2bb90cb0dd6185c195832f261a3a5483787610ca14a963d987b108d24a946318da6a2db17948b64da78f660ec43d88469070e101412c8f352886369c8a4907b05d24a727eacfa51fa951168fc8d869c7b369c71e54318f620e1ca1852ff8f621edc17794570f661ec43da92ff0f5e0e1c2b187b721963cd4a2292bf0f661ebc12c838708d2)) (q (ReplayFast.packedGroup 6 0x3a5c88e91ed09c63bd46be868f1b6636b48238ddf19f6396c3395107959a441c8718ab9251649daa3dc7af1e621d2c36d8f3d28f6384c8fd85f30bfa20d46738e691ada3d9481c872721c64c846818d68a5c71ed497186ff0f654b8e8ed86f10f6237bc3d687b50ec250543d58cc905de32cc6f28469222606f40df8ce908ee1c3487d92e323b61ed43d58cc90e1a43ec37f8b870f6237bc3d68de519d232cc0df81bd22262e5c2348b0b27fa27b47d5911b14063b0c6b58a31234e3edc7df8df90ec20bbc7029431070e3cd46e0806306460d1418f8b1f23463f145a38fcd21c62d1c3d88259170e1bc45668b0b0d96441c55c928b1c7a49da971c7af1e621d2c70985f30bfa20d46b690390b6e429c3938651248a4b8c32c865723ce13cc7a58d69068a340c6828f391b6a414c1298f5f1c6a45043658eb120c63ff439e50e38f5614042db905b214e3d2c39392e2a20f1bc43d58f310c4a1b6c70986510bfa20d43938e691ec93ff680882ef06f63ff488390e322a24c8a71ecbb5080a38f28d1c0a32345438e1ff90e3072248b26ecc1bf037a37626c0c4490f5a06fc0de880501460df48979063220e3602948d12f220d4e0e3d68805168e3f347e98fa51b0e47e47248bad255647cc9de8b1327062b5494893f11581332e28b8ccb233e45f47749180a7fb4ff4712892aa16f42dc8a7511d99923a5c88e4de98f56154c6b691131bd144563d5915b21f647f42aa9114a4a349443d74fa78d8e46cc2b3919e9c5f056c0ae8e2e9ac7358c7d34cc199820e4c916506b9dbe41aa840c51b21013cf62bd8579262a3a5c2718f3c9f4f3e9ca2254018dea146c2719400a23b43ec88e51a386fa44bc1ba51db9bde38943d252bd8f5a05540de8eeca3671d2c8d94fe99fd24af475a91da9c132e346c3925521be38227d9cb871f6549de93b90e7234537be6f79061193a37bc86590611f121ebc28e94570f660df480b8417006a458c3da8e450e1642d499590f326263aec7829129059a4214a2482cb1a12407487290e9024e4bf480b8def219641847c494570f661ebc20b837d006a1ed472290b51d7640bc894944922c6421480e93132656342487290e9024e14749618e531d2a368297ed2fd282e4a64107944b22a63a546d58f0703ba4f1280bcdef219641847c487af0a3a515c3d987ab0aee4b0c2fa9017202a458ca3794690f69418683090cb1bde4b948ad8d58a5cb4b9499987a5074246b2830c7a525ca46b404b839d266546b68658def235a1e948658def0cee1bac83092e501e230d40368e011c724a3c3da4c358f4a432c6f786770dd6418497280f1186a1eac2bb90f50f6a4a3c30b87610e1e472c71c8ce3224234bc96c87af1d2a513473a51ad9ab246b43da52e59bde432c97286771dee1ed2972d0cb1bde1ed49729325251e1c3c71c923d0e1a4c42972c7a50f6a4b943d590cb1bde1c3c89087af1c22480c8658def22421ebc01a94570f66105c8f1857705064db4686870d024230b46a2908b230e45cca195203a35a3562972d0cb0f561e246f78677251e1bac30b87610e1e38e48e592e519c644843d7920328724b668658def22421ebc01a94570f6619dc3d587890dd6185c972906123c615dc8b192d906fa3c141b7836727da517c3868da91a8a461c84e93c2a8731c3498851218e1a44826f7d03d0f6a37bc3d894570f66432ca1c8cf10a3a1bb495f81491c8a38ec8dc941b226e30bc7fc93b0a8374afc6f7814928721ec4a2b87b32836432c67886ed0a3a451423491b9288e408468652bfa19633c4376851d0f62515c3d99439257e1ed472284692372421c69f919d210e1ec4678851d21961bb46f794570f6650e43da8e45237245141bd91e518b534fe1a18d3ea33b451486587b51c8a515c3d990870f6233c428e86ed28724afc8dc8469233a051c99587b108d20dec62c8253203a415c8728dbca33b0d0c69f5087a8ae37bc3d987b121961ed4722846919e2147437694392372511c8a29087233a4fd434486851a8a38bc93190c319e2432c3d894570f6650e495f90870f6a4fd434486851a8a051c76650c399de430c6868d8d0faa083c108917900764f0c8418dc51d2a11e423a91b4a10f515c3d987b10f6a3914a1c90872289420e686803b210533c68a29325287145166f787b128ae1ecca1c87b521961eac2bb8789228a147437685f50a1633c47ae8ebd19760524a0d84271c36064c77587ab228a432ca1c8cbb0f6a1e24a2b87b30aee45ec69c918923913bae7758f451a3e343403181050a3a4a642bb87b528ae1ecc8658e45239238ec65551c99c8a38ec8e44cbb8f5645142fa90cb0a3a50e428587b50f1215dc7ae8cf10dda1ec4a2b87b3257e32ec72292992372511c91887b128ae1ecc3d58577228a1ed48658cbb0a3a1bb472291b9288e4a6497f806301e2484c6558db6a5ff451428e87ab202e1ed486585771c8a515c6f792ff28721e248bd8d39201a34347508df104421a246e58db6a4633bac7a2923100c60414a1586890d0a351478d8c5b1d3e0dec89b52318f6a432c3098def0a3a4a6480b92ff0dda515c3d9900d1a1a41340909231006a00dc6b0870d19ea36fc3449280995744dc6558e9ea3730bd48dc51458f6a1c2c6f794390f4a515c3d987b7228a101c87c93d90f661ec42348c37288e43b46ca53d98f6a) (ReplayFast.packedGroup 6 0x126c5da8b970f6a1ec41778e05161608240a290c723b63efc3788df91e621bfc48d87b3170e511c66d93991ce64f447e38fcd1fa63e946ed91f91c922eb495591f3211e4ef458f8b1323964ac432a89b326fe35c29cecde50dfe1eca677c7ad0f620bbc104814519b64e64677939d20c60644658904d04a602ec6208e34a73b1ec4177939d028a082466d848f092e33e48848d3d04a651c48aa8de30052487c73d4cef99b61ec417784230822065467792ed209a45548d08f13006e3fe48298e5d1e814826904870b0f6932c666d87b105de32c2904cdef0f5a48247d587b519661bfc3d952098f6a1c2c3da92090dfe1eca904cdef0f5a1ec4a0a8b0b14624ff47d5899f1c4a24ac6bb8f990412449c88d91a71d06383496692091bf238140df92e3037a370c55b9441216e2d1c3da91db22261eac0a291fd20b6388c1119063172e0bbc6f2906b1c2e2ed437f8b87267a2c7c3878ccaa5c737bc7d587ad0f6a1ec48ed92e322b637543da91db1bde1eb497186f11e62082489387ab028a33a4747844f0afa3bb474a87611c2537567478dd51d2e027c3d882ef04120514234939d1a6651c41298c509d2f1c043d94e8f9bde1eb47d587b519661bfc3d94cb3813e1ec41778209028a336c2348cb31d1e094c658cc5119624682971cdef0f5a082489387ab0f6a05148ed8e0d23fa1bc48898f3125c637bc3d68209224e38343da91db0f5605148fe86f11e623a5a971d2e30ec24d52971cdef0f5a1ec43da8de520d93eb63d58ec314063fb498f8fad25454bb666d92ed2341338688a8ce0a6b73cc49ad90389d2f444c67487611c253eae6f787ad1f561ed48ed8e97093a1bc469a870f25c53a5e6f78e970f5a06d410d87b51dda056471787450f661c2c23d87ad036a086c95e8d9b25093a5e74b87b50dfe1eca6f4c7ab0a161e246f44e978f6a1c348ed87b51f561eac74b87af1bde1eb4a218cc9264e43ec87754438f6a33247d591db1bde1eb437894430f6a1c348978fab23b61ed466490fb21dd44be8978def0f5a028c1048e0ca25f1ed438687ab225e476c3da8fab199243ec877512f9bde1eb40df81bd23b61ed47d58e970f5e1bc4887876119920bf489791411a2e0edc73291e71ba249128a0c1bf037a3a3c8a08d110056342c8cd8e3919353a5e887870d1d2e42048f3535ba6b61eaaa21c49d1a6a4b8e38690fa9f5740f47d587b30dfe1ed27d5cdef0f5a1ec47d5847b0f6a1c2c6f24fab8f6a1c2c3da8fab0dfe1eca7d5cdef0f5a3eac247849725c61ec41778469288637bc3d687b1282a3eac24b8c3b1bca33a45cb849d168e126c5da848f25c61ed43d58cc91c0a2c2c9fe91db14621d2c8d986ff1c5e47ec3868567170e344c28b85050af626cc83c8f991d06446c8d38e1b1bde28c49fe87ad0f62505461d89b320f23e6488d91a71d0637946748b9708d21eac1778e051616476c68d85b7214e47fc6e3921b1a722c7c750902d1e72096455b91431bf23f147e68fd31f4a376c8fc8e49175a4aac8f9908f28824f544f689f69c37386c55b91431bf243246178fc71f9a3f4c7d28ddb23f239245d692ab23e6423c58f86ed1f4d510e3d7944329060e1c12c803b059e00c49288f35081e40b467c81071e1d30be3d8846905de30ba864cab728824f544f689f69c371ec423482ef1bde1eb4a41838704b200ec16780311e6a40b470d8f0f0846041c67c4c2f974a2e9c8738e0307de30bc86484db23423fe47804c3b938a271c0d08c3a9f571ed47d586ff0f6547062fe86f323813eae6f793fd0f621eb44f68fab2236280c3d58ec31ad628c48d38fb725c61ed466482ef1c0a2c2c8ed8cb31bca11a45cb81bd037e3764674939d216e1ebc55b8b47228637e49378b8719962c7c7e28fcd1dbe027c0f681f11c6a406c1298f390686437461c87b12226429c69c90189873439c7e98c389dbf49bc5c38def0f5a1ec465981bd25c606fc85b8b4716164ff44f68fab2236280c3d58ec31ad628c48d38fb71bb22adc8a18df91c0a476c3da8cc91bca1ebc6658b1f1f8a3f343a58477172e11a4a0a82ef1dbe1ec46f787ad1bb206f40df90b7168e2adc1778469273a33a48898b971c0a2c2c3da93fd23b6056c8a08bb504a63ce41918343163e43747e28fcd1b8e3f4c7d28d8723f239245d692ab23e6423ca2093f1136641e276fd0631dbe37bc831847719d2444c3d884690f560bbc8ed87ad0b6e416c8fe8f65041a108c7778cf91a7a44241ca82531bc63a3c06380c123de0ad46914edf9c2e30ec7e98c391dbe404480d906723de3bbc67c8d3d221200dc1ca90531bc63bfc05f942c98731ec47028b0b176a3e946c391f91c922eb495591f3211e51049f889b320f1332e88987b108d20bbc28583231e72094c7478d111996386261dc7b105de30ec61c91d12212455270bce170f61371e5d390e70e42429a70bce6121ce44248644f65a2261ec423487ab05de3a5441a91fd1eca083469c8e171d4201048168dc71d1d49be37f87b4a5c71ed43d58cc90f6237bc9fe91db14621eb43b092e3093612745a386f10dfe1ecc3868de521f649bc5cb8ce90d9651ec37f87b30f620bbc7fc90c919d211a43b0870d170e1bc45da8a030f563b0c6b58e05161650c412c8f351b820c8c1a289ed163e3eac88d91a71f6e3efc6fc8fc51f9a441c2bd93151e7a))) (q (q (ReplayFast.packedGroup 5 0x46fc97a86f1221e39042328469088a2c2496793cf170e380c36b87ab0cee37a438687890a1633846cc4e03963e2e5c701933d168e41d48428399245a3a44208819527f60f340b6510f9ec637bc3d68fab028a4e7410492f51d26444c8ed91270f5647f48298e230f6a416c0de81bf20d62ed436b910f0446418c51893fd133e38944958d771d063e6488d91a7156e450c4f689f727aa2b049a492e725be3b0c8638f6919d22e5c6808daf1a8e2e1c9e48a0312564d8c4d993d2a7934a8c9e494611fee50048454ff7963e3fdc88a8b4720ea330484290f3244a3a44826927f27f5445688a820921a242dc8508b1f267a398470590e72212040c0318f50a22b47cc58492ab16264452701c761174a2e9c7018e0b07de196c270839527524a3288acb271f9942863d5867721421c342859114a0a737bc3d6939d23b6414c05186d722b64b4a829d05323b61bc49ce86d71bde3eac3d68209224e1eac0a28e93259a3d8c55b8a3127fa267c712892b1aee3e6488d91a7159a4a2c9588fe9158227b488991fd1c463ad4741914328163b0c50190c719b64bd47e387b50ec2416c798903926b639cc6f48ce9163e3fdc6f28f6916124b3c5898b871f5a3f3c9ed918b1ae62ed4203934d07fa4f9c5a391d51716495486f8d6317522e5c5cd4d739f6635cc7f593f725464d8c4d993d2a0a741b43da534d841205149a690d702e6414c1e6944ea59f181c9678743079e4dba7e6cfc723aa3f345c58fd717362ebc7ea4f63a73a476c36b86f11ec61a0c17e86d09ec737bc3d68f63273a1b5c8ed93991ec2028c8ad92d2a7333d8c9cc8f6c9ec74e7436b91db1eee37bc3d68c231f563d8c04d87b523821bfc3d94f639bde1eb46118fab006a4e7410481451d263a446ec8f630f66414c152877b0e86403c7c78ef90f6947067079342a1330f149ca4f619c82476c6f78fab0f5a051437880350412449c3d590631c463a4c8fe822322261ed43b0905b207241b42da92df272a41347c781951ec2463c84c4f6da3b637bc3d681450de24e7436b8209224e1eac7128f6d1ed2444c67487b50ec24704798935b1c26140427d85b71d2a17cc8fe91a928121b448ad8d6f09c63b8c6d98ced0a82188432c90351e914e668ed86f1273a1b5c1778def0f5a082489387ab028a3db47b4911319d21ed43b08f311c263a548fe940922b64b4a9cecdef0f5a1ed47d5939d0f5e4e6437f87b2a73b40f49ce870b0f694dbe9b7900ea73b37bc3d687b50f624e746f787ad0f62505490487b51f56110c7028cef0dfe1eca702cdef14624ff47d5899f1c4a24ac6bb8f9908f6446c8d38e832412110c3d6849d168e) (ReplayFast.packedGroup 4 0x4d24741914325ce1ed40a287af006a41340cb8cdb185a4bdc20b8e0f0f563b0c501939d218e388c74991fd21ae444c0df89b320b64f4c9b1924f1fd23f1ca1a8bb5266e0bf41778b471612246c6b38b131fda4ef49ed91d51a6e3ecc7168f332416483c8eb8fa5246a382299bcdef0f5a3eac0a290530f5e383c20b80351d26388c86b81bf286a2ed451893fd133e38944958d770412449c7418f992236469c55c914313da27dc9ea8ac126924b9c66d8c2d25ee2b3450190c7209a26cc9e99363249e3fa47e387ab0446476c8fe87b5032a4cdc96f918f1bca37bc3d68fab0412414c3d78035028a41340ca8417266e388c11192df231e4e5496283d11ed247ac7908eef194a3caa6f2cb871bca1eac7618a0327a64d8c951911320b62ae43d78ce9088a34045cb91eb241e475c777931f25222c545a38fee9bcb37947b48b0908ca42646c091c3174a2e5c9c14fefa77a3fbc8f992ab1f993fbe48d8feea0a7414c38587b4a0a7414c9ce91db0dae3dda829d05320da1ed2829cdef0f5a4e7482991db0146456c36b92d2a0a73eac6f787ad028a3a4c88991db0412449c3d591fd20a6388c3da905b037a06fc8358bb5273a1b5c111906314624ff44cf8e25125635dc7418f992236469c7b18ab7228627b44fb93d515824d2497392df19b6)) (q (ReplayFast.packedGroup 2 0x12749ce91db0de234d428b851b1c31414e829870b0f69414e82987b30dfe1ed2829d0530f5e37bc3d68fab0412383c8938dd91846383404d9342a24f476c6f787ad273a1bc489380a322b634d2893cacd1bde476c7d5905314621eb41049127133e38944958d7713da27dc9ea93fd1f32446c8d38ab91582) (ReplayFast.packedGroup 0 0xf521e8c3d3903d0f6e1c2c3da503da07a1ed46f787ad20a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080808008400000040001000000000000040008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080808008400000040001000000000000040008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080808008400000040001000000000000040008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 102, 156, 174, 202, 207, 219, 227, 235, 250] 0x400080808008400000040001000000000000040008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
