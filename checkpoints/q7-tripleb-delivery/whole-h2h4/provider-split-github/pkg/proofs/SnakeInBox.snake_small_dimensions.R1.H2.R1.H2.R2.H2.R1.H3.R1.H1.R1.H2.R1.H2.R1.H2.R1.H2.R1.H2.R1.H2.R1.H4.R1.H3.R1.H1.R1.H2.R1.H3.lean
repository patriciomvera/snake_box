import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xdc5b1360)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x141e7c284)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x10de14266)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x18bf102ae)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xf5de4258)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15eeb656a)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x128649276)) (leaf 0x1a233c66851)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xe75c7250)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x14d693524)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x118e2a26c)) (leaf 0x19e3346584b)) (.fork (leaf 0x19626c45883) (leaf 0x1de3ac678cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1025fd3f8)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x10aa13) (leaf 0x150870)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x13666527e)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x17a2744d895) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 41 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 26 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 34 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 15 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 29 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(prev h 23 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 38 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12789e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1448d8)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11361f26a)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x14622c41803) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xfcdf225c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14d86a)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13065927a)) (leaf 0x1e635c69853)) (.fork (leaf 0x1b22644b889) (leaf 0x11f88e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xee5d5254)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x156ea6290)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1398c2)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x19e27c4780f) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x108e0a264)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x17def42a6)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x13b66f280)) (leaf 0x1c23746689d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 28 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 21 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 17 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 25 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xdf5b736c)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xd216424809) (leaf 0x144e82502)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x110619430)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x2bd)) (leaf 0xbe16c2784b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x12e82c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x14c868)) (leaf 0x1fe3ec798eb))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12c651278)) (leaf 0x1ae35469853)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xea5cd252)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x1478de)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x138840)) (leaf 0x1d636c658c3)) (.fork (leaf 0x19a2744680d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1318b2)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1776e72a2)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1386694d0)) (leaf 0x1b235c64859)) (.fork (leaf 0x17a2844e81d) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 13 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 42 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(start h 6 (by decide))⟩,(cycle h [37, 39, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 56 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 38 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xe45c1380)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x149e8c516)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x115623444)) (leaf 0x1b234464889)) (.fork (leaf 0x19224444809) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xff5f73ec)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x16bed029c)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x133e6027c)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1b627c4e89b) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xf1ddc256)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xb215429845) (leaf 0x15b6af292)) (leaf 0x1f23d4798d5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x124e42274)) (leaf 0x19e32c4784f)) (.fork (leaf 0x14224446889) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x10ae0e41a)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1857032aa)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x13de744e6)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 43 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 53 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 37 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 18 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 33 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x12681c)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xa212422809) (leaf 0x142e7e4fa)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x134838)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x2b5)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xf7de825a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x161ebc296)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12a64d276)) (leaf 0x1a233464851)) (.fork (leaf 0x1aa2744c895) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x129822)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x14fe9828c)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11ae2e26e)) (leaf 0x1d63346588b)) (.fork (leaf 0x19a2b44688b) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1035ff3fc)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x173ee02a0)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1376674cc)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x17a2744d81d) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 41 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(start h 2 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 20 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 34 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 30 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 23 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 55 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xe35bf24e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x148e8a512)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x114621440)) (leaf 0x1b232463889)) (.fork (leaf 0x18628c41803) (leaf 0x17e2dc4f897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xfe5f525e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1696cb29a)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x13e8cc)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1b22e44c889) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x12b8a6)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1498e2)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x122e3e272)) (leaf 0x1de3446788f)) (.fork (leaf 0x12223c46889) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x109e0c416)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1816fb2a8)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x141852)) (leaf 0x1fa3746689d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 52 7 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 32 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0xe05b9370)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xb613425843) (leaf 0x145e84506)) (leaf 0x1ea3b4728c5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11161b434)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0xfb5ef3dc)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1656c3298)) (leaf 0x1f63cc7587b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13d84a)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x12a8a4)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xe214427811) (leaf 0x1546a128e)) (leaf 0x1de3ac5786f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11ee36270)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x15e27c4788b) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x106605262)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x17a6ed2a4)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13a66d280)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(prev h 13 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 42 6 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 27 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 46 7 (by decide))⟩,(up h 119 [117, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 31 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 24 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 39 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xe65c5250)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14c691520)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x11762726c)) (leaf 0x19e334658c3)) (.fork (leaf 0x11e23445883) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x130830)) (leaf 0x1e62cc49833)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14f8ee)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x134e6227c)) (leaf 0x1be35c69897)) (.fork (leaf 0x17627c4d893) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xf3de0258)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15deb4566)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x126645274)) (leaf 0x1a233c668c9)) (.fork (leaf 0x340580a012223846010) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10ce12266)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1887092ac)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1428d4)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1c22844f89d) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 37 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 19 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 26 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xdcdb2362)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xa212423809) (leaf 0x14267d4f8)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10e615266)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x18ff1862e)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x12d8aa)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x160eba296)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12964b276)) (leaf 0x1a233c48851)) (.fork (leaf 0x16a2744a893) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xe7dc8250)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1468dc)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1378be)) (leaf 0x1d6334658c3)) (.fork (leaf 0x15a2744688b) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x102dfe3fa)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x172ede2a0)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x136e664ca)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13a26c4681d) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 41 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 26 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 34 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 23 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 38 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xe2dbe24e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x148689510)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x113e2043e)) (leaf 0x19231c62889)) (.fork (leaf 0x14624c41803) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x12f82e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x168eca29a)) (leaf 0x2023e470881))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x13165b27a)) (leaf 0x1e636c69893)) (.fork (leaf 0x1722844c889) (leaf 0xc6d8623e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xeedd63aa)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x157ea8290)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x121e3c272)) (leaf 0x1a233c6388f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x10960b414)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x154878)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x13be70280)) (leaf 0x1ba3546685d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 14 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 43 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 17 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 32 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 25 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xdfdb836e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x145683504)) (leaf 0x1ea3a4728c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x110e1a432)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x102a03) (leaf 0x63e)) (leaf 0xf61cc2d853)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0xfadee25c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x102159) (leaf 0x164ec2298)) (leaf 0x1f63cc758db))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x12d653278)) (leaf 0x1e635469893)) (.fork (leaf 0x16e27c4b893) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xeb5cf252)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x15369f28e)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x11de34270)) (leaf 0x1ba344668cb)) (.fork (leaf 0x15e27c4888f) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x105e04262)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x152874)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1408d0)) (leaf 0x1b235c4c859)) (.fork (leaf 0x17a2744681d) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 13 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 42 5 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(finish h)⟩,(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 31 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1288a0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14be9028a)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1368bc)) (leaf 0x1d236464889)) (.fork (leaf 0x19226444809) (leaf 0x1de3ac578ab)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xffdf83ee)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x16ced229c)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x13466127c)) (leaf 0x1b235c69897)) (.fork (leaf 0x1b62744d893) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12c828)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x15d6b3294)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x125643484)) (leaf 0x1de37c6784f)) (.fork (leaf 0x16228448889) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1338b6)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15687c)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x13ee76282)) (leaf 0x1be35c6789f)) (.fork (leaf 0x14227c4e891) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 44 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 37 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 49 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 33 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(pinD h 26 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xdedb624c)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd212422809) (leaf 0x144681286)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10fe18268)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x2b9)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0xf8dea25a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1626bd296)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x13c8c8)) (leaf 0x1a233448851)) (.fork (leaf 0x13e2644b893) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xe95cb252)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x150e9a28c)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x11be3026e)) (leaf 0x1d636c678cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1f63cc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x103e003fe)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x176ee62a2)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x137e684ce)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ba2844e895) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 13 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 42 3 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(start h 4 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 50 7 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 30 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 23 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 56 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xe3dc037e)) (leaf 0x1111a7)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14968b514)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x114e22442)) (leaf 0x1a232462889)) (.fork (leaf 0x13224444809) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xfedf63ea)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x14e86c)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13365f27c)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13e2744d88b) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xf0dda256)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15a6ad292)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13a844)) (leaf 0x19e32c6384f)) (.fork (leaf 0x16224447889) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10a60d418)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1558fa)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x13d673282)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 43 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 37 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 18 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xe0dba372)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x146685508)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x111e1c436)) (leaf 0x1ca35462845)) (.fork (leaf 0x20220438861) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xfbdf03de)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x165ec4298)) (leaf 0x1f63cc5d87b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12f65727a)) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xed5d3254)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1488e0)) (leaf 0x1ee3cc718d3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11fe38270)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x107607262)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x153876)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x13ae6e280)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 13 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 27 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [121, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 31 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xe6dc6250)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14ce92522)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x117e2826c)) (leaf 0x1d633c668cb)) (.fork (leaf 0x19623c45883) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x101dfc260)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x16fed829e)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x13f84e)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x17627c4d88b) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xf4de2258)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15e6b5568)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13b846)) (leaf 0x1e2344678cd)) (.fork (leaf 0x16626c49883) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x10d613266)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x15787e)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x14167b284)) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14227c4c821) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 29 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 23 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 19 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 41 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xdcdb224a)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x14267d284)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10de14426)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x18c7112ae)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12d82a)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14b8e6)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x128e4a276)) (leaf 0x1a233c64851)) (.fork (leaf 0x13a2644a893) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xe75c738c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14685c)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13783e)) (leaf 0x1b6334658c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1f63ac6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x102dfe260)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1508f0)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x136e6627e)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ba2744d895) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 41 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 26 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 15 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 23 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 38 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xe25bd24e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x148689288)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x113e2026a)) (leaf 0x1ae33c63847)) (.fork (leaf 0x18622c41803) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xfcdf23e2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1686c929a)) (leaf 0x2023fc70881))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x130e5a27a)) (leaf 0x1e636c698c3)) (.fork (leaf 0x1b22644a889) (leaf 0xc658523e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xee5d53a8)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1576a7290)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12163b272)) (leaf 0x1de344678c7)) (.fork (leaf 0x19e2bc4780f) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x10960b264)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x17e6f52a6)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x13b66f4dc)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1be27c4781f) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 14 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 43 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 28 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 52 5 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 36 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 17 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 32 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 25 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xdfdb824c)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x145683286)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x110e1a268)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x2bf)) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x12e8ac)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x14c8e8)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x12ce52278)) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xeadce252)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x152e9e28e)) (leaf 0x1fe3bc758af))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1388c0)) (leaf 0x1d636c6588b)) (.fork (leaf 0x19a2b44680d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x105603262)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1776e75cc)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x140850)) (leaf 0x1f23646b899)) (.fork (leaf 0x17a2744a81d) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 13 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 42 5 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(start h 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 24 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 56 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x128820)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1458da)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x13683c)) (leaf 0x1d234464889)) (.fork (leaf 0x15226444809) (leaf 0x1da3ac568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xffdf825e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x16c6d129c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x133e604be)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1762744d893) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xf25dd256)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xea15429845) (leaf 0x14a864)) (leaf 0x1fa3d4798e5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x125643274)) (leaf 0x1de33c6384f)) (.fork (leaf 0x1a224446889) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x133836)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x185703604)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x13e675282)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x14227c4e899) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 22 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 37 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 18 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 33 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x12689c)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xb212422809) (leaf 0x143856)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1348b8)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x2b7)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xf85e925a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x161ebc576)) (leaf 0x2023e47b8b9))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x13c848)) (leaf 0x1c234466891)) (.fork (leaf 0x1aa2744a815) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1298a2)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15069928c)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11b62f26e)) (leaf 0x1d633c658c3)) (.fork (leaf 0x19a2744888d) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x103e00260)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x151872)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x137e6827e)) (leaf 0x1b235c6a899)) (.fork (leaf 0x17a2844e895) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(start h 3 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 20 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 50 6 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 30 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 23 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xe35bf37c)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x14968b288)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x114e2226a)) (leaf 0x1d232463889)) (.fork (leaf 0x112a23) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xfedf625e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1696cb594)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x132e5e27c)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13e2744d893) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xf05d9256)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xb615429813) (leaf 0x159eac292)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12363f272)) (leaf 0x1de3446784f)) (.fork (leaf 0x14224447889) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10a60d264)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x181efc2a8)) (leaf 0x7e0bc0f80f))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1418d2)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 14 5 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 43 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(conC h 8 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 37 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 18 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 48 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 32 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0xe0dba24c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x146685286)) (leaf 0x1ea3b4728a5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x111e1c268)) (leaf 0x1ca33462845)) (.fork (leaf 0x1021fc3d83f) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xfbdf025c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1656c3584)) (leaf 0x1f63cc6d8bb))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13d8ca)) (leaf 0x1b635c69893)) (.fork (leaf 0x1ae27c4b817) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xecdd2254)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x148860)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x11f637270)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x19e27c4788b) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x106e06262)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x17aeee2a4)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x13a66d4d8)) (leaf 0x1c23746d89d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 13 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 42 7 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 27 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 51 6 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 31 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xe65c5388)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14ce9228a)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x11762744c)) (leaf 0x1b633c668cb)) (.fork (leaf 0x15623c45883) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1308b0)) (leaf 0x17e2e45b8b3)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x16f6d729e)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x134e624c2)) (leaf 0x1ae34c63897)) (.fork (leaf 0x1b627c4d893) (leaf 0xcbd9031e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xf45e1258)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15e6b5294)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x126e46274)) (leaf 0x1c2344678cd)) (.fork (leaf 0x16625449883) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10ce12422)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x188f0a2ac)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x140e7a284)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x14227c4e821) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 15 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 37 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 19 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 33 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 41 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xdd5b324a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xb212423809) (leaf 0x142e7e284)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x10e615428)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x2b3)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xf75e725a)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1616bb296)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x129e4c276)) (leaf 0x1c2344668c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xbfd782ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xe7dc838e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14f69728c)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11a62d26e)) (leaf 0x1d636c668cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1035ff260)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1736df2a0)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13766727e)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ba2f44e89b) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 41 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 26 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(start h 1 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 20 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 34 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 30 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 23 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 38 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xe2dbe37a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x148e8a288)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11462126a)) (leaf 0x1a232463889)) (.fork (leaf 0x18624c41803) (leaf 0x1be33c4f88f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x12f8ae)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x168eca592)) (leaf 0x2023c470881))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x13e84c)) (leaf 0x1aa34c62855)) (.fork (leaf 0x1b22844c889) (leaf 0xc758723e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x12b826)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0xb615429843) (leaf 0x149862)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12263d272)) (leaf 0x1de37c688cf)) (.fork (leaf 0x11218f) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x109e0c264)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1548f8)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13be704de)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 14 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 52 6 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 32 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 25 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 39 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0xe05b924c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x145e84286)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11161b268)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021f43d875) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xfb5ef25c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x109159) (leaf 0x164ec2582)) (leaf 0x1f63cc758bb))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12de54278)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x12a824)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x153ea028e)) (leaf 0x1de3ac6786f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11e635270)) (leaf 0x1ba334658c5)) (.fork (leaf 0x19e27c4888f) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x105e04406)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1528f4)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x139e6c280)) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 42 6 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 51 5 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [117, 103, 55] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 31 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 24 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 39 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xe5dc4250)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x14c69128a)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x116e2626c)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1922a444809) (leaf 0x1ea3cc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1005f93f0)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14f86e)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1346614c0)) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1762744d88b) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12c8a8)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x15deb4294)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x125e44274)) (leaf 0x1de33c4784f)) (.fork (leaf 0x1a228448889) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x10c611266)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x1568fc)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x13f677282)) (leaf 0x1be35c6785f)) (.fork (leaf 0x1822844f89d) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 44 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 29 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 37 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 33 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 26 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 40 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xdf5b724c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xb214424809) (leaf 0x144e82286)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x110619268)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x2bb)) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0xf95eb25a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1626bd578)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x12be50278)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xe9dcc252)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14785e)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x11c63126e)) (leaf 0x1d633c6588b)) (.fork (leaf 0x15a2744680d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x131832)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x176ee65ca)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13866927e)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ba2f45089d) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 13 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 42 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(start h 5 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 50 7 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 35 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(inc h 30 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 56 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xe45c124e)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x149e8c288)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x11562326a)) (leaf 0x1b232462889)) (.fork (leaf 0x15224444809) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xff5f725e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14e8ec)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13365f4bc)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x17627c4e89b) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xf15db256)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x15aeae292)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x13a8c4)) (leaf 0x1de33c6584f)) (.fork (leaf 0x1a224447889) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10ae0e264)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x184f022aa)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x13de74282)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 43 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 37 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 18 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x12781e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x144858)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1358ba)) (leaf 0x1ae324638c3)) (.fork (leaf 0x12622c41803) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xfc5f13e0)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x165ec4586)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12fe5827a)) (leaf 0x1e635c69893)) (.fork (leaf 0x1422644b889) (leaf 0x11f80e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xeddd4254)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1566a5290)) (leaf 0x1ee3cc718b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x139842)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15e27c4780f) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1328b4)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1538f6)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x13ae6e4da)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 51 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 17 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 47 4 (by decide))⟩,(up h 121 [123, 113, 89] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xe6dc638a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x14d69328a)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11862926c)) (leaf 0x19e3346588b)) (.fork (leaf 0x15626c45883) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1025fd260)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1706d929e)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13f8ce)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1b627c4d88b) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xf55e3258)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15eeb6294)) (leaf 0x1f23dc798b7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13b8c6)) (leaf 0x1a233c66891)) (.fork (leaf 0x1a626c49883) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x10d613424)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1578fe)) (leaf 0xde19c17827))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x14167b4f4)) (leaf 0x2023846e8a1)) (.fork (leaf 0x14227c48821) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 15 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 23 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 19 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 41 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33562cf83b3096e0e02667c6b709c2114c6674cd3988e0a3c1834cd18a1e156a667c6b7069a19042384ccd842e084c6144c0d8b7a30342e14ccb8d761a1425e4cc9986a12a420d8414998f056c35c4cc58d66021c0e480b2998715fc2bc8c2e998317242e58c2e997f0f843594cbd81a603546164cbb8d0a1aea65cc26b04ce30a265bc247049a30b265acb05162931e663c896a996731e44b44cb198f2259a657cc7912c932b663c8962976f2edc4404cab976e21fa654cbb710f9329e5db887a994b2edc43c4c5998b221ca651cc5910e1328662c886e993f31644364c9d98b221aa62ecc5d10a9326e62e8852993331744284c9798ba213a64acc5d1099324e635884498b7316c3f94c9198b61fc2647cc5b0fdd323662d87ec98cf319c3e94c6198c21f0a645cc610f81318e63187b498af318c3d94c538f4a314c62b87969913314c3c94c878d6210aa642c6b106c9320e35580f299031abc04a4c7f8d56023263ec51d0d8531ee06586b498f3257c61b896098ef055c35c4c758d5e315407f4c738d6a032459a80cc98e318343078c2a98df1adc23b872108e931363e587cd189f0e2c04586c098bb212461a884a98b3219c4348c5598aa10a435d4c558d7203f43624c5190ae1bf442c4c5f91062214632c125025a1adc22586b8976f21d461e887698db20d441988090dee202a635c7f718d631a462d882f18da1f8c3f9880318d6316c633882f18da20c440b88191012202c3ff87f1176e1f82636c821103e1f6437a87da98d731ac6368c5b0fea31a43f38c650fae31843e48c5f18a2315462c8c5d189e31345898b110eb131366268766989f313c3ba4c5d98ba1dfa62ccc590f19315662a879c98a331443d64c5f98be1eea636c7f7100d31ae62d8c6918ce206c40e880910161fdc40187f30fca2ede3e987cb0de21f32629cc530f0230c43c14c5398a61e1262dc7e918761faa634cc6718ca1f52633cc6718d2316c62b8c530f4e1ea43d087950f2e1e443c28bb70f0531a663187b698cf31843e24c6598ca318c62f87b898cb31843e34c638f5e30e43d84c618f7a30cc3df4c5f98a2316c3d54c5198aa31443cd4c5598b231543c54c5998ba31643be4c5d98ba317c5888b0f0ead317e626876498bb313c3b94c5b98a2315c3cc4c5198aa31443c44c5598b231543bd4c5998b2316c5878b0d0ea9316e626876298b3313c3b84c5798a2314c3c34c5198aa31443bc4c5598aa315c5868b0b0ea5315e626876098ab313c3b74c5398a21ddc6298c5516122c1c3a74c55989a1d72629cc4f0ed531466288c5316162c243a84c53989a1d7a628c76d189f1abc3b44c4d8d561d6a625c0090e3e002a624c0090e3a002a623c0090e36002a622c0090e32002a621c0090e2e002a620c0090e12002a61fc0050dc6001a61ec0050dc2001a61dc0050dbe001a61cc0050dba001a61bc0010db6000a61ac0010db2000a619c0010dae000a618c0010daa000a617c6b10d5a1b3a616c6af0d561b32615c6ad0d621b2a614c6ab0d5e1b22613c00b0d520022612c00b0d4e0022611c00b0d4a0022610c00b0d46002260fc68d00153076345800a983717fc0054c198a6a001a60bc533000d30562988006982714bc0034c118a5a001a607c52b000d303629480069817149c0034c098a4a001a603c5070005301628280029807140c0014c018a02000a5ffc441000d2ff621f800697f710f40034bf98876001a5fbc439000d2fd621b800697e710d40034bf18866001a5f7c431000d2fb6217800697d7104c0014be98822000a5f3c40f00052f96206800297c7102c0014be18752001a5efc3a7000d2f761d2800697b70e8c0034bd98742001a5ebc39f000d2f561bf800297a70df40014bd186f6000a5e7c377000d2f361ba800697970dcc0034bc986e2001a5e3c36f000d2f161b6800697870dac0034bc186d2001a5dfc34100052ef619f800297770cf40014bb98676000a5dbc33900052ed6003833700092ece003833500092ec6003833300092ebe003833100092eb6003832f00092eae003832d00092ea6001832900012e9e001832700012e96001832500012e8e001832300012e86001832100012e7e001831f00012e76004831d00152e6e18d800897330c640044b97862e00225cac30500112e4e181800897230c040044b8f85e600225c6c2c700112e2e162800897130b0c0044b87842200125c2c20f00092e0e10680049703082c0024b7f841200125bec20700092dee102800496f3080c0024b7783e200025bac1ef00012dce0f6800096e307ac0004b6f83d200025b6c1e500112dae0f1800896d3044c0024b67822200125b2c10f00092d8e086800496c3042c0024b5f821200125aec10700092d6e082800496b3040c0024b57815a00125aac0ab00092d4e054800496a3029c0024b4f814a00125a6c0a300092d2e05080049693027c0024b47813a00125a2c07900092d0e03b8004968301d40024b3f80e6001259ec07100092cee0378004967301b40024b3780d6001259ac06900092cce0338004966300b40004b2f80560002596c02900012cae0028027000d2ca60028025000d2c9e0028023000d2c960028021000d2c8e002801f000d2c86002801d000d2c7e000801500052c76000801300052c6e000801100052c66000800f00052c5e000800d0005) (ReplayFast.packedGroup 6 0x34ac66a8c8117b617ec1cd80c516d6347418886991a612f6e18686c696d70f041e58b6b1a4134c635b84490d7a19042398bf51a622f6c3198ced18e230241c18c2e988f311c5754d15988e2ba2640cc81061a1b1a640c0310d6634ac1cd80c519aa17ec35c80330d6e00d459e8037165e2cb461c8b2118622c5c640809b0036040468a8c7519fa331c37f86c49a5f2dac1f54c0b890633ea604c6bd1812302c2ac4d1d87860f3468e8b6b8e4a0fb2690c3c107960faa60ac51b0d852fd635b847317ea11c25edcbdb18292fee5fd8bf708dd304e22986970c65345635e86410d7214f462781db0d76342468986851a3a34542ae856519da16f4609842519fd34761e183cd07d5305660a8c2e97df2fbc35b4d098d7634242588cca99ab0c343638d2b018a2c5c590839b1902026400c81e10bf62e6466a8d1d00661adc01a86bd00621acc01b8c3918620c4432084490d32339c68384ff037206d46898d2719ee34842738d31090e11d466d8b6b0345341e01a86bd00661adc01886b319ce1afc34c84490c8200dc5978d071a5e18cc698847309d6070c35d818909ee332c2408d129a0b17f41ae8d129a670eac1c04cd599aa34ac0628b1716420e6c640809b003604046998d2b06221a6406286b9167a2cbc5968d0103b63412699cc750d722cf45978b2d19fa331c37f86c499ab0c343634d238d7e0ba411f4c158d7a304c60a85589a571ad469582b90d7d34ae01986b7006a1af467386b501822cf45978b2d0d7233f466386ff0d89304e5ed8c1298ff30bc66185390a16157a681c6310e9a18ba627c6b919fa331c37f86c49a2b1af42ad873d0ab1311e5728c4715cd307635986b519ee13a427286bd0622339c35c86410d3214f40ed8d190ab615742bd8c11183a18d42b485671a25307635d86b318622c5c3068c711a160eac60e83df07020fcc32e8d149a6b2fc42604d0d8d6a0e6c01986b7006a1af401886b3167e30e45988b2d1862178c2f585dd0d820a8c1368cf519ce17d435c81db19e71aec3428cf30b8630346864d1d9a3a34d46188031006e00cc01a86bd0d66313c68186b5036a06e45cc839b0d6e30e45908b170622190434c8c7f00621acc6278d031a6a0c4401980350d7a1adc67386b903b61a646824c7f8d7e0aec64080970132026c00b80190036023c0f0810118fe31d437984ff0892344c6938cf709ce3484698848708ea336c5b581a09a3b0c343634b6b96d6077a690c0330d6e00c4359803719ee13a4272844909fe00d435e8641167e30e45988b2d18622c5c319860f18e233fc1d58d2107020f7c32f83f307f2303468e8c2f08ea2fb42454d279a261adc22486410bc217a4694847308f618cc693859f18e131d635c86bb03b61afc61882bb18ea34ac2ce8d229a27344c35a4d058d7200d435e853d0d6a17f401986b70c820e6c0188b3d165e2cb46188d050d760e6c3598c31162e18346388d0b0756167c1c04d058c5a18d4227865702ba3154684c6bb19fe1a146844bef97da2fbc2374d359a6a00cc35b8d0518622cb45978031006e00d435e86b3189e340c35a8cd5167a344418884490d32190435f839b061a0aec69786331a6211cc27581c30d7613dc0c48685199634cc3304d35861a1b1a699c42719fd34c635a847b08f2344a697c0330d6e112401a86bd0c8200c4359803718722cbc6188b170c1e31c467f83ab070212e40e184eb19ee32fc23985e10bd20fdc1f98d1c9a0b2cb45978b3d006a1af401986b71a221afc35c8cc705d61b12688cce70d7233f466386ff0d89335668186b5073600c43598c4f19aa00c43598d030d6a0e6c59e8b2f165a17f468886b919fa331c37f86c499ab1afc15d8d07061a1b1a683c0310d6600cc35b84e1006e0ebc65f83f307ee00d435e8d070bd2178459e8c39165e2cb46188b170d3a3354682844709ea136425a8cff1a3a19042394d118d6a0d746884d2d896e12d46154cff8b3e33fa695cc550d7e2cf45978b2d0d72057417586c49a531ad41e383cf07d5349e24784931a3a33bc2e185d30da6349634886a09a47342c6654d218d7e055411f86bb0d8a1a1468fc2010b7931d635f8b3f167a2c8c5978b31165a2c6435c86bb0d0a16f463a82eb0d8931d635c86bf02ba08fc1008c749a3b124c2468cef1a3730346174d058d72331c17482f10c821a5c6388d049a331af42be86430ab9345e35d859919961a146068d1589822fc46174d1387ca1cbc1f34d118d6a13d41d783e4983b1aec67d84bd183a343e34186d29a1b342c66584c117e22f846174d0b896612c46154cf799ee1aca684c4bd0b7a12cc25885211855341e35984e1075e0f6a681cd03167e2cc45968d071a060ae435f4d0799c21b12682c4530c65340e01986b7006a1af459e8b2f165a339c35c81d71a031ae46638cfd0dfe1b125eacbd518552f8e5f1847099ff16746154cfd82c21ae267dc6bb098a1ce425f4bdd97ba2fdc6174cf98af615f43694cf787b61cbc1ec4cf599c21b12679c5bd0d8a14846704bdf97be30ba678c6b708e21cc42374cef8cfa1a043694c13982630ba676c5c50e8e16fa60ccc19185d33ae35b86bd08de15745fd8cc299d3168c6154ce786220c4c672c64108921954671c53d0c5d338635f8cdf0e1a08f266fc2410d7d337625786c699b7108c3614cd9873a1aea66bc1d70385)) (q (ReplayFast.packedGroup 6 0x2abc3248aac983b1af460e86c3155a192c5574c1d8d6e2ab41718aae98cf1b0c56b8c8115a9300e57a8c4915ed31a657e8c4b15fd316e648880518b62fec63487e2992332446018c4d18cd300e5fd87e0989b1f2c62686b301121f32687cd0f12fe25f410086c49a1f1afc4be852312fd34a635c816900a6331a643c9090366242a688c6c71a1633a43304bfb8fb233643ed4d31906620d42028401185d3476040807a9a4f1b1c334866b0b46342a5acc6b902ae2d640ad4b99985e30ec6164d1b8d7a177435e834d0a86156a68fc6c70cee12943344c17982e30ba605c6330e8218b2683c3ad068a0d0a5b5c3ab075a30aa5f6c2630b021af25fbca9105a62a4a5f1c1810da13506132825f18592fd636386610e8a19a2642c62d0e6a18d267acc810d852fbe35f8cb7185a01546704bdd8c0a181c6154bd188e61ada640c67905fa1b1a5ebc6b507d22f5c69fc3f5185d346635b80ef02ca051a63fc54b0a9e30aa67bccf700c21ae2690c5890b1a30ba679c6751a8d340636085ab0e7616b25ebc6b507d22f5c1f24b5b8d8a2d6c5b482d099db32dc1184d478b521b0259ec61f0d8530662e38c190b792cbe04380b099cf18f42a2862c99ef018c1b186be9a57101c20486d2965b127425086d299d316946744b3196620c343634b3180661adc01a86bd167e2cc45968d2b19ee339c67086c499ef34ac59f8b31165a33dc59780310d6600cc35b86b918622cb45988c39006e2cf459f80351a56351c1888ced0d7613a427286990d7a19045918d010a7a076c0eb8cf3061a348463f83951a3234fa690cd210d6533de67086c499db33b434c86b70d7a190435986b91a0214f40ed86bb03ae33cc67b855d1902159c31a8c7107560e545e8838307ba330c5ee8bef0989320635e853d0d6e19042ae86bb07323202676cce10d8933561d885d899e71aec2f585dd054616842fa839919e5351e01986b7006a1af43208311165a2cec6958d4719aa00cc35b80350d7a33b467a4d2b80661adc01a86bd0c820c340198b2d00621acc01b86b7006a1af459f8b31186234ac2fd8c8517ea13942748ce70d7e0c442248699189e0ae43628d41091a2f8c23a8c2b19fe2fdc5f683ab072e2dac68384ff07d6344c1fc8c0b09161964327823f19de347a6a0c0350d7a1a6401986b70892313c01886b3187230c435d84f71a160e643428b6b1a82346c3304bf5990a00cc01b8bf5006600c43598037186200d435e8d2b190a1adc2fd8ce70d7e2e6461c8b250622112434c84730572349c27f84790c6631c41cb8d071a3a34c2693c6b30d6e1af42248c4f08e6123c2498cf11a4e33dc6988397185610743614c1f8baa17446174d1b98622c5c63883ab0b3e0fac69983f30cbe346a5fac6b708922fd2693c6b70892313c2f085e91a4e33bc1c88397185e34fc6158c710aaa155c5f286610c6619a42da85bb0ca614dc60f86d2989f1514306862c990b34ac2fd8033006a00c43598b3d006e30e45978b2d18621ae464286b91a5617ec01986b7006a1af401886b3167a00dc61c8b23165e2cb46188c4f17f6139427486bb0622344418981db018e14f464386bd0a7a13a427286b90bc234a41e383cf072a0fa46388d3f0c6a18b432b86510c9a15a4233846902ba1b4c687855f18aa132c6018443183e19aa643cd191a7e0e546904bfb9a56313c01a86bd167a00cc5978b2d006e1ae435b8bef17f61aec68881db073233ea642c6bf190a321c35d83990d0a0ae460e81db1a5234d435e8d450a8a16f4600855a9a6b342c69a84bc990f1ae45f78bfb0d760e6434284bf03b634243624c858d7e1ae42fd86b70d661aec1cc868506221a6415c8c1d03b6344c6428367065610b4643859d19fe342c227860f097a18cc62a82f102b9307668486c49a43348460e4d198d7a14f468c855d0af6343c35c860d1a8a18d4316866b0cae1944233846902ba33e462a84cb183e110a627c0310d6600d435e85fb0d7200cc35b8b3d006e30e45978b2d1862313c35d83111a220c4c0ed80c718fe34846948c1c989f17ec6274c7f8d7a14f41c7839518fe34fe6158c71089e18b263fcc7f0d7934ae35a8d2b05721afa695c0350d7a00cc35b8b2d167634ac69f86b9062233b26a7c23d0d7d353645f88d49a430f2c1e08d211a971c9c1f74d498b8e1cac2e04d47819e1ad26a2c6bd1806301c2ad4d438b8e1cb42e24be38d6e1234222841708e9350635d86850b3a33fc68584270979343e33f8d0e9a131ae467e86ff198d2fee5fd86b6990f1aec3428c0d0b8630bc5f08cfb098231542588c86989f1aec1cc86b7189e13ec6848d4119fe2f9c5f14d418d761a1460685c30b7a30bc2908be11a16130269fc6b503ae034269ec44d1a77107420a4d378b0e34da69ccac1188a2b0a60ccbd9183134de1fc860098eb19fc3418cf899eb34ac59f8b31165a33d2604c9f7140d33b622486550a7a340a5edca5b18862972686c6550c6d34565708d1499ab335418686c699d7131435d4bdd8d7a15742bc8bdd19d533566958b3f16622cb466a8ce10d8933565968b2f006200dc59e8b3b006a00cc69586b919aa0e6c35b86bd0d660c4468086410d3214f406181db1a1a157464085670c6a180c3614c818a7a1adc3208d130ad218d430186c299ab1ae435a81d7019534ae019803500621acc01b8c391862) (ReplayFast.packedGroup 6 0x23744774d559aaa233264ccd551195323e4128ca49947328c64787fc99471fe44084cb595da32d2655caed15e138d671a88b498c738d44594d559c6a355445b4ca7994e226a71ace3518c632ac6518c991936218a71acca7113d38ce653889c996b2bbc65a4c4795c6311a633cad318cd38c65688c669b172b3c6c54e2f959a362a69ccaab1a7138b65548d389aaf2a9c6ab4d35954a355a644caa31911315e5268c569917292c6454bdb94922f6c69a8a5497b72f6c5304e2b941a38a64fd8e2793da38964eb8d739382343e6a289aa992f25ec64b4c9f92f2327a650c977194135464b98ca89a8b32b46a28d5112e2343c4c04d519aa2263a6a2cd45133931e64a08c78996724fc6594cb1927a32c26a9c939195d32b67118cad1aa624dc6b989469aa7354c4aa4e23924238864868e1f91ee38764708e1b91a6386645e8c959152327662f8894994b20e45fd4c5f983a317c6528c9d10b620dc64a4c5f98be221a60ec82318071fe44064c8d8f223232634c78f191932d665a8c6918062bea634cc69160532d665a8c1d18062be260ecc69160134e669c8abf183a2ad269ccd391591355e6ab8abd183a2aca6abcd39158d32266448abb183a2ac2644cd391589315e62b8d3514b1315e5ed8a649917322c69a8a5699172f6c5314c4d989a34d45294c4d97b6297a64bcc97189a343c4c44c4d9aa2265a64bcd451349327e64f8c971a1e261a64bcd511329327e6a289a29943328464f8d0f1309327e6a88992994335144d04ca9995232846878982994335444c84ca99a8a267a63ccc79195235cc4a74ca99aa62572659ccb3195235cc4a64ca99aa6256a658ccb1195235cc4a54ca99aa62562657ccaf195235cc4a44ca99aa6255a653cca71952326442f8ca0994f317c4454bfb97f6329c64f8c9710b92fee62f8888991b32345fd8c4d1916315c6448d569c2f0d3c63086b29c2b29141568a42983717ec35a82bf0bee1afa65fc6770cde3204339867503361b4c360808b010e1acc65f8c1b07b533b609886bd02662d946764d079ab631fc615835b1a0d384e619807f00f5338e3208ce29a4b30c46834d3b986a34ea625cc4b1a4934ce6198d329a0b341435a4e11892e05ec41a883307fa0fec6ba80e30d65383e35b81430df60512706cc3b015d382e24486b89c13130c35d4e0789821aea702c4bf0d75380e13c86c09c0330dc2844dff81661aca6fec5ad0d8137ee66c86af012537e661c83789bef310c3004df58ac21af26f9c2770d8137c613d86c09bdf09f43604ded85021b026f5cc43059137a613f86c09bcf30cc03d4de581621aca6f1c22f0d793786618802e9bbf057435c4ddd845a1af26edc2d10d89376661e8114988b311417a4dd782b21ae26eac1490d6d374e0a186b69ba304fc35b4dcf828e1ada6e6cc350829310662081e69b9708ec35f4dc9846e1af26e3c2350d79371611886bc9b8718843614dc188ea1ada6dfc6230d8536f62ad86bc9893312434f4dbb8abe1af26dcc2430d7d36de11c86be9b6b19943634db38cd21b1a6d8cc4b0d4136be33086c69b5b18743614dab8cd61b1a6d4c6670d8d369e33186c69b4b032435a4da387d61ad26d0cc330701367e1f786b49b3b0f9435a4d9b87da1ad26ccc3e70d6935661f486b49b2f1adc224864108e9318602480470d7a0d4c35b4c999932318441e883f106a20cc6368d9718c220f46368833106a20fc1fd8821104a203c3fb8d589b2f1acc06c881f104a203c3fb8d5898c331846cb8d9918c21fdc6ac88110ff232345fd8c4d1916315c6ab8c890f1e1b9c3c84d9998c2202c40787f71ab1365e404880f0fee35626caca1f183e28826c9c1410d6d364645c84951175363e5a18c2c9b1b18cc39f862a9aaf355c3d14c6798ce2b6a6c5cc6715b13186630882a989b31343e74bfb97f61f726b1c21b043e08546b1862a9b13157435e4d87830a34726c2cab715720bb43624d838a3216ba6c0c9d3049e275268ecc3304d634726bfc909098e242a6beca1f0b9a28826bdc9090992242a6bcc6bd045e2dfc1184d7799720aa41514d75893205fc6178c3f185935ce4a28c53128535c64e9858113a935be25e86ba9adb08cc35e4d6b99ee0d8435a4d698c7e302a6b3c15f0d71359635f821505722fba6b1c6550d7d358635980b50dca02ca6afc6bb0732332a6aec5490692156a6adc44f08aa30aa629c1dd0d7613ec35a4c6b85720aec35a8c9387320f92648c28b0b9a1b0262dc23f0d7d31762318465185531666188342976f117c22c8c2a99b703c466d86b698a3274c12e89d49aab35546288bb718b2326c4328c5d18b61fdc64887ff192631b44094c5b992631b462d8817105a31ac4234c5198be223a6aac8a3114235544488c511125355664d8861194632ac631cc5f1119326e64d8c6318c220b46aa8c5b1031318e4218c611052207c4108841106a1be44194c619aaa20543fb8d59991e1fea6aacc8f19222002647cc8f1aaa35646308c631aae314a6accc4d0fa135565fd87de9aaf355c6aa86b50f3e0d843d04d578d7e355c6aa86b50f420d7c3cf4d578d721e84032879e9aab1e7c67b87a09aa7254462089529aa3262c61f898c9a8b26646a28999043e266a6a2c6bd1a8a2664113899a9a8b1afc2a0899a9a6b34d435a8a4f057a294269aca4f0bf6294260ecc1d0d86))) (q (q (ReplayFast.packedGroup 6 0x354e5e08d529a8b2f3c5e08eab1a8a2722650cbc11941387e5e78eab1c3e24a264fcbc1193d38f65e08e3c98c72f3c6314f3f979e329a62fceab179e317a71acbcf1c6938967558bc1179e38945074d0f979e2f047558d0e9cb73aac5e78bc11cb538665e78eab1c3138765e78eab1c3938a67558bc1179e38a26b9ceab179e2f046b989ee995f3aac5e78cae9c432f3c7558e209e7b3aac5e78e1f124532565e78eab192932765e78eab193932965e78eab1949328e5e78eab1945326e64c8c9a9cc72f3c5e08eab1cc538b66c28e2c9a73361469c4e319b0a38c26abcd851aad34d66c28d349ca73b947294e519dca3942645cf051915315e7828a4118ad3cee7728a6c9e733b945374f3787660edc6154c498bd2312279ac4df1e4d3cce093812918513cc635982ab1bfd3cbe1d6845f18b13cb61d6845f1d153cae31c863b0da53ca635a8baf06aa2f5a6f5cf111bd61b42793c4f508ba1362792c5930b2a30aa791cb8118592e664e98b9913a93c8601d8de49e3f24240d8890a9e3b1af412680411b8d3c6e10c821d18513c6636384af0d0a36ba78bc83507f620ca78aceab179e32746a68c951b22229a789c6030d2a36aa788c24904961b42787c5ef0bb13c3665b81fd1b713c2e3598045055e2cba784cd81138e3c1e4d389b09cdf27744ef8d81134e319a781cc471c5e34547814e158a7214fc6154ecd8c823a7a634c313061a2fd26aacba91742342c18686c69e030b643624e178c7a18d264ccbcf1932385c4528c8d1e02355270bcc631aa9323676288909dcb299c7418a68979f215c66d88589b0b361435f86c515722f3c7724eab9d56323470b8c689d571adc7558c8d1d9a1acc1a88c689d571af4634804b19192f065e08eab0d793c165228a431e0a385473786bc9e0b3b843594f0395e632d2780cca71c6937f66fe86c09b430eec1ca8da09dff04847764efd9b22224a5e6c12117993bee0288b311bc13be63148627185d3bde095812d0c593bd61df835918b13bce17782e70c693bc641a80d910653bbe1dd83bf18553bb602d8bcd807237825e2cbc5179a36625e1cda317863672775c6c70d0a36d2774c3f707f21b4a773cb31009e3782699c3951a653b9632a86b89dc719243614c119b1230446de4ee19dc217ac15886bc9dc3179c3604edf8d6a0d5c6894edd807a378276dcb87052230b2689c6b50732344a76cc6bd198630bc28b8df49daf094c6164eb58d023ad276ac685073216f2769c8b902ee22ea5fdc909099a242a636cd91114e389a651cca318da2fea768cc61069a3792767c21d04323aba766cc6918c23232765c9dd1d9326c44e34ec79172126c45d4b3b952218a45494dff9bfe2cec6f24ec5917205b445d4be197c21aea761c5cb0722170a760ca77150d3afe45c849911753af647e8ebb91be239a75cc909099e242a75bc0e518592fc67038bf11add3ad63288c4a9d2f1b0c30185190c7a3a5a759c2ef0d713ac6112822118513abe0c1818518513ab645c849711753aae4b68c1512dd39be5218e6f14892f861c985c317c2381a5ecc5c717b216f26dacda90e9a36d2754c83510663a9e07180e918593a966e68c2a9d471ad40eb8da49d43285c5154bc192da31f44b74e7b80ba39ea5e4cbc91782366274fcd5b0c593a7653d8a8915313a6e6488c2c979f2adc1778ab8978f2f1c5e78d989d33239c47e4bdf8d6a0e642e18c0d17be368a74bcb3d17f236fa74acd9f0e5635625e5c6bd0c7a14646de8bcb1be937f66608c2f0a2a37f2749c6b507e60e446d14e91872e368263ecc7d03f21b02747c64d0c7218d2746c4dd088e1362745c34718b13a2622d845718553a1e228844d18553a1601c8b2e9d07184436382cb0d893a062888e009cff114c26c4e7d8d6e05a40218e0e99030bec6408da6965f1acc0e78b2e9cf700e408d8de09cf337443808d929cef05940b48c2c9ceb021c7014c8199021b0a739c4531ad139c636386750c06369a737c2b30bca1b02736c6090c1630aa735c6090a423802734c18b01da066a733ca75150931365358a47189939965118a349cc7389450a4e6193fa285272fc9fd141d39764ec89ee9cb735144e14c67935a270a6a8c9ad1391354e6a98d509807243c4914e1b921e24a270cce1911f1388e47188f8995b238c47f4c95992a235262fcc5f116132a644b88b0995f317c4554e27912e22aa715ce291c562892714ce251c522842712ce251c4e27fa712cd731c4a27c26b9cd0f1ae6276a687cd451a1e27126a2cd45195e32a465689749a8b35144d74caf9c4232bc711893a9c43387c71089249c3f387470f89109c3b386470e88fa9c33386470d88e49c33325470c88d6992b327464a88c0993b317c64e88ac98bf329462f88989a6f2c6458b8c3100b633340174c438bc2310c69b4b9984ca160c2c2825f173135d624b817b1ae934f661a860b096a34f260ec2c1052d323e18a82949947328c6474bfb994620945fd8c1d107532966518ca51806209a69ccd3918cd38c669c8e309c5b38b47184e59951a2a7a72bca8f153939565468a9c9ca729c45404e5194e229fa727ca3f18ad393650e8a309c97286c5184e49943a28ba723ca1b145d39164fb8a089c87273c4f24e4193a2279271fc9d113cd38f664b89b898f324bc63c4e3b926231e271cc905123538de483891c9937) (ReplayFast.packedGroup 6 0x3fda687cca520361fdc6878e5d203a35ca781cfb71c623c0a77ccf0118763be25f2cbe517d62cf2817c91511be388a7f9d02b1fe540b631f84530c59364e31e86bd1dc618fc6c986b6a05719d404386c0a05306a43684e0b8d720d7432a8e0a9c37386c65850278c7a180c3164b41966a2d04684502596aa2d0c7ba502396ca068a810cc0b0d7d407e3018e16a03b26f47c189be9f6f2b747db8adea03727a480d89e90b2227aa80dc6c104da27aa7b5c9031ed540660d881ad1859405e230811d0d713296467818911a13bc63fb8f39202a3bc44048ca4a02b0aac7005013808609346b6501186260c346d54e9d94563a72807cf6115114036633900b9806354a700c2b905453db66158f6d1c013dfe2d085990b1e3dfc15150098fee1ad440f8f171939401e3fb8ca51de1401679d89ca9d3b3ebc74e50038a8a15246154dbf8d8618f46df5001996e069c7884ca5994a328c78b88209fff336c59e4d4193a635044ea4ffd9962244c4934c8993a632244ea4ffb9ff636ba5a8ce0316a237b25edce3517b62f3c5e08eab1c5628e2658ce351961354e71a8d52996738d46594e3b9c6a38ea63cce3518f1343e71a8d0e9cb738d472d4d739c6a35ca7fdc7371b553ba63378ee89fbf33d46d54ee39dc63f7c35e4ff9855e1b027fbc0591bc13d8e01f817f1ec53de632a8f789d471ad402f8ea29feb0ebc26f84d89d77245c7b58d7f1d753fce67a867703353c067ae8f0118593fc645c849f11753fbe4e9858513a93b5e4e989d518a23b5a6fecbaf176637f27f6cc3f185d3a362538e8c9ac32d346b04feb810602da7f4cba1174a111420e84271cd9348e35f8cb71a453f9e35f8db90dda316a690c9d31a4227527f2c6bf05d6017c6db4fe39d660b6c3194fe18d8e16846d74fdf85c61b0c31f86b69c6b24d472789329ca7394c71a8b83115d38d671a88c6970722e445d88a70e0a2292759ceb30d8939b67368ea496fb33d433a8dee97d30ff41ff8c2e97a72f4c5f48c2a966f2cdc5998dd49903320430186c296f32de45be8de8970f2e1c5c18de89fbb1afc02f82b91b6d3f6e0b581670da13f6631a87330c553f5e4498ca90d6e230c4628ec5114a389a7eac4f1075e368a73fc69709e20ebc73f4cf7875e13626b5cd6b19ee1ad27e9c08703353f265d18fc89fa31ad42fa8d129f9f06847e6c6f303453f2e0428c2c9f93356c6924fc7921206b44854fc58d8237a43798dec9f8715442a98d0a9f8319d47de4e9f8c7e3a7a71bce3711e624027dfc5530c593ef63638da70e7236aa650c3b9077a31c279cc81f0fee328a62bcc571e71394662b8e50996332c46504c6398c6231a729ce3511913ce679c8e529f773ce453e4c9797b6288c51c4c9f993e2f0464b89ba9f73327c4db4f3b993e26d25edcbdb1e75322e51e8c8a9f6f1a2435d4eb385da1afc32d8eb29c9f074435b81d309d61aca7c4cba71f1138565d4860d18fe38547278e009e6b0ebc79a4c4b8ca6312a7adccf51eb53d9634286ba9e273c4c3634f29975a3ca2735c59d1cd535766ae86bc9e5b15247964e918b363a42644c5831a8216146444bf795222a4c5fb8f649d6b17cc75a4ca99c6632a26dacdb50d8d3ed62a98551185530463208c109f671a146d44fb1894e369a7d7ca3b19153eb602e8de09f571b1c3a1855318e236ba7d4c6030cea36aa796c3591e593cbe1ac8f2e9f4f36d43634fa58392067a7d1cbdd19093c167828e5097db3e1c5f686d09697327464a8d4d1d8a22927c9cf931afa1b026b5cd6b06be1ae25a3cb471696067a6b0c6b3010635827d0ca271f3f3cec51b8bda9f3b18945494f9b917205e445d4f9996a22d5c0cf4b4d969a2d4c0cf4f9788a6138426c8f95895a12ac6154f93943e0a445104f9196522c9c41a88331d52036c3598f170d693e3e63e8dc29f1b13c435a4bed93a62fb44ea4f8b937e15d44de4f8997ba144c7004f8793aa274c12b82611f0b1afc6b886bc9f07274c38989d497db2fb412d86be9ccb39947724f818d6e37543748dce9eff0a9c3604f7d81b210043594f7b823e04846144f79976e18aa7bbc227043e1afc2a086bc9eeb2e146164f7383362d3c0d04f718d7623cc6bf88fd12253bc6359880b1de13a7669a8f391d393dbe34286ba989713f46254e858d660aa474286b29edb165c2cd8c2a9ed7246447988fc9a5f34bc35a4f699bc230a27b3cbfb1d7230ba7b2c2d50da13d8e35b81cd1ba53d0e7a186c49adb1af46b6870b1b893d8679c8a7a9eb719d47ad4f5f8e1637ba7aec2d70d89305666c85bc9b5b336c6d64c7d98fa305435e4f5b8d820abc0438dee9eb313c46b74d93808a364a7abc05f0d693d5635c8ddf0dd6359a7a9c0ed039e066a7a8cc7d0a26380a7a7c2590da12f560428dee9b4b31ec5a48da4980f2efc6038bd49e9b26f435f89dd13be35c44d48c669e971af402282df1bc53a461dd8e909e9322e445d817b02fe30b269fc3f31a7d366e6c98b5f1ba5356635a8d590e52366a7a3c19b16c2067a7a2c6bd03ee3722746c4f51d1935ae0328d6b0d7d3d0e29182010d7d3bc66518ca51de2207a7a0c2fb1c05322661e8c2e989b17842f486d29c9f31f435e4e15982a38547004ca7979e229c35c86b711263b1465388af11853c167828e4e9dcb3b947828c4c9b0b36146444bdb9e0a2f6a719cbcf1c65)) (q (ReplayFast.packedGroup 6 0x40a68148251190d2d9e5b38b5d02c52dee6a78b7b1b6d33de27884af19ed3d3e35981cf2121391e6048e46a003091c126900097bf07f4123824497872f0c5ef4c879212242c6438bdb035209547a750019c0a400284fd063213e41546288bdb201543660fe8c2ca1af0e6435d4cf789c233da7d9c6c7095e3eca86ac1711859434e02b8d4ea1a31b0c31f86031679433e07080e7185941667cf9059144d3ea67d486c6a19b0b6461d4b6396c60662702c1af035630b25ffcc6d191a41a27cecf9d15212fce5f98bff1c09432e6b5805f1b3931b6654906918da40ca864cc5317e1431e0b781731859431618786970d8d430e4898cb2a18313347f69018a12f3cec84b50bf834a376285ec425083239b2703c3991c0d42ee7cc8c2ca17327848184e1990121acc35a881f1c323c5c85b4e178a7a385a85bd00b1afe34ca85acee3167942ce6858be71abd42c66b889a8a15f1afc4de8d71208542b675c8d759e3e35d261dced718763482855c3990b8542a635f89bf1b023bb2838cf67196b30e45ed4fb79f6e32d270dce1b20e2387a5d7cbad175d322e5138c8aa14f3ee44e54ea59452322a839d0731a413a267448ea499d71cb467550a5a0463742851c8351a5620ca850c3890b9616c284fc9bf0d7e26cc64f89c7134e3604831509d938e402c4d9509b9a9a388c8064d47870e351a84ccca31c4d425e4e5909593c240d2849ca0b1cbd424602282ab1bc9361617d8087033d3fd62518ff49b171ad41ae84f71fa134e653c8a87153634d469c8fb7196a362c6c28a971ccf29cc733508f934e327a598cb311851423650c8a2a9b631a1c6d84e45917205f445d4c9f9aa2418c81b8d71137e319a699c8df11e63cf2800d001034a3c42814c9091216321c8144d759aea22e25d3cba7173e34ca73fc4e11cfd3a2e29f83ad1d153fa65d484b11fd138ee71d8c9e98f331e464f4e3d9c7638f2655cc791c793ede7db8caaa06340c4722508ba062281281ad0311405318e63190349ca7394c81a4cb3925a32ca819c8c520652f065e086c0a08f411c35b5013a0261af27b1cf630d6d37f65da8dfc9eaf17bc35f8c1b0be23d5c6a74fd59faa1ad27e4cb9f1f913e265d18f889c2b2e9c70a4fe39dc63f8a641ccdb19052f4e5de8bd29a6f048469b4e9d942e3a72837c835106641bc7544f598d760e647ac4df78b1637da6b9c21d1ae5354e08d811718513cf679e8d52a113085438a90149ae7046c6b9508789de128c26c50859226386a658c26920f53ca65058a12975f1ad45d78f289c3f387c6584bd79b4a32da6cfc6b51a7e367c5eb50839a9a32b266ac6950a8e17c466a508196d641fe1cb8d2e97233ddc7da82a2994f329c8194fd79fae40ca81bc9df206d2e5e5cb8b910da141f635c88a71d8a343a83dc2a7054541e678d8edc9a0b1ad427b8d04a0ef20d406e8832a0eb151c34a8e178c06385a839cc3d1dad41c66bf88f4a0df30fc5f44e5b9a62396a836c54d20cd3d367dd8a88969726a435e86bf137e36048214fef93a627547f78b4a9f0740dc7c18f4c9ddb271c8314f399e72401c7768808a0d724ac6594f0195223c0454950418d7a01148204bdd98ba2f743195069918640ca833c62f0e9218aa832cbdd176e18ca7a2c2471e893f0636386031f81300e6018d529aeb35d445d506393ba40da830ce271a99417e5008a12a0bb067437d819e9cbb35344744d159a9a388a6c5cd8b1a2940368068e5ca0b726cc4e350599426415e4ee9037140141564e9825313a939be7379036978319d45e04dbf8a3236fa829c6b7038e04647c0505185c21b42817cbdb187e3d9a601c8f30d76202435986b5103e386478b8f3d180635fc46f4ee5917222ec7a48c3b1dc93dc647488f31ee223f4817504f8cea19b2826c9271961386640486b30d6a207c78b8e189b93372435e4ecb9d9640da6e4cdc90dd2371a710ce211aa5412e1a58d88a0932a4477c8a92a08f12342108dc09d6f037c75b4de18076378272dce5b1a1e3974822cd81134d410e6338e5ca0831af41558de29f631b1c33d8fb09d1b1a5c7464d339a1634ca81fc6b50bea0e646d1503d8ce23e9a81dd039185539fe2578e7ea07330c46834c47896238ae2138dcc9d57229475586b89d9726fc35f86bd135236047654eab995e3aaa781cd571e0536f62f185191b792f3e5aa8c2c9d57353477e8ca49cdf26fc35f89b3138e39ba6d8c5f91b612f0628c8d469dcb125c24c8c2e97b7242480c890a9e5334fc79483551b3f1cac6cf4beb987630ba598cb3117d53a2e1ad8e8a9697160c6174e2f9c5e3452652cca50fee2d2a80dd01b194a1fdc5ed4e35a0361fdc6528e351dca2f047558bcf1c5628d278acca50fee3c5272ed01b1cb9351665287f71c6a351270fc7f7194a387a722d01b1c89302680d8c0898bf1fdc62f4e25a0361fdc6528e351c49396e3fb8ca51cb538663fb8ca51c3138763fb8ca51c3938a680d8ca50fee38d47144caf8fee32ba710c7f7194a388279ec7f7194a3cf264ac7f7194a325264ec7f71939328e3fb8ca29a9b32946a64c9b994a326a64ccca5193223744784e63a03632943fb8e351cc53ede7db8c469a2b3edc68a5037a03627ca81acca511b540ce65288d8a063406c4fa4d0d88ba18f434b86030a7a34326a5cd4b1b452fae0268de09a6f00f469b4d73807a) (q (ReplayFast.packedGroup 6 0xf5c6d0915520821aec5d38ca3103e369c636900710120f4c79f83d71b42455482086bb174e06241e483d11946207c6c89069115e229436286bb09ee086458d8c370732332c21384831a0e0fc460d91389b4f1ae435d81870312086458d8c370d8a1a146d7860f1a0e339635f82b9227141066798219200e20241558b1f1636328c40f8e4f0d6e41043618313061a33946d3818909a6070c0638d770d763f043604da78c062c7c58d8da71ce21b0465c8dce99cb046409988a51de322e48a55155843231b4803880905562c7c58d8da11946207c1e98f3f1c9e455465c80871aee0c4c1888ef1017e1afc05b853d008a1adc67288a7115e41a445d8467229e3a2c8a98c70a2ab31b4803880907ae0f4c5e086c2a2a72e9c35d51519b22339483486bf115e1b1415c9139114933ce67986c29fd7034c7f5514f88d6119c3164ef588be154c77a4da18d2a31b4803880907a61aec6d083c907ae0c342cc914f1f861a147d5514f8be217628a6c6b9114a36448a54ed998a241aa5b0c6b701de2d840d04eab9d56388a825c4db09c61b4a720cf771dc60b746425105a20a3a6a71fce3f1c8240744e54e27a00e389a661c3990bea0fc275cc6bd17f63ae4661904b1db1452e45790689fbf328c80388210762202a6c2c087033e36147ef51499d6243c28a3c181092a1ada8a2c6c70d2e321a608c6bd069a30427b6c51f0a1a3db2836c65520d9450e480891697a319045e85141a0ee40ba89fc54721b93bb635f89bd1ae23bb2649c6b509ee324a694cd291ea936b66d686c2a1ff186c7154fcd99b63f3487f4e879d0e33da89ecff117d540b634b902c9893138c3478c48a27712bc6d94dcf99ea40ac7014dbf8d8619d46df4dad99b636b43a58dc298273acc1748c1296c32d845b28dcea2731afc0ff8fe4a26f1a5c3635135873217c460650d59eee086411490d4a2671a5c813513183ea37226dec3471b7944be0b6849b0d6d434e35f8cb705d6434c7864f9789e23e5a896cb2b164e1adc0778e7720a53466771863f1a3136f66de86bc969f1b047cc8085169e383273ecee30c7e39f267ec24719f944ae77190ed1bc544a68018b38a24f1ad41fc85ed1b453a5674a86b4a24b07dc6e45123a2361b1a668c5e319a143f65ab8df2a2232b2c8884cc78d7205a46634e91870a3a4259bcb3719c22d1487e4fd58d6a306c1cc8fd499fb07dc6e34ed185523b427d6c03b1f59359e35c8d670dde33f25f5cec717d63d22890c6950b4616946748d5b1f7d446e301911aa23f365461c8e9aa23b021c5fc511b8cee443a88cc07d0122379a88bccf505ee36ca88ac4d709aa443a786cf0d18593d967b285bca1af1ad462990d71b39444e0e48eaf038544465008e4ca1273e7c8498a28994b021c0cd8ff305f636aa68fc6c70c06347a827c6850b1e180c8274fb198aa35ba736cba9174a336c73686c2a1e71af48798df49dcf3b9c6144f258d8e3c947d84eaba00e3aaa78acf15194a1ada7b8ceb90d7534be35a83b10be234ba631cc631172394c79f889311221c0c45d4e1b9c36353264acc951ee13eb658d8faca13f427c35f4f35894e3cd25aec22316b9424684886b29feb13c47fa510f8d8e36cc3a38da69b4316946d04ceb8d7633ac7044e7b844a39ea860c4cf218136c627c8db09d373a6c50f4e359c6a2ffa636cc6d1fad44365928b211e91442e5958b271e9144266308de4a20f33d433b902b1ea52ce630190dc9b7336e459c8db69cf339e435b508fa11e1af2679cc7d03ea33cc3604ddb9bb61b02643cc870d8d441661e8d949dd319cc77451039d6618ca755ceab20c144063a58dae99bf1afc66f86ef1b71310e2e785ed18853cd634b8f34a1ff336c20f81a0a1fb2cfc6ea50fb8c061b0a781ca9515963c0a87cc6c1010e380c622c6c30c06437a74dca211f263a6a77ccef9188943de5c28fc4a1eb0c445504ddb83ea380a663c057198d34a635c81d71a512de635a82b900be369285ec59f0b3a42f467f4b87970e2de46ed50f38e4636ea5eac6c105fe0a345ea4dd78e02375a878c2a91c0143be62a8c76a1cf439c36350ed8c7e18f435b80450d7937c635f82eb00be37c47f2502d8c0640b25ffcbff1fad43ae36390e98d361664873cfb30e963c62872c6030d85438e34b8f26a1c332dc800808520b9393650c8e4d1e0a39547168fb71c5e34d454c8a891ec23ebc7948a2ca1bf33d417d8db2a1bb18f46424e35a0d236447eb5061914a1ae435b88911b2241825fcc18705f63d1a5fecbfd17f231ba6d0c4b31b4138967128e651c6a35f44fc4d438bde350a7afcc2d196e07f47f34fd3839e3f4a7aac6b91cee30b407c8f54969f2d3c7af50db81da40040d04df18e1e372a7d6cf331f593d7e3608b571ebe37c25ffce330d72229c4578bfe98a3239c35d89031d7537c65ab8b4f1be141565d090bc9b7f36fc3614b5d9eee085486ad0270d793dc68038e33115e41a47b84ed38c7e18b2751c6b505723a8a850c5e32141386e70e8e1a9e7b23d479e50af934e42ba855c5f121553d2645c88bb1e921adc6c886b91da64352643c4af1b5d33562ee859919a931ee35a805f03ae0ae463d4e6786120c2c3684e1f84d23f826a6d0071c6622bc8348e271a9a3dc446f88f31c3d35965908b23164a35927c4d0031f1230aa6abcd571cce2a5a5e8c34d17a1) (ReplayFast.packedGroup 6 0x1afc10a88931de238cc7298c9917fe45344768e371c7a1aec4798eba9a4b32644768e3697ff3bc47198e5319322ffc4768e371c7a1aec4798eba9c6b33fc78c4bff9de22ffc71a8d251fbe1a5c44984531c66394c44886bb11e642dc71e90870d2e224c22986bf1e3e3f1c5fd82b921a61b12843c917120223ac46f830d09ba421c5b386b519ee0ef46508f0b19923c943604b678556046435f81cd008a075c02f82b906120c2c3628ce11fd62d9a5fdcfc717f61ad440f8cf720de202c62f4fdf861a1b1a75dc8ed12023aea692cef11c66394c48f90b719553bc61868ef0a27332f405b4ef19946401c405882111261b1c77886c51126112489c8d250d8e3f7c35f8f39200e202c651881f10423a0c8308e8d123e32ac35d90b7094a318c45281d7222630dc7488ea31855418646f8c9b20c239fc35d50618d7e3a0c48f8cab11e642dc71c8c631e3e3f1c4528cb703ae0bac7f381ff22253bc64538c631de239fc35d4ef1923e42dc65551398d7e328c40f90890d8e0ae479c9007101620844498e83227239fc35d5139923e32ac85b8c63114a075c89c91129e73224408c88a518c6070448f90b719553496803880b194620841ac85531a493a0e10b8e831e7e38cc44881211e713a0e58b82171d063eb44528e3d1de222bc83081211e7238d447686bb1d7623cc4805061962e085c7418cab1f5a1ae448f8e3d1de21adc830914d088e328c80388ed18a21aec410880b11be0c4c7fa4e839de2326410b8b171c6e23b47418b87042e3a0c7788c991c6e23b458d8b171cf645347bd8df6970f1adc7d6914c9d072c6c58b8f3f1c6622447bd8f389de3394c6318f3f1de222928a7cc6311be32644758e36a16f23cc35d8c991c7238dc6bf88df11d541867198e5319322c5c4488c6d11da38dc71e8f6b1f5a41844745091839a424270ece1d216d42be85786bc996308546584f3da056441c7fc8c28a16f42dc79e4f2f9f8e447a65dcf770a7a43c435f4d979fa6073c0778c2d197a365a7a9c0871ea538260cc81ad1c113e0e1cc85f10b7942a68548f8320c5319e2d086c6a06f418c81b901d18cd44668058d87a21a3fc48174ff99ff2376a89cd1390d893bc673d88909d471aec27b84271abd305660a8ea2a2ab1b1c2cf90e69c9f1ad42f88c929bef1adc79c8fd69db7307c61c8eda984f0a241418fda9e431acc04382af03923c8283fd07f0d6930863428d0b1b5d3dbe7b78bf49efb20d44198f911efa3222664c42719912e5e7018de917162e5a611cf770bae0a8a612cc25184630846138c4d1bed376626686ba96cf0bac65b900101de059407c8b671bb12e9e35b863f18dd375e6eb8c76a07326fc35f8e3f1c86411479d4dd19eee085486e86bc99db33b46e8515181aa365e01f80b69b4336846cb4ebf9b420c343634d97861a1b1a6d0cc6d1946207c80388091b42365c2d0859d0b3e163c3608ebf1ab645446cb859f0b3a3afc79f8c6d0622356c803880907920f4481c8ba70d7540e645388af20d222ec23590390626302a8a8c6bf21e20c4c5ae86c2a07331c430790389d7f329c6cb858f0d82167c2ce85a11b4231b4651881f200e20245db8ebf21e20c4c5ae86c29d7f31b48038809194e0f241e886bf0d762e9e1ae84f71985365e1888313061a365c5d38c6d1946207c80388091d7e454479f914d1c9e455466b8f3300fe049c6198ef1025204b474583131b420f541e482a904d6361c88c8cbb018a35dc7bb8f2f114e22bc83488b911763fc47638f49029a453c61f8e8318e230bc5c38c5907c63b0a6cbc6c11b2e3ea43614e078d0a381a756ccf51e8d365e34286ba9e5f3ddc7978c711ac6453c64286bd08da365a75fd155061a2e9c1898c6d1946207c80388091e7e393c35b8ca71d162294457906911723afc15486bb010e1b0c3018fbd1fe604bc09c81c3017a02da75fcebf1d5a401c40483d707a61b046608d010d85455635d830d0626439c3614ba785f20624189915118da401c40483d31d5e1aec6188ba718e21a146d75151862245446538c3722aa1af458f8b1b163a36846368ca3103e401c40483d707a6454c5e091550d7a18f43614bc18d862f043018cb9062645248104e8b8232335a8a9d153176d45468aa86bd1b4231b4651881f200e20241ea83d707a63cfc72784e509c213a48a683110c82454435e83110c820c3461b81890d762e9c7458d5b1eee2ddc1108b711a06362435f865119f231d481e8fa70d8233d41548e749d17453435e8c370c82356c18986c519ca3a2c6388c0aa2a3335c8a8831318ca3ddc110862f1b121afc32686550afe338c4538ec7229545468a686bd163e2c6c66b831118ca3bc41899151114e22bc83488b911763fc476384a119c61afc7ee82b903f635dc6fe8beaa07b19fc81e4ce38d7a190429e8e8b1816338c6088d8918e230bc2bd85630ace0e3467785bca2ab0c4479f8c6d200e20241e983d71b424554820914d1946207c72784e11b4e335c77882ab04320c4c6798b1b186e2dd46368ca3103e401c4048da10556086479f83d307ae45548208da7062613846798b1b186e393c06382b903861afc63291571a0e2e9c35d4b7585462dd48ad8ba70d75456e6ad8fdd22ae341a778c151029e229c77851598c06302a8abcc6d200e20243078c0b22561b0a6d3c31318da401c40483d31e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x36261ca8d4a9e073d847814cc982d2075c6644ddd98123a4272bcd5b181542363018ed29cab39248318f051caa2804716908d1cad39067208ddc98971a046254e91937a282c7484c158d0a15d42b98ed51829340e2cf859d16ef400c7664e919362429c4e38e4b1d223a767828a011caa418c7168f2517563edc8828e9c9caf3edc7d78e56970f38b45c34bc19c5e3eda62cc8b911763e6c7a4817518b132366469006a2a72a8469a4d019786330627684f90da536c634986511b6143be8778d3a9d873ed474f4c5985060a243684d219a42397a7cfca830d8a2a6454d8a9115262cec54382d91f3d37de5058e909d1b395474650619c5a41825c3d01b1f6d3236646914a98bf328c6468c5e9caf403c72b4e9d9d3a38ba78aca771e2942c64de86bf1c8642c479d4ff58a423b52748ce4b14263c1471c8e551f5e3a36716900f20c33edc72bca99203734d47174e299c5228a480d4c97944e325a7ddcfbb1cad41a67dd8a8a9ec33d8472b4f159ec22a2a71bca191459392e50b8e4a9c73285c5164c9b993638e264ccc991c6d415664d8e369c5b2b2c7164e31959638c2717cacb1c5d3cf667a86751e7941e658b90789c6b38d43634b4f968e2d345a74f419e821b027c2cf850d712f7e10a8bde97532ea482a4e119c221ad2654cca91e293eb658b8fac9aff35fc8534ca9a00e32a25e8cbd10d6d3b460e48ed0998713c41d78cc298bf317c8344e8398123922776c6bd134e3bb2854cc531b453ad62798eb4a0f7085483d4cc386ae0fd466151258d7a0a9c8924f7da0c63df48545097934e1af435f89bd1ae2425a5c1cb8320153bb64d88eec9fdb3b1c7f88fec99cf18146734f39906a10144194e2188ba19548334f7d8d6a20847be4cc980a63422853c9bd0d7e429c6644ee79d623b9a7becf7d1c4141be4d989c7215134865d590429bb3242c6ec8908975b2cac5948ed697572eac5d68d20976b2ecc5da8d209e4b2c845918ed6999342548588e4ca10f1b1c25390869fdb3fb47a451598d2e4562650c5710aee18d25b3c47f090e18ca613cc2718592fee6b58c550906377a81bd03714013bc64578ef0a10f1a5c8914fdf96ae3102899c53d226535fe8538f089a4b3b1c6984e4d936240ca72ece5d21052dfe5bf8cdea06b30f476b50339cda40ca77ec5391df93c3e2cc8f0e9c2338fc7084ebd8d7623cc2528ebc9c23229435c881f0d66202478b8caf1c213e7e7cf8a769e13425478490349963237c844508fa152423a7a0c0871e813c3e2ee8f0e96c726cc6a84cfd99fa1af25b4cb6916c53e161758ebaa12342443594bdf85d6017c15c8bde9a832ca459586bf042a0ae48694efd8a2239aa708ce5d117622e435a881f1c223bf27f7c6c719fe439a690cd211fde1af46c086be9daf3b5c6a08f849e331b1c2ce8f18a03b42e480e9030a29b401c8a68892a11726a44d886bd14661afc4df8ecb0572271c8458a0119622b2c7264e3f914a38fa726ca831c992e0e89e8d14a067425481a901da03a271a6e5cc5b0e22372a6a3c6c10b2a351a77ece5d1dfa32a2672c6b305522cba58ec6bf163e2c747588ce49beb15bc2b58df4a00f401c83490331706389a6ebcdd70d7131b668a90849e6b1ad46f280b7075e0fec6a54ed1810e3b42844d0831c3641327cfcf9f223e289a75dc6b900be075c5ac4da19e7e2ffc7198891103e20240e78e8a9ad3389c44881c71d16439635a881f1e2e32ba778d069191a328a88dcf770a8e0a8a871cd15191a388a75fceb305d218ca862d06b20713f5e7138d149c3723cc68a4ca3994641a48198b83213138fe5ff88af2066453444990989db3326c76c4c5f97fe317a81ac9e32069422e4f1908aa063278c8184fb99f7238fa736cfb913993cee79d8e3e99672454659504d922a4132631cc6311d5394e72988ea995b394c4764c999ca6326278acf151959388e78a8e2299533c544745007a00e32a2719d0071c65328e6518ca89edb3db46154f0d9e1a1afa610cc210d8d2e865d08e6c992b325470d50558962415265dc547197537461118dd09f9b107c7e6512b8c7a44aa668ccd10d79373e33a8dce9e8b3d1435e4fd585723f5286bc1d721ad3eb610b8faca13f427c7654d4b9a961ad27fdcffb0d8d30962018c2498f30fec05b4f0f8a763c3a76cce371db231e285bc4490c821a542a3862ca1d31aec87488931e7e394c85b8cab1c7a247c7eb90b7218a32aa7ebc8df11d631446538fd71946401c410880b1d7e0ebc18686c7095e438a862c91f0d864314251830d22361b1a85bd0e911263cfc72990b6a1d343a4778831318c60c3436388a70622112436190e51ad143a677890b71956247c188830d0d8e39cc3614fc98a9e3f227fbc21d1fed2ffe6518e329ce71a5c3018e729f930d6c7e44ef18d7e3bc479f8e5319322ffc8748da10d7e43a45ff8ef11e7e394c75d90891de21afc5ff90e91d761b1c79a8c6d1e7e394c6928e3d11da35fa844d0890d8e31b46538ca3200e20844058e7f0d75422669288ed1afe38f26d0c8df11d638dc71e8c5118da328c8038821103e202c6d09089075e431436386bb095e39fc7938ca69e6b328c80388211e6a202a75dcf3f1ca6422440f8ca318da34944768d7f1c7943a635d8bff061a1b1c87486c29aff1aec4798d7f22852ffe7788f3f1ca6247c85b8caa9de3) (ReplayFast.packedGroup 6 0xd3436385e30b1e19d428c8cd11aba3baa7d1c58f1f81384618886bd061a1b1c3618e110a8e1a5459c86b9204e405c0e386b30386075c66a86b49c4b2eb47928bed1c4a0bfc7e5cfcf20ba03bc7e54e659416397c7324e11838e1b0c18686b31c223e8c08c81c318a6075c18886b50d8e1aec35e86bf1dfa3f441ad86030c7a0c4c61090b31815384618886bd061a1b1c83186c31c223c2435c8e9715422a0c51989a71c393cb63638b390a92180c6578c4719fd38761898b390a92151470e4e118d6a1b0c18686c70d7a1acc35d8e111e5a343c67f8313195d384683188df1c2223cc47e86bb14e642844fc891f134e20247198c991956394c7b5906b1e76302435986b51e2e1af4361863d061a1b1c3018aa115061b1451981c70d72229c08c8ec70386413462981d903aa393460b8f0506260c2462689bf1e7228047948f5d1bed32be31e86c70c062ce42a28caea1431b0c18686c70d7a1464359858f214215246df86ba9d2f14f41898b389f773d341898fba9b7f1b1c35e858f0cea146477585452143180c35e8675214236fc74b8bca9c3b1b0c3638603123e1aec6858c21221e413c2cf8cff13f22edc7518c470d6a185c7848a73152638727aecfaf15222a4c5fb900f1eba189c7c38e5920e238b48058fb7208638bc7308f9f1a6931366508fd0a1671aec2ce90b319fd3a764fc89b11c9a271c60b8e9d1bed44fe34a913ea0c71b0c18686c70d761a141898d1e9cab425472a50cd95222a4c59d90cd20c5332608c8cc89af71af4484890b1af63ae42688c4c9c6f11942a4862ca12739848494f299e5238da60bca0b1c952f2e35e85e30a3218f45e58c1721e534866458d211d4941de6ec900a9a671ae40b480571bbd384635986b51e2e207c40488e718be38427b8cf1f1ee1443640f88910d6e237c4048e232219446646f889111e6388c35d86b7223234ca85bc603216d3b1e404881f21ca438a7b7c189030e3dba712cf251c0a2fb25c2cb851be53fb686b81c29feb17d42ce8ff49a4b3b34844c59f18413e464048f909c0f381c35d505f9a9a417a7c8cca91f22237c4048891200e239c35b90891a4a2ecc7f64d2591be2024448900711ce1adc3598ca91a4a42226a6c8091c4e237c80388e711fa3532797c3091d192ec65908b2321a533ae65c907a9a6307146984f958d7630ac7ca842719d5427e4df89a7220a26c44e3882111be202484f8bb11f22388a86ccb1d1d5e3c225d8c8df1012401c47388fd134e1af435f86b31e72418c7118bb5176137560e381191ba942ae2cc86852155417e6bf905e9c1b02140d7828d1c19369668786ba991f323c60f82929ebf3d7c35f4df18d7e1ad402f8df11b4a436276ec119042a017476e4ca991be224480388e70d6e32a464e90739ffa3c7c46f90891ffa3dc67b88fec9ccb269c35e89bf0d7e237c7328a1f14423e4c14585d51e9241cc7978e24a21b269c35e89bf0d7e3b5c886910b1d8e3fc48178c3b20193b5e40f89bf0d7e386476b4cd18d7a15146684f39937e4134764909e9a9b34546a64cb391be208465188e711e623f435d88091c66394c62886b50d66430c6598f391c45441646f88211946239c47e86b5101244147fe904d187e2f6c83b8e229d57237c7554f09838e3a2a755d0832281441665188e710121acc47e8ffd209a37648824fe38d7e2dec7f18f449b1f0ae483d4f579eae2dec6c74d4d90421ad440486b3210a3ce46a64c999ca63262724cd6b16f53b966bf8ee52129417e4d88ea1138e3ebc831905f1c9132be6428549184138764048e3311be394c8a68c51193238f435d88210d6a23cc70e9039181226fc80288e711fa3e8c6578eab1e124442657c8df1012453447388f311fa32bc35d4ed791be202435990431dae2ed461e8fc71cb532be8268caf1ae93aae4d889bf138e3aaa5d8cbb120e534c60e58f1097632ec46984d0f89623a8a76bc8df20862eb47928ed717b6343a5e8c44909ca123c5e84f09a12a3c245d68f2520c32f6c7fe4d75914a35d435c4d579012355c3594e499c923e8478290609d57237c40486b320c6427c5da8eab1a623e4481a4d0f9f22343a872c80921ca1aca84dd073213542e685c901d1b023c1a772c8df175a3c945da8bdb1dca31b2657c8df1012453447388f311fa229435c8caf0d65387646f8809229a239c47e8e331ca6314435990c319663ce47554d578d6a207c78b8eaaa283386c6594d758d6e22446c88fd6996b32d46ba4e319cca38c2830ca7720c132be8568caf1ffa3ce679c91409dd7342c7754d75914a35d435c4e3194f238c2638cc7118413c0e54c8f029c632a0c72c8a87153638c47db8d571c5d34e653c906915063d9c69c4d759c3235d48054cb59ee2402a7d1cfa3061a1b1a71cca0b13f21b047508e39143e2884509828b140241bc8058cb51c3941868348fbb9f7641827d1c6b90d7e1b0c18886bb20cf0c3418986030d0a419c22c845f19fe40446d78c210966152c73586191f45419e301865520ce302c2a7854b1842342c67f90ff221d44d631f84490c653d9e5418e58a20b34c47114d219a42441270ed00b1c3a3d9c89a88209e5f37647974e1d91be402c8a08e1ca15b23cc47e86bb1ffa42b4844514d9c6645326dac6c70b321a146da4e8d8d8a2a0c5fb8e8ca0372a1c7db8a9b203533e635a81d716f1)) (q (ReplayFast.packedGroup 6 0x2cc271ece3d030e43d27ebc6b9114e3f5a87ad0f5062638f40c491230d85300e35b86b91d8a229c449891f180532d67118cb4a27f180c89f4e2390121acc35a881f1e2e388a763c8a70d721acc35a8f171d8d32c66588ec519513f5e7628fd6a1eb38f40df86c31c7a06240c386c70d761a1487a859921c536a63638da91b5d43d687a8e3d0d76061c36386c318d21afc188906698d328cc87a8e3d030e1b1c35d868511e6202471988df1932269c48f8cab0d86062435e86b30c0618f4189831118d236bc8878c851542419c6ae89f90b3a167c339866f0a9226fc35b8893176e44a4832900715063cb4751864f0ca6239c30b88211966441484f90a311fa29cc5498c9d1e76401477290b9222143d671e81870d8e1aec34286c3031243d42cc90e2a2031b1c2cc8685062644046da50e38d8e1a543018daea1eb0c4c51988091c66237c64c89a7123e32ac72986b9114e3234628906b1e7638f447988e711fa061c36386bb0d0a1b0c0c486bd0d66180c31e904f1b5e27e42ce90f50b3e302487186bf212e14f460b83111c2e3a3c74f86511af61adc4498ffd1d8a389c7768d151402402c79490af212641a2871ce3d030e1b1c35d868503121b0c3018daf0b3e167482786c11fc21af431e8a330d7206140c186b31d620c4487181d70572017c0de830906160a8c77082a51922356c6818ebf21dd324635c81d7101238cc46f8c99134e247c6558e53114e3234628906b1e7638f40c486bb030e1b1c361904f13f2302487a86c111e6239c47e86b30d6e224c7628e271a2a32c44d88e4d1cda305c64886c70d761a143018daf21ea413c4fc910f0d7a18f435c89a71ae214f470b8df51d721b145418ef30c2a402c7c28a9314e635448648e5499233ce450086c50d72017c46f8d0902ce282c5418bf71921438e1888e3d101238cc46f8c99134e247c6558e530d72229c6468c5120d63cec0c486bb030e1b1c361904f13f2302434286031b5e167c87a859d0d7a18f451988f311ce23f435986b5103e439478b90e3209a393460b8e191ab6340c75f8c0b1a7626fc79c8a8318aa280479490692126443408c8d33175629cc6fb4e19901238cc46f8c99134e247c6558e530d72229c6468c5120d63cec71e81890d76061c36386c3209e27e460488f311ce23f435986b51e2e439440f90e3209a393460b89b1062243d451986bd0d6e224c7628e19193e28047948faf18ae3b5c4d3891f101238cc46f8e530d72229c6468c5120d638f447988e711fa1acc35a8f1721ca207c871904d1c9a1af44d886bb0d6e3b144498e19193e28047948c9919563cec6048c170d8618f40c386c70c0614f470b8e8f0ca235ec83e4ed79dae424c0c386c70d76062487a904f13f21b0451988a711e6247c7328d38975741247808bab1e3e403283ed06920fa424a71ece3d061a384484386c29c7b0c3470886c31c7a43ac35d4e3d862238f418686c70d86180c70886970d7a11746c686530c9e18f471b8b390a8a34b468686bf1eee1b143598c491b06443c3378f2705722f4435d8caf1aba13bc7f78f2d22aa071c2138ba11f9a070459b8f951996132486085b90b6a30943694bd18c061a5c22e8d8d0ca6193c59c85450d6e2f446678d3f069a13840db8cdb1e6e32fa793c66f0c061a5c22e8d8d0ca6193c31e8e371672151469686b5075e13d47938ee9175e412c74a85ed18861204749907f1d1230bc20c91289c7b1b0c1888e110d760c3436386bd0c7a38f435f915908c61a5c3018e371fdd41a67d78c5714e641a271ec30d0d8e384435d84af134e202471988df1932394c35c88a7191a314471e88e714661af418886c30c061a5c31e8e3715421acc8278f1922aa1a148738e351b06443c4fc8bdd18ba42f4759913316ba26fc73f805f03ae34fc7628dd718aa34f46e688930c2e389c5398a930d8a3aac07c8f3b11e63d64505911f1876302482f4e7f895e1a5c34290df0d721ad473f84f10d6e071c08c8c3f1eb2381c62a8d3320323f2a69fc6b7083a333a61fc6b509e20ebc61f8d3f1b3e3f547244f679aa23952624c6730c8a3122834ca7720d23d9c7168a832035360e35e86c70d82178c2c78d830a3219d46a38e70a193288474d911f0b6a43246634e718c7a39c47d484b50b6e400c6de8f889c231acc3618e110d6e418c68d86bd0bba191c18686c70b323c3c35f831120ea42dc34a85470c06335475986b91dee3b3435a8ebb03ae017c1da82b9054217645bc8f5718f5346e35e86470a22346a6d4c74b1b513c3e3598e110d6e1b0c35e830d0d8e418c1888efd0a761a543018f0f076a3b32831c6bb06220c3436386c30d7a418c77e8e110d6e191c301853d0626302c22a8d24a0c70c4470886b70d860c3435e83131aba1ae41868e110d6e1b1454183131416247c4d388091c66418c46f8c991956394c448900718a241ac79d86b30d8633444fc8c09154226fc8028a3311ce229c6b48b8711e623f48398a731d39357636386031ab932464df86bf134e1af45098f291f5e315c7dd8fa12126287c5108f93192217442ea8c5920e2426a74ec9f91fa228044df86bf134e1af44d88e9d138e43327e8ca131f3d2e1e726909519622eb45da913c9f3f305c7948f051f5e403c72c8f9f170d360e36086751b053bae3378ee9198240fa6aecfe91a0632ba668c6bd0c8e) (q (ReplayFast.packedGroup 6 0x239c47e891f1c66394c628906b1db20c4435b863f0d8e1a143018aa1166227e454186c51c7a1acc35c88a703ae389c8398fb918122f7c35f89bd214e302c6328455089e33fc184830b1f7a36a4610866f0ce6062477e85210a9639ac70a81c3135218d47478615038a19445398a9321463a443638c211dfa26a44d889c71f7a29cc290868519ea27e44048e3311be394c8038c5120d63b647dc8c090d82305c4538e270d7238f4153829f053617bc7a88fc516a2065462c89091eca34545058f911a862f647be8cd9201638e44108287191228046398e511cc63482748ca331d21359671e86c50caa359435b844913f21b04359847d1a822e9c5ed86171ffa29cc549908a9a4334847464bdf8d72075c31f86c70d0a180c36082a7042a0ae4175805f17be3dfc7de8da919ea062425884b31fca085415c8f7f0d7218fc3018c7f182a18d27f2cd651fca2c746708f4306120c2c8008fb5054609ac7998b59038631dc67c8d31059a0b3c6698d489f6b1ae40eb8fb51f063bdc7c28df09ae71b1c3428c4b06222cc43628e3d1ae637b436386851ae6071c30186c1054e085415c8d371efe32bc7de8da919ea062425884b320ce3594184830b21b60c2c1848215038e1b041538fb5053e32145a78ee30c7e3d146168b6101de3d1c08f81a1010230a48009130a1b70a8c67590db21b239a26f6d0670d7d436613a8dc89ae7071c36386030d820a9c35c8cc902323a2c6b981891d5e4364184830b1b523f8488b8c3703ea167c6f68e0316a2064472b912d184e3e0272bc63f1cad312e3639123094a1aea598ce3d16621afc6258a0b146643944fc8d81137e202440f86b30d6a3c5c62f8e33195a247c68f88df1db2390c6048c5120d6239c3618a830d7623cc1888aa120120c4455086bb1c7a2cc435f8c4b141628cc87289f91b0226fc404881f0d661ad478b8c5f1c6632b448f8d1f11be3b647218c0918a241ac3618a831aba26a48029095195227e471e8b310d7e36044df8809103e1acc35a8f1718be38cc656891f1a3e237c76c8e431812314483586bb0d8643941888d5d1352401484a8aa111ce23cc47e8c4b141628cc5418d571a3e071c71e8b310d7e36044fc89bf123e2024719881f0d661ad478b8c5f195a237c628906b0d761b0c87283111aba26a480290950d8e180c89a863f08922a8447388f311fa13dc3608c4b141628cc76c8e43181208541538a830d8a04645b384851a26357c5398c1b03123f445d881c31402054c7658fe320c1355e6ab8f39140229cc7e84ca99952368a804c6b71126402471190ad1afe32d45398dd8996b32d47378a0114e63f426d1cecb140229cc7e84c4ba1ca1b0c35a86c70be2312c35983b10b32180c35d868509ee0e647de8da91b46449c3378fc307ee3cac1888c84a1cb27e471e8b310d7e36044df8809103e1acc35a8f1718be38cc656891f1a3e237c76c8e431812314483588e70d72229c8728cb11afe1b0c5418ec7223239bc5008e611466282c5098311154229cc7cf4e6194e61acc35a85f10d8e16641d886bb0d0a347c3618da91f8617642ed8ec70d6e1ae430189f91012207c78b8c5f11be239c48f88a721ca32c459891191cde280466a8b4b1cc212cc2588f130ce619bc4d489bf1c6632b4628906b1afe3ca4448839911e638f435f8d811db2390c6048c17042a2a0c7288f6d1c7a2cc435f8215123e27e471e86bf1b0226fc404881f0d661ad478b8c5f1c6632b446f8ed91c8630243608c5120d6239c35c88a721ca32c46bf8c171ca20ec42f886c70b320e6434286c31506282c8558f831cbe3d0c752900f1a463e747818a8714ee325c50f8f931d360a2c7a48fc71c513db65508ec317463db45058f831f3a397c7a1830906160a6c7528cdf1f76092c1239029227a38a27cec6b51f3a2cec6804d238d7e2c8459180571a453b1e68f88df11e63b1c35a86bb07321b1c34289f9166226fc48f88091c66207c3598f1718be32b4628906b11ce1ae445390e5196235fc35f86c505d638f46c08ed91c8630243618215038e04641888aa114e637642cc85f1076236a40c481c318a6432c7c18f43053636da6ecc6bf141628cc60b821513f2247c54186c51fa23c145008e6f201624244858dd91e3e3f1c0d490d3223e0adc15a8ea11f5e3cba68fc6bb0d8e1a1468f86c296631acc5988d8b0d752cc636386c30c061ad42fa86b30d722cc435b81c702321aec3428eeb0d6645343618e3d0d821b1c30186b916621adc18886bb1b6228cc4fc891f101238cc40f86b51e2e317c65688df18a241ac76c88e7114e43946588fb91812300c4d990331fea1a147368aa10232071c896889314162a0c2d08edf18a6070c0c490df17e223cc404881f0d661ad478b8c5f11be239c48f90e5196226cc76286c11c7a0a9c837908f137a351476e89091d5e063c6ed4bf1940229cc7e84edf8d661aec6d88a330d6a0e6436386851542180c2fa8a831c7a344c76f835b1a1642cc5f88c0b1732365431e8e7d135229cc8248f669dd73e446d4835b075a06247f64db18d8e1a1430186b50bea16642a683b11b6217647898e8f0bb6177c7754b318d661ad436386c30c063f2431f83111816113c67f86bb1f231b1c7fa8c20a29b1aec36386851a3e1b0a62fcc5f229942b646f881f215a3e425acc6b918ee2d6407d8c2d1e36) (ReplayFast.packedGroup 6 0x180c896907b056a0e642ce8e6719f63a7c1728bfb2165377e35e89a7200618d43168eb31bbe35ac35a8a0b073233fc2c78bbd13f2367472685b314422a0c7b04c4f9ace2fd489181c90386314c3618603010e2fe43428f4719ea30f435c83131b56445c25884b3189e33ac5198bf5123e448c46f8c3d114e318c8858d670d7236848a58c5120d63b647e386850392021c5fc86c30c063d1c88b81c31d7a3ff47dc8d1919ea0c4c6d584b1096629cc5938b231e02400c3168a0b19fe163c5de8455177227e489690d7134e16cc7268a2115063d82675c6bd225a33ac67f859d1d3e2eec859cc0718d5313e5fa9123010e07246b38f4719ea1b0c3018c3d0d722fe43428c311f5a04a488b86bd1a32070c66b8d0b0626314c35a8c4f216636aa6b3c6c30c061a1469381bd224630f435c86c501f2021c0e48f710372359a693c189222d30f63618c3d1a4e1ad434a91230392021c5fc8685227e180c35e8e090312060c0c290df21c644746668c311dfe383c6744e09987a180c34a91230392021c5fc86851e8e33d42cc8daa9a4f1a5489181c9010e2fe434284f70d8644fc30186bd1a4e180c34a91230392021c5fc86850312437c871911d0b4616946188bb71c1233a2693cf4719ea437c69384b309623f0c5d18ef51d86321463086b71dc603bc8524c3d987a1a143618603202130f635a84f7187a1b0c30183131ba130f615491230392021c5fc868506261b0c3018c3d18360a8c2d08e1f1d5a36aa61ec6b50d860e641548c3d0d0a2f1c35a82a9224607240438bf9187a1a145d98be906b21b0c3018bc50d6e11247f48ed319fe301476a4bc7978e16742cf8bb70d6a0aa40e480870c0630bc1ac8ddd1a262efc8768de4985f1a1467f8bc51c1d2f1e6068bc7185d404689181c9010e0c4c6e890f10b42387c8088ead83123ab2876d0ed0c5930166028c20978b448c0e4808717f203bc6d28cff1b5206246524be98d6a0e645f48d98978f1ad41cc8bc7178a2f241aa8df917d3344c5f44bf58d0a12bc6259123010e072434b8c45037e3d1a704c685084e3824623511d810e3d1c88e8eaf1fc22fd47fc4e4381f21b12704ccdb1c113dc65af8f709b8b3b8c31e863f21da3712874c6bd135236048748e429c7f318c71f8c5120d6247c81686b711263b145ff4cdf99be36e47ba4b2b96562c9c86390be9e9b3d3472c8e2d1c5e3eda79ac03f02d23752807cb29164a29cc780900ea2833c846ff8eaf1ac230b27b8cb650331430e46f90c31ee245025ffd09917fd2d0662586b7007e073c3628b41016d3e367c68f349cf31adc0e78ee321da39e2707cfe90d6d3f6e35b86d11fb60b7c7074f55a02e409a8a8d1511ea9371635e86b71b8a32dc0778d9b19da068a7b0ce471ec13ede1898fb6a0b7416c5b1904520ad448e18683130d861b1c89184a50d75372e7a18dca9c5f38bc760915297c32f8468b4be997d23312818d095206133c61e28cf0992b202c64a5031a062415c79490369c9f1aec35a8e4f1b4a3bba5dac0ed1f9d2eb65d68bb51e4a2e0a760ca731d81361e7fe8d8720993bc608c8ef097af2f5c6a7504d9cba386e70d904c9e4b2eb47928bda9afb3a847948d7d1a1d3d8675090369bbb377435a50379e0a3ebc8074b6396c640da807d00f1ec238b47258bc09a1f27e482b4ef1825a3b4c35b5031941640c25ffce5d2281312e1868c4a9c7f38fc5ff8ef0a2a72a6c8a94e4b9532454a716caa11c5940c68188e4a981330247255109a2121aca7cbc3af1f2d31c663886c69bab375435b5079963241e26e5cdcb0d7d445e189911697532e945d44c4b8d8e312c34b8d0e97c722e445d8e4517c53ece363866f0cfa36aa687c6c318961b1c68786c10cea163c7d986ba9a1f343c6258e8708ba38f436386c30c06358c71586bf05721aec3638f7f21cd38ae62583111d0e117436386c30c0638848ac854b0a9e34b4887861b0d7638ac7f74d0f9c7a1acc62586c31d0e0a9c22e86c70c06358c35d86b5075e1b1c87390eb1b161afc6878b309d0f1b0c71e8c4b1d0e455484386baa2ab1afc10a82b90d761b1c7bf90e6a10f23cc1888aa11d0e421c36186c7189639cc35b889322aa202471988df1ca61ae44538c8d18a2239c7138ec51d563c6489989a9193238ec257904f13f24564301910f14e6184c5498cc921d628cc8418a831fae42c43598d4d210a330c8174cc98d7233243624f198d86312c23184651fde1aea8aac6c30d8e312c74386031c7a0a9c10a82b90d761a1425790eb1fc20a8a743c3110d86312c3598e870d7e1aec35a83af0d8e180c257915509e20e6478c8eb5207e443c8938c5d07ee19bc79591589d0f1acc35a8e870d6e1b1462583af0d8638f435d86b905d608543638685095e439c27883991efe3ec460d81bb2196375a743c6b318961ad436186bb0d8e439c8aa859d1d0d421e361908718970c4c6254b3189ee168467f82a306b231aa6eec3591925312e62586c70d86163c7e086baa16342c46ee4c4b8d8620247198c4b11be394c36383110c062a8459889f9123e2a0c71e86bb11e61a146b986b7112218fc8038ed918a2239c83588fd20e644d42248d5d190a19546b189a90d7e26fc81c90051b020ae460490951efe3ef46d48fc31466282c6b28d751e7228045398fd0a0e723cc62588df10121aec6b98891200e)))) (q (q (ReplayFast.packedGroup 6 0x1b1a67bccf70d8d2ea65d486c6a03f407c3634e179c2e1b1a815d02b0d8d3fce7f986c6a04f409c3634f7f9efe1b1a5becb7d0d8d3fa67f486c69f873f0c3634f5b9eb61b1a76aced50d8d357e6af86c699ff33fc3634d0b9a161b1a829c59d0d8d3d3e3a386c6a02b167c3634c5d89621b1a5f0c4b30d8d2fbe30186c6964b19cc3634b21839201fc6f250b598fa42d2778cc4b1de2416a85dcf4721753d7e7af8b21164a2fba791cf471e453dce61c8491185a31bc66d8f729fcf3ddc7a1856d1fcd393e35a85f10d76393c3428d0b09ee0d545f04d2d9a5a1b1a643c6c70c06321a846c12b025a046484686b69cf31b0c2cc831106160c4c2c786c10552021c0e48be30b42180c73c8c0b025a16742cf87471cae317435b8e7b0d76328410a90151e9e414c02286b5189a059c0b580b71b2207d45cb4ca18c06302c0968ca10d820aa404381c90d7a14f470b85750ad643cc63e8e0321f2349c5e98feca1e743cc8844be38626312c5f18e790d852f8e2d0858f0d821afc2ce859f0e8e166418882a9010e07245f191231e6a06240c18185037a06e462290f922923ac487d81991bde2e0435a8b57185a015c7738ddb16de1b0c35e910b1ab63a7c88190030d8a316c6d28b451a113cd62d0858f0d821afc2ce859f0e8e166435d831111e60c2418582a9010e07245f1830d146626fc89188df13f239140cd8b950d8629cc6228603095e342c48f8da11ca63cd489188df1b42394c48f8d5514e60aa404381c9061a28cc4df86bf1c8a3ddc2a48b91177e2eec87886bd135243a460d90d7192631ac6ac8a0b0d6a207c6c081c3114e12ec63c81192296242c020889118a23a6474d909920d63ff47238d151afe3b24782900b1d42415c5a58faf2126397c78a8e309e6b3a7c778862d190a1adc4498ca71e6a070c82d8bbd1772229c6288e991db23a6c62981d5103e41ac6358bed213240e483d8e1b1416391c4d38d7f1d92451a885cf350d6d451e7828ea120ae3ebc5098fa116852f8e35d858f0d821afc5f18c4a966316647f48b3097c70c445fa4e798c7e39e25a1ca831e992cfe59f8b43016d364662984f122253f063428d0b1b6537ae3019129096236ca722c3131c8938367068dea9c8b1b0c1868e450d8e163c7e086ba9edf2df45c08dce9647061c59186c69c8b1b0462582a90d860c447228f6f0d720c346c88caf0d7536463608f6f0d72364435b81c71896448c0438e4517c6451c1868b230c0622e435e8045016e442c6e88e411e91442e35e8c4b0d82021c7b786b91b221adc8488be304ce09ac8a386031c8a0c3459181c70d7e1aec62591231ede1ae46c886b7221622e43428fbd1b1632948838cbd027635e27a4cf4919f22d4c6f1813b1f9d33e61398b4d016d390635e8cfd03ee091c7205147861a1b1a5f1cbe3061a451a5f1c30d0d8d451e72286c30d76451c67a86031f79451e35d86c31c8a1a146d484b109662c8c62586c11ede1ae48a386c11896021c7b786b91b221adc0e391231f320aa46f751479e920c4489486030d7a3ef415781f71b9d2c8e0c48b231b51391636183110d8209b46258f6f0d720c3436386030b3e16745db8e450d7a409c8948cbb1b4a1ad25cac6c105fe067c5ca8dee9c8b1b04154826d010e3dbc35c8d910d6e071c72288bb1172451c0228d63016e3dfc185830917122e5c5f181f717aa3d226ddc66f0d8d35e635e82ab18523c6c01d8d78a21344246dd4b238d0a1aea7b7c6bb1ede2c8c35f8cf91ede2c8c7d186c299f31ad467c8ec50d6e3d2459186bf0572017c6258b2716f61afc18686c716ba1b0a5bdcb7b05d61b127d1c30d0d8e3e8c18686c70c060e6435f86851896072476286b71f363ecc6d58ff10ce62cb27f8c6c10552448c04386c71d8a1adc7f888bb117244bc6528d85181a170c2de8197227a307c7a18def1be60a6414e8b7e9f370c4462586c10552021c18686c70c063b1435b88bb117205d47cd826d0b3e167474f830b0612308c15a8e6705fe2f5462c8dee96470c3436383111d8a1adc5918ff50d8618fc3018c0b1cae11548444b23861a1b1c1888ec50d6e1ad459186c2964f114c5934b23989618fc3018e7318162c9e632905a9edf0c343638f6f0c061b0a596c8bb165a22e27b7c30d0d8e1aec3428189189622ec45c81751f363dbc8878fe10d8233d404382a921f237bc5c08f4917aa0a147334d678b321b1a811c18922021aea596c5ed0bf22cb282dc1c919ad2eb646f8bac97c31aec2cc839917c141b608c86b9202e41b2791cdef1bfe3e647914c79839231e46f24bada0ae2eb482d50c39cba430a643c6c70d0a321a89dc6c70d0a44ea5afcb5f20452fd65fa9123010e07246b38f4714e633d43618603164e2c8c78088df187a229c63186b917f2247c8858685222e368425984b122960c4c6288ed91b5641ac2d08fc7023204b435b8891211a18fc8908f7718fe400c51990f1137e40e435e89a9103e40146c0858f213227e48268ec9150640c27e3d1231ace1b0c30181c9010e2fe43428f4719ea0c4c6d5859917ea247c89188df187a229c631910b1ace1ae46d0914b18a241ac76c8fc70d0a07240438bf90d86180c7a3911703863af47fe8fb905fe075466b86b518a6346467a83131b5612c42598a73164e2c8c7808a33189e03dc07581a3035a2d946ef85a10626) (ReplayFast.packedGroup 6 0x1140e18c7918a61aec785903f1fea0eb41d58c709e7b312c35e86c1010e0abc0228dc71e7a0c3435d8c4b0d862fbc7c08f7b03121af436186c1010e0abc022818503063b3c87b8f69189a2cd4616831316aa3d6c6d94f699ed207d46f48dc89e7b0c3435d8c4d2246312c35e86c317de3e047bd81cf0d82021c157804506262e5479e8b17163231fc78d907921ee2cd48678eb7185a2d4c5a68b551f9e361467a8da119b63ffc85a90d11dc6399c5c78dd29e7b312c0e786c1010e1af41578045016e1aec79e8f7b1896448c18683130d761af43618bef1bce1afc0e786c1010e0abc0228d1d19b22d246cb91230d82312c68e8cd90d7a011415781cf1bca30cc0438b951ef60c3418986bb0d86379c35f8f8118a62db405c86b518f20c241858d4b075a3fd45a48cd90d7631345f78c4b008a30ac7e08d0b1cae40ac6b790cf185a2f9c8288fdb1ec6382a6cbc1c3227633d48158d971f1931fe62581cf008a02da79ecc4b2246073c36086bd055e021c5ca8f7b061a0c4c62686c317de379c35f8f81008a3cf489d8fbd1b662f8462e8c7f21f2070c5b68b9b0612414c7bc8b9d219e07dc5cb50f9989601146e34f799ef2395c7ed86b89bcf312c36086bd008a021c15781cf016e1b0462586bd008a3e041868de7055e43e467e86c31d4e3c2c35d8c871faa3dfa6f4d0251bd1379e3608c4b0d7a0abc02290f919fa379c6c98f811ef6448c0e780870386371c1858b6d06123c4436080870d7a0abc0fa82671e962e5a788cf111ada0b7c7a990cf1ccd3d4e04382ff1ea63e946148efb1c093c4678882ff21c143f63608087189a3ef46c28cf521f943e610a86bc9bcf312c6c98f810d7a01143609123010e0abc0e780b7042a09ac6f38cfd172a2d2461680e721f1414616f90509b2706147c08c4b039e1b0435e80451ce61af46c980ed032633343608c4b0d7a0abc0228cfd0d863e041868f7b039e021c6408c671ff237bc7578efb179e02da6c9c6c30d7a060c6668c81061a3dec62581cf0d821b0c6c981890d7a39e435c8d670d761ad427b8c6718960abc151831318363c2c6899053202a357c1ac848120c939ce04386bd055e085467e913899030c4c5914f418d7a312c3608087055e07d41338ff91e823d3c6404f81861a1b047b7912301de0c347bd8c4b039e1b0404386bd0d7631347c086c31896073c35f80ef061a3dec5f78d931ce62d7c6258f210d7a01143608087055e073c05b80d71ef603bc22486b903ae05947fb911302960c2c0fa826705be2e5a5afc31318153e067c086c316be3dc45f78189222d3c8636086bd1ef60c3435f86bb01de312c0e780451e42362c0b28f811e161ad47e486c317de312c3608087055e31e47fa8d0b1b12313436080871b22099c88b8ff89b1336245f78ba50626395a6c5c6c10d7a1afc35d8c4b010e1ae46c590909b131ad45b58d892075456622e91589e431afc35e86c11e420c3461891230d6a03bc7bd8c4b039e1b0404386bd055e01140b2814b0d860b7c5f780b7218a3134189818917de312c3608087055e390c7f08c451bde2da40cc8b8b165606ac73350c586263fcc7fa8fc09e431ae435f8d8b1e413dee1868f7b18961b0435e82af008a046435c8313218a358c8368feb0d862fbc80b8c3703ea44ac7df8e4e9ef73dec62586c10d7a0abc02281190d720c4c8628d6320da073c0438185016e2d2468e506d98961b0c83686bf1ede2fbc35e8045055e390409081cf010e30b478e81f51ef63abc5908cbd016d358e18981190d72405c35e86c317de358a65ed12318961b0c5f786bd008a0abc35f8e41197a1ad480b81cf010e37146168fbf0c5a404c78e8d2f0aa204dc63e839718563fcc5f2910e9a5f3a9c65e8d2ea18b047c090831302321ae480b8c4b2246073c36080870d7a0abc0228cb90d862fbc6b190f7054606f41858309172a431462580870d7a01141578dc7171242445a490210176336468286baa0431afc87c8f6f185943167098c2903ea378c89590c520413dbe5fa86baa1f3021c35e8045055e371c80980e505be399a87bc6bd0d8207dc87b9124994b1aec87586c29bcb01fc6f24f239e46380a5dac18322462ed2590cb210d652d065a08c2ca283448c8a04ffb9ff632943634bd797ae1afa7a0cf4121f134466268d10a0db048c83650238e0e408a7f5c1c91fd540ae8158f6f0d8d311617d8c449e6b07246254c8185f632043634dc7839202da6d0c26d1b41308e1548c4a990f44dc6434bf598962fd43634f4d861a3d32884d1091845451662691449f4b448c7d24de7830a379a85acd6d216a371a862d123026e3dec0d181f52002371a6d0cc7d0b4e3f12631d12311be394c6318da11149430e46f90c29db3314476c90c4976b071c5da510984de319a8a7c8a72246453a7f6c8a72246237c6314e799cf21b1a693c58f0d8d2f8e5f186c6a11b42343634e3f9c7e1b1a727ce4f0d8d311662286c696632cc43634fc19f821b1a626c6850d8d3d567aa86c6a27f44fc3634ff59fea1b1a6d2cda50d8d40b681686c6a2b345643634ebd9d7a1b1a77ecefd0d8d39ce73986c69e7b3cf43634dad9b5a1b1a86ad0d50d8d373e6e786c69827304c3635129a2521b1a88bd1170d8d311e62386c6a20f441c36350f9a1f21b1a59ccb390d8d335666a86c696bb2d7436350d1a1a2)) (q (ReplayFast.packedGroup 6 0x312c0e482af14e636b47288bf31786447c1d88c8b201e45027fac30d17de339435b863f1fea0c4c6054ff58626339435b830d08aa113c7fa8cff16453fd667286b7061a11542278cff1b861ae467286b7061a1aec6258b270d6a11546268da91fea342a6e1c30d19ca1adc6e18bef089218fc1898c0a9b87370c62586c119ca1adc1868fe9224611246118bef0c7e1afc5ae86bb189a2fd464281c918953216189830b0612321488186c51bba0ae48848caf1f7a2c8c35e8e7319ea3fcc6c28f5f18c2336c8008b291ac243f48238fe71ee631f460c4ddd8d6a37745988c051da930ee61d911f20b12d7667286b7061a1afc224831316b9370e67286b7061a11245f7863f1b861afc60d831316b9306e3608ce50d6e18fc1868bef1836370c35f86bb17ea31346259123010e11246118313190a440c0e486c519c244241858309195e3ef459186bd19ea3fcc6c28f0d19b640045948b57169a2d1c0d38d6121fa38346378dc71ee631f411584951df236b2670c1c9167e338459a8b331b8d370e22483131815306660c8dc29fd31aec62586c1061a0c4c5f78ce50d6e18fc6428f770892302c35f9123010e1b148818c231fd22fd46038fbd195e07245918cf50d7a3fcc66d8cf11bfe3c8c6b082991e1933c61e48cf099cb0c346724cdf8d7e0bac66f4ce586261b0c6258ce5007e448c74281cf0d82021c6f38f7b1c6e33d4154902b1b9e2df485d8eaf16e62dbc7a780ef1ede066435f8e171d662d6a7a7cde71c6e312c360808705522df467a8f7b039e448c672803f205642ec5918d671d0a3abc50581bf03720c241858a331e9e405461b88f30d762f6c5f7863d008a3a6c6168b5717aa2d540cc8cdb027a04e46208bed19362edc6239128993729cc4fc912311be326c4d3891f1956224c79f8e53228641ac79d8e471e0a312c35c8ca71d323ff47268ea11f5e2d0c7d08a1320ae3b244df89bd19421b1a71bcf7b17de443c71b891f1896339402289a72246237c0c48c6320aa32ac80b81cf03862e6c3608a731c8a27e418486bb1f7a2f8462e8d6720a6400c6268deb0d8d400e8018c2b14661ae4453901f204e3a7c74581d517a62ee44498ca7103e389486b90991c7e3e2c2d9904d1e76282c5108d7f1d92391c8a350179ef6312c67281cf202e04d43618bef1eaa339c2a481bd1fe63f0435d4ce598961b040438de71ef61b0c1548ce5194a04647aa86b91976446c35a8c1b18f236948404ca598961b0404382a919ca1b0c5f78de71ef6329486e8cbb22361ad460d8c791b4a420635a8bef21ba15148409128994b312c65286c119ca0aa43618bef1ef63a140e780871bce1ae47e286b918961b0404382a91b8e33947bd86c30c7a448c74281cf1bce2e2c5aa8b9518961b040438ca50552371c5aa86b919ca1b0c5f78e851bce30dc58f90d51aee306c7008b1f189632943608e851bce021c3618bef05521ae486a8d77183630dc6e38ce51ef618f40e7853d1c2e3a3c60586511d661b1488a8cf51b762c948158dcf1ff234ac8a88c7d0d6a43cc35d857b0ad20e646608d98a22b443c88a818917a63a2c0e190d70d761ad41ad8fc09c031afc7008f6f0d6a31e489d8dcf16aa409435f86b90d8207cc5b78c2d166a316c17586c4972b3abc5ca8d5519ea441c8158dcf1fe63d1c6149139185a31f46d68e131872336435a86bb1bf631346c8809717e6323a7e2cb7d1f8a443c6aa8b71031238dc61b8b1f1aee3a2c60d86b518f244ea6aaceaf18962fbc0e7910f1c6e1aec7458bef221e2f8462586b518f21ad45f7910f189636447de8d5520a6400c5b58c2b204e2ee474a4e3797de18f471b84d519ce34b289dcc4b039e1aec88781890d6a0e6489d8fc103860eb485450d5986e073c86a822116e21afc6e7910f222a06245e98e8b03861aec35a8c5318f240fa652c6c3194a359c5914ca58d863dec65286c11896151c89f86b917de3bc415486b519aa2cba5d2cba5173e3442742c6c317de312c3608de71ef60aa47428bcd1cf61aea5e6c6b9227e43747bb8cbb05461ad460d8bcd1ad61aec27b8d129cf731347bd863d189639ec35f86c51c2e3acc29e8b3917de302c58d8b171aa600e43608087039e0aa405b8c311bce3bf46858c2121be36cc67f8def2056113c5f38b551cee34a46ea86b501de357c6298b409bcf3dec62586c118ce1b0c0e78de703120c4c35d8c8717c231748948f3d0d72335c35a8f0b1862342c73d8ff50d7d3c2e63386c30d76379c0c486c10626312c5f78fbd220e32e279ec11f024232e26f3c6c30d76319c62683131b513dee3608f7b061a379c35f8f3d0d863c2c35c8bb522461b047bd830d1e7a312c7c086c31fa6065c0c680ed039e021c35e82af04d63c6c65c8c7f1bc22d3459a8c2d03ee2e148924bb58d86319c6259123010e1af41578bb5226e38848ac8f77225609cc591905c976b312c35e8045010e0abc0e780b718ce1b0c5f78bb506262c8a5dac6bd04d62ed478d8c4b2246073c04382af008a3f3c82e81c319b633d417f827316da2e6c85a8de3171a41427e9cbef18ce448c7e98cf506263ef435d4fd39896319c7e9831316453c2e1868f3d18ce3c2c1898b229e173cf47bd830d18ce312c785905b190e1aea785cf7b061a1b0479e8de70d7e319c35e8f0b190e1aea785c6b518960c4c0e78087055e) (q (ReplayFast.packedGroup 5 0x1adc8168be31506247c7f688df114e224479f8e45229631448358ed90c7e18b422a8c65137e1afc4fc8c7d1b5a336c5398c6704e22c8c50f8b271e8e1ad440f90991cba386c6bf8e830d7623cc6268d151c3e070c5058d0b18a60a7c1cc8ea11d0228cc5f98e511f5e303c7a6900f187641c484e4e039c0637cc6338b231e8e3e6435d8c211d023d0c14e829919bd2f8e891819b17c62c8a66dcc7d0d82339435b830d229e2fbc31f8cdb167a0c345f78ce50d6e3ddc7ec8eb30c7e18b422a844f2046370c35c91231e6a33d47fa86bf18961b040438def205633fc59186bb2176308402b8b3f1b963a028a7c2a918953dde35d86c11896408c2a382a9146615142a48f7719ea3fd44df86bf1b861ae4891808711be453c7f688a7061a2fbc67286b70c7e22444fc8c4d17ea342c70f8da91b6632ec6f7902b0d6a207c7548ca3213231448268e4503923b4473c82a30616430c66d8309056a38ec81c8d7f141629cc3628a8319fe30d42278ba91906370488f80f51ec230745488bf717263b6c0ea81751d6e3f7c149504d914e224484c8ca32246237c35b904d2246237c453891f1f2e391464a504d9c8a413267accf520460c345f78ce50d6e1aec8878fbd17c231748298b76a0470c4c35d8dc30d72408c186908d17de3f0c6c081c1123d36064fc8ff50d7e1af46c089a9137e370c7f686b92246237c4538ce511223cfc722914b18a241ac8029095061a1b045fa8c4b1f5a29cc8118127197242347bb86b718ca072415790e9010e2fbc31f8a331b1e282c40f8c0921323c1472e8d871d92415c6be8a131f5e2d0c7d0911f1d3610847988f1d17fa3e3a7e1cc4d0aa23f0c2eb8ba51f55408e6e18fed0d72448c46f88a719ca224479f8e452296314435e8ff50d7e312c0e48d81137e43a44d4830d0d6e27e43608313204628cc5058a730d762fd44798e9918261af46e186b91fea1afc6258fad061a06247a08eae9827304c0dd81d7123e207c8359099200a361c68a90951d92302482b8d7d1e0a284c7d78b4321263e845a59077223d304e7fa86bf061a1b045fa8c4b055e370c35c8bef19ca1adc31f81c308a6304c5eb830d189a312c3609123010e2fbc67286b70386451466e8cf718ce31147914bd78d7e085435a82b900be2f5a811c6bb0d7a282c6e186b92246408c1868d6706263fb446f88a719ca224479f8e45229631447fa86bf189607246c086c1137e43a44d4808717de1adc31f89f9189a2fd487591011f7a3fec48f905b03862f8462e8cf520d61ad440f8c531d8623cc75e90051f0642645418c37212a30046c38c091d922eb46be8a130d6a17c41cc8c4d1ace) (ReplayFast.packedGroup 2 0xd861aec18890231a4e31341898fa89a4f0c44811830d1a4d31361868c4c9f530c347d450238d860c4c8118ff518961b046e186b92246021c1868bef19ca1adc31f8cf51eee18b479a84550d8a453c701830d1b861ae462586c12246021c7fa8cf520462fbc7bb8f3519ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000800000000000000000000008000010084000000860000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000800000000000000000000008000010084000000860000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000800000000000000000000008000010084000000860000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 54, 59, 86, 91, 100, 123, 215, 230, 235] 0x84000800000000000000000000008000010084000000860000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
