import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125e44486))) (.fork (.fork (leaf 0x10213d) (leaf 0x11d88a)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2102202402803004)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf4de2258)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de3ac678af)) (.fork (leaf 0x106a0b) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844e891) (leaf 0x63e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ce12422)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcdd94242)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1422741081d)) (.fork (leaf 0x1762744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x101dfc260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc6250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac678cb)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11762744c)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc658523e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1aa2744c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfbdf03de)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043f841) (leaf 0x145e84286))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe0dba372)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac568ab)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x111e1c268)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ea1d439865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd55a3246)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10760740c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb5d64234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11ee36270)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1da1b43284d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x14620c11803)) (.fork (leaf 0x1a228448889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf8dea25a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1f61ec3985b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdedb624c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba3544e895)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1348b8)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd1d9c244)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x103e003fe)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x13a2444688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe95cb252)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb1d5c2b6)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11ae2e26e)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23a473869)) (.fork (leaf 0x10a16f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc9d8c240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722844c889) (leaf 0x150870))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfedf63ea)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba354668c5)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x114e2226a)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1dc39857) (leaf 0x141852))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd8daa248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c2c857)) (.fork (leaf 0x14227c4e891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10a60d264)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x13e2444788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf0dda256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb9d6c236)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x122e3e272)) (leaf 0x10f1e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 32 6 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21b43282d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc0d7a2f2)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16224447889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12d8aa)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023c4778d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3345688d)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10de14426)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x122814)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7e0dc17827)) (.fork (leaf 0x11719b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x102dfe3fa)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13623c45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc8250)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac738e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x118e2a26c)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 15 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc7d8830e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12f82e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x20220430841) (leaf 0x144858))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe2dbe37a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x113e2026a)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21dc39857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb214424809) (leaf 0x124818)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba16c2684b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10960b264)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x4e01c)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeedd63aa)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb7d68236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1398c2)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc4581300)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15222414809)) (.fork (leaf 0x16a2744a893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xfadee25c)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb836e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da394568a5)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x110e1a268)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x105147) (leaf 0x123816)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x105e04406)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xeb5cf252)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11a804)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x138840)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239464869)) (.fork (leaf 0x1021c434851) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xba16c0e81b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf83ee)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1288a0)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c678c7)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13683c)) (leaf 0x1141dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12589a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1822844e899) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12c828)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbcd722e2)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x124e42274)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da39462865)) (.fork (leaf 0xda1ac3282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbfd782ee)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0x12223c46889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf5de4258)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e434859) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x17a2b44e88d)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10d613424)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63bc7586b)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xced96242)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xda19416825)) (.fork (leaf 0x17627c4d88b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe75c7250)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728e3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x117e2844e)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758723e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfcdf225c)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043c841) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe25bd24e)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac578ab)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13583a)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd5da4346)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xde19c27847)) (.fork (leaf 0x1be2844f81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1328b4)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7)) (.fork (leaf 0x19a2744680d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee5d5254)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb6d66234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11fe38270)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3384f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc357f2fc)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x12222408809)) (.fork (leaf 0x16626c49883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12e82c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021f43a85d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b736c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x14227c4e89b)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x110619268)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x105603262)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15a2744688b) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xea5cd252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11be3026e)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c64869)) (.fork (leaf 0x1021c437869) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcad8e240)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22e44c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe45c1380)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3946a8c5)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11562326a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc33857) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b5))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ae0e264)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6604c)) (.fork (leaf 0x19e2444788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xbbd702de)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13a844)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1b43282d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e80c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x11620c05803)) (.fork (leaf 0x16224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf7de825a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12681c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de33c5788f)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10e615428)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2744d81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1035ff3fc)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x19626c45883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x129822)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1378be)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c728a9)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x120810)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13a2540e815)) (.fork (leaf 0x1422644a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfe5f525e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe35bf37c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17e2ec5b8b3)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11462126a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc2b837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd7da8248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x5702e)) (.fork (leaf 0x11218d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12b8a6)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb8d6a236)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x121e3c272)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11f80e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfb5ef3dc)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e638c59873)) (.fork (leaf 0x1021fc3783f) (leaf 0x145683286))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe05b9370)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c578a7)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11161b268)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd45a1246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x106e06262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2744888d) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a8a4)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb4d62234)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11de34270)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63b4758cb)) (.fork (leaf 0xf61dc3a873) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x121892)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x130830)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe65c5250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c668cb)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x116e2626c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1422744c821) (leaf 0x2bd))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10c611266)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x73066)) (.fork (leaf 0x19e27c4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf3de0258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbdd742e6)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x125643484)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da394628a5)) (.fork (leaf 0xda1ac3284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbf57723a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf55e3258)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43a869) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023fc4087f)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10d613266)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac718ab)) (.fork (leaf 0xf61dc39863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xce595242)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14227c1081f)) (.fork (leaf 0x17627c4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1025fd260)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x11e23445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc638a)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8d3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x117e2826c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde19c2782f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc6d8623e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfc5f13e0)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043e841) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12789e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17e2ec578ab)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x111e1c436)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4246)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2844f81f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x132834)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x85)) (.fork (leaf 0x15a2744680d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb6565234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11f637270)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x18620c21803)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf95eb25a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63d479873)) (.fork (leaf 0x102a03) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3545a895)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x10fe18268)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd1d9c336)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x131832)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x110a1f)) (.fork (leaf 0x19a2444688b) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe9dcc252)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11b62f26e)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a473869)) (.fork (leaf 0x1021c43786d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xca13424845) (leaf 0xca58d240)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b22844c889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3545a875)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe45c124e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668c5)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x114e22442)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161ed)) (.fork (leaf 0xfe1dc39837) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd95ab248)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x20238440861)) (.fork (leaf 0x1822844f89d) (leaf 0x2b3))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5d03a)) (.fork (leaf 0x15e2444788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf15db256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12363f272)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21b42682d) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc157b2f4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14224446889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf75e725a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be33c4f88f)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10e615266)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x122894)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde19c17827)) (.fork (leaf 0x1422744d895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10215d) (leaf 0x1035ff260)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15623c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe7dc838e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f63cc758e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13783e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c728c9)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc8589310)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x420740c815)) (.fork (leaf 0x16e2644b893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x12622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe35bf24e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17a2ec5a8b3)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x113e2043e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124898)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e27c4781f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10960b414)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x5602c)) (.fork (leaf 0x10f18d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12b826)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb8569236)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12163b272)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19222424809)) (.fork (leaf 0x1aa2744a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xfb5ef25c)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1021fc3b86f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3945a8a5)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110e1a432)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1d439865) (leaf 0x140850))) (.fork (.fork (leaf 0x109147) (leaf 0x123896)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x20230440841)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x106605262)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2744888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x12a824)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb4561234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1388c0)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239454869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x121812)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4e89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1005f93f0)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe5dc4250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c6b8c7)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1368bc)) (leaf 0x1181dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdb5af24a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844e899) (leaf 0x2bb))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1338b6)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x72064)) (.fork (leaf 0x15e27c4788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12c8a8)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x125643274)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da39452865)) (.fork (leaf 0xda1ac2682d) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc05792f0)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x640a813024043084)) (.fork (leaf 0x14224447889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12d82a)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x114a27)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3344e88d)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10de14266)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcf597242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x15a29416825)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x153876))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19623445883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c738c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728e3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11862926c)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc758730c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2744a815) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfcdf23e2)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x20220438841) (leaf 0x146685508))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe2dbe24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63ac5d8ab)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x102175) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd65a5348)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xee19c2b847)) (.fork (leaf 0x13e26c4781f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x108e0a264)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x87)) (.fork (leaf 0x19a2b44680d) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee5d53a8)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11b806)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x139842)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce38c53867)) (.fork (leaf 0xe21bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1322240c809)) (.fork (leaf 0x1a626c49883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12e8ac)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x17a2d4568a5)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x110619430)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21d439865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x101147) (leaf 0xd2d9e33a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x105e04262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f4768dd)) (.fork (leaf 0x19a2744688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeadce252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb355f2bc)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11c63126e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c54869)) (.fork (leaf 0x1021c437851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xcb58f240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4207c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xffdf825e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x128820)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c678c7)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x115623444)) (leaf 0x3b83f0700dd1b43304e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee1cc33837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12581a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e821) (leaf 0x2b7))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x6a054)) (.fork (leaf 0x19e27c4888f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf25dd256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13a8c4)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xda1942682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11e88c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x12620c09803)) (.fork (leaf 0x1a224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf85e925a)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768b1)) (.fork (leaf 0xf61cc3585b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12689c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17a2d44e895)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x134838)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd159b244)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x154878))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x103e00260)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1298a2)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb155b2b4)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11a62d26e)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c72869)) (.fork (leaf 0x10616f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x120890)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe3dc024e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc5d8b3)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x114621440)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1dc39867) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd85a9248)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x109e0c416)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x5a034)) (.fork (leaf 0x11518d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf05d9256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb956b236)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12263d272)) (leaf 0x3c43c8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 5 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11f88e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e634c59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11161b434)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xea1cc32855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd4da2246)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xda19426845)) (.fork (leaf 0x17e2844f88f) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x107607262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44888d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xecdd2254)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb5563234)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11e635270)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac658ab)) (.fork (leaf 0xf61d439833) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcd593242)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x112a23)) (.fork (leaf 0x19226444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe65c5388)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac668cb)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11762726c)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb035e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e440879)) (.fork (leaf 0x1822844e891) (leaf 0x2bf))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ce12266)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x79072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf45e1258)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x125e44274)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7a0bec17d039a07ca1cec73d137a1cea0dfc1bf11ed0e6e1df896707810e6643385c511020e5637c884c871f23ac34485cd071d0e4e22688fe87231ad4396438f91d6138443385f484e709cc13781e280e701cc29488f685f3051c1dc42f585f20bd40f441a1834223b21c6c66106ed0e2e39f89b90e850dde3a7874903e50dc6383887b0e750dbe2ab88e886db0dfc1b5c47708910d9e3c8836686d323e419c831e837f06fc3b983678f2a07ca1b2c55b11d10d464788477066702140ec432f81fe04040f4432d91e211e404481d8864311e422443198d7e20ac40643138eba1d840f34311867223a20dfc8f70ede06fc3b94307857a0b040f443019ae2360212fc25f17e50bfe12f8bf085db097c5f742cb84be2fb2164c25f17d5087610e8b04858b087458142b9843a2c0215bc21d15fd0ad610e8afc8297052c57b42b182962bd2157c14b15e50ab60a58af08557052c577414d829a2b62154c14d15ad0a9e0a68ad4854b053456942a3829a2b42150c00b15910a761208a72853709045384299848229ba145c24114d90a261118a50846b08d45204287846a28fa11dc23b1465096e11d8a30843f288c12d821f142909b612d8a1084d7238c274425591ca0952134c33b11f1099e045835f01e109962ce861684c71af441586f484c3301c3728c0884bf2f9c0008be8833b0674476402d81e200b407b403d91ea0a3c01e8296847b23ac2fd89850bf108be5248a4b0453149c477414d959a07fc567414b95d62bb40a4c1490b4a169c478814d11f905264768149029623c42d488fc84432b6c4a38adc843b2be41028afa84371504479421995722adc5468941151d03960708aa28017002c5598aa3042e002c11f8241156603945318a73150a002c12082231566039455a8a9b153a2a345478a8114e2097c530421794ee24fc53c40e5954629644998a5a80170984072824114ea08fc533823d14ae08d4523821b043208741108229042e002c6bf8d7d13ad002e00589e4842f085c4f94229845227f2110c2211415087610e8a1a84330864515421b845e28e2072c241047e088c11a823b15122a2c53b8a7914e6298c5328a5914a6290451980e5043e086c5098a15141e280c09b8a0081cb288c0728a1c84c3090411f8223153e2a845468a8f04ba2a145398a6504bf2944524892d149509765478a8d14ee24ec53c425b84b627fc0fa8a0084b7086c501424194d20804535423f844608f452a4223847e0904111821f043628945138a1f142628545078a03026a2802120c23b146908fe11a8a42847b08f411d822f146d08f611a8a44847728b40018a2e846b28ec0fb8a3c845f08641118a288433087410c8a18843b088410e8a08844308a411089fa845308a41178d7d1af62752117c00b13c508a610b89f08447086410f8a168433087410c8a06843b088410e89f8844308841118d7b1af2274a111c00b13c1088610b89ee843f086410d8a048433087410c89f6843b087410f8d791aee274210fc00b13bd087610b89ec843708644fa821b043a35d46b989cc843b002c4ed421b842e27a210cc219043635dc6ba89ce8437002c4ee421993d6085e47289e6801723844ec40098012260c0054215801226040054213801225fc005420d801225f40054207801225cc00540078012256c0054005800a246c0034205800a24640034201800a245c0034003800a245400340018002244c00141ff8002244400141f78002243c00141f58002243400141f391ce238c48341e991ca238448241e791c6239c48141e391c2239448041d791ba002a0eac8c30015074e446800a83a3222400541cf8fa2002a0e6c6f3000d072e3788006838b1bbc00341c18dda001a0dfc6eb000d06e63748006836b1ab400141998d56000a0cac6a70005064e352800a83231a8c005418f8b7e001a0c6c5bd000d062e2dc8006831316dc00341858b66001a0bfc535000d05f6299800682e314bc003416f8a2e000a0b5c511000d056e287800682b3143400341578a16001a0aac509000d054e266800282a3132c001414f898e000a09bc4c5000504d626180028257001c26080048253001c25f8004824f001c25e8004824b001c25d80048247001c25c80048243001c25b8004823b000c25a80008237000c25980008233000c2588000822f000c2578000822b000c25680008227000c2558000821f1274004410d892a0022084c487001103b6242800881b710e400440d5886e0022069c36f001103461b68008819b0da400440c784da0012062c2690009030e13380048183098c00240bf84c2001205dc25d000902861118000813f0884000409d843e000204dc21d0001026610d8000812f056c002409582b20012049c157000902460a98004811f0544002407982560002036c1290001019e093800080cb048c00040618242000202fc0a10009017604f800480b7027400240598136001202bc0990009015604a800480a7024c002405181220012027c08f00090136033800080970194000404380c2001201ec05d000900be02a8004805b014c0024025804a0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x23da2bcc0010d6115a641188fc8acf207447e4213842623122adc81911f9125e41088fc842b085424b40d781ae23a2193c32711f1156619288f88aaf0c8c47c45538aa623a22a8c55111d115362aa88e88a6f080429b454b8ee223da2a4c14911ce16b2112c0010449151e3b988f68a831cd447a45358e6623d2289c1ff02590b7e16f88f685c70b8c47b42e185c223da273c1f700d1036606c88e8851f0a3c47a402783ea009a0d1c1a311d90a3614688f487770eec47e43c1878223f21dfc3bf11f9067e0cf88ec82ef05dc47540638006018a0b9c17311d505e60bc88ea82f705ec47541dd83ba23c20efc1df11e1076e0ed88f083c307844784297852e23d214ac29511e90a4614888f4893f17ec475444b8bea23aa1ebc72d11e90f4639888f48013002446f42a7889623fa14cc67d11e508ee004849e842f0f441eb8908806f21ac243880a806b00dc01a88f509ce23aa055c2a701562b0455c8ab7042e02ac5608219156e2ae4561857715462a9c549823b14ee086c53c4217820e23a2058c0b111f102ae28982991546085c29a8513015608ec54a8a7b05160234117828704b613b41368a0d1242283a29ac51311d22a3c54980ab0475085e5468a93042e08ea055ca77015629e2218cca9086232aa0bac17511d514ce47e847b11fa051c0a64531816a02cc0f1452f91d21a0c292836e8a5b23b40b48141033914ae476813b0356069a294c209008203c2293cb3d0c422cfa28dc87d0a2f21444df884889db13b4510429985322aaa265c4cb1a8914562658d428a270a64556422f845e2932046c08d14b91446478808b04120762287c8f70d821ebc3b7450d8e5e23d2285c8f706720cfc47a86c10eed1426694887f1a550b0e62d82c318b9141e5c7865f1721141665487971955140e31781c303e613ee00281e889e72f341088bca89e32e745cf8b8f17222e0c4ac8b7a89df316c3a88c5c899f1e7c485431d91f20c7449c832685270a4c47a449b828e0f021dec8f5052e247c149436b90c2107a0d2c1a511d90d3e191896906390cae440830d88da2122150c7930f1e242a14dc75f05130dac47f425d91f20cac1a78326848317242e881e6842323cc108869d11d908fe47a815702d61caa111c30d0f2e23da110c5e10bc6079a10ec3bd11f90536211849a829707d426740fb8bba17540f340e591ea1be442f873481bb01e405081e2816f03d449880fa80170884277821d029608d4574814d05360a240058223047e09045648ab7159629dc12e80dd14f229dc55c8ab71492292c05b854b11d103765288a6501ca29dc55b80dd14b103965398a6114e22a1c54d80e5155d0a261448a810542086454b429b8542086414d8a9b1562002c56544ef898e2c4a110cb27164a13bc58a8221162d13be11a8ae505620b14154c4c7162108d615484ef05322ac411a829b153913be563829915562a8c5628ab912862ada14cc23515322a5c12e823b843e29f211ac21f05122a0a10fc29909de13c411a823b09da087a278c22f149d13be0468a5e89db28740248a1e800f2f640038bda89d330540028c1689bf308c26f8c23184a09ec47c44df91ea1bf461244d399aa0d8466944cd899a348c4368d20899b23d42668d2110de348a266c8eb1a42104c69144cb9a82121c69f44c99ac208546b1429d9ad200246b5429b85122a1c14e808d047e298a144c29b099208bc14444c9811a2982117ca4911de292c117807311d1131e58388f30bca2c22130cc0904c223f41298c0683b30764478408d94b2023452d44c5956e2ae42c1857d03e5130e26a8552898307cc10081e8897f136c2fe44bd800209d41168224883f21444e0884a867723a419d8331083e0dba25dc861109d05fe47b88ef0a4612b444f817f0ee112e629c84d5099d12de37c84b590be213a166c2cd0ea223d2259c80f136a2042258c4ab0cc60e82257c76d11ed12b632a88ee830b23b421b81850c2512ae333866b06ed12a616782c703d1129e04181e8894b32a465582fb0f4a23da251c84b134a214a250c44f11fd127617380bf05d5126e12883b889331f743ef81e6892b17dc47544898b9e23ca243c8b111dd12162b881f289071564474446d8e061c140f340498a060124476446b87960f340f4446387120e1c0f1446191ee1dcc4da877488a31dbc47b444788be0de422a44438afe16044854441905a20a4413882b03e615e42bd890a887b34344178d0e88771e843d381f28873217c37f884a886f183c476424991fa09241e583c38786252c1de44358a36154a219cd4708fe3522218c79b0f3207ca216c949034510ae3f287e303cd107e29088f688332d0c5ab44158eee23da208c6e311060e721f2c37307c9102640e89b910410836698820d1a650bee65482fb1955101649780f487ff0c7447c43f98b8a213a1f7cc7d1925081e66e820719bd0fa66a583e887db0c7447c43eb86fe11221d8c3b11aa90fa61d88d5287cf20a4413890a87cb117c22943e3903e23f21f0c8eb0d12173447585f7031217d21edc45f08990f562c981f287930c7c47c43c591da10740d043b59a1a0f3c68743b19a9e084c6a843ad935e19f21d5c5c511e61a2434c853b11a219f21d4c5cd10a105be0b781e6874f124442685cd11e5069e0d388ec87470c7447c43a18e961d34485439f8dca23f20e6c8f90f6a)) (q (ReplayFast.packedGroup 6 0x332a1e1c3c311f9039647a86c101c91b3e28e81e68787093c1e146cd893212da365cca1196501ae03584e68d932fd411c8bf68d87011430846bb866a0f220acc44b02b2127a359ccf70d63341468846af86b20c72111c22303d11ab669484251a551aae26982ed0762145415483e905890f1e1e388fc8d5323e42ab896b07911a9e2808410878f0f1c20b83c08317202c0c588128d4b0a2447e46a391ea217c350c6c102b70f5c0ad85408a1f217c3e9850e8d3b23dc36088af08a11a1647487ad09c223a4292868b0aa500de3608597006d156e288867d0292156a33ec8f108f6051c288467791d215bc28f836e8a1f185c31a433b91ee22bc287431186220ce42b7833a8cd7160c23c88f08cc702b405781e284731b1c11c88f680b7016c02b80d88cbb23d42038033051d196e0ee894903bd196605680af0bf5195e0e481c70b41074e2ca883b101107460e881d3109917a626b814a86530d5c05483288813102447e45c78b96171c0f345e78bce17a4405465589b2052a329c7ed11fe0e161c287e711f9193e2ec888110911936148895f052917de29885f68c9322bc360880c8c8f23a4290856f06dd19160f983770dae1d1231ac81310221af4319c59503e5070640881c1101518663eb87d903cd185e415882d03e508a611488e8885b23b421681a08c2b173443088548407080c10589088c2708ac1124611805202bc0b0802687cb093c112406587ca23fa030c06500c2160a307c8ff08f2160c303c1c9038e078a302c8f5005617d22fec1410a2517ee1c1838103c505ce0b9894f02e917e60d581af03d117de1ab83288beb23d411b840f051d17ce2e68867083d0f0e1e188fc8b5f23c409d81ed03b9169e4758031035e05e21b5c5cd06d50d1e1a387af11ed1686141828503c5166e36d85788b3332cc65a82fb193a32046454591990e327a281cc87193113ce6308c74800f001c62544ed986e312a26fcc3718a10b2616484de89d32e545d444cd96d22dfa265cb6917090b3e1678b5685470a8c59a44c996362cd2263c2a3165d0a9658d8b2e84db09842798c6284c3001c2748c4c800f098413682a5000e2ff2130c261187109b6263826d0b422f02263c4c10b362eaa260c4c10b322e5a260c4930b222e02249c49309da2daa249c2cf099a2d62167c2b5098e2d1215ac2a3056a2cc2151c2ab05462c72163c2cf0eae1d6c16384c08903189c0de850288cf234c2d74259890209621a5c49308cd0c06249834a80ef124c03b421f843e169a117c21f154e08bc2648abe8557087c15583011551083610684ca89a7134c26545f19a16345a2f7cd091a2d17b66858d148bd7342468a45e599de33f22eeccef19f5175666282ca8ba7329c65c45cf994a32e22e4cca7196d16fe6528cb68b7b31f464a45bb98ae31b22dccc5918d916de62c8c6e8b6b0adc621425f976a097a2d9cbb704bd16c65c68ba08b5b2e345d145ab96be2dd2005c00b16a116a60058b4e8b4f2a9c155421f8b4e087c53f45a794f62a5214ecd5905390b166ab829c856335646ae42a99aae3572055c0ab1671096e0558b36801702ac0058b3a846b096c58f40ab8b4e0aa416282b1015608d457345a784b62c8a2d2c25b16410a766ad829c876335341d844cb9a7a132a28acd3b0a29083668f820c89a7347410642ed9a360bb2165ccd105950ae666782b8840f333410384d319ad081e1038ce089e73124274c26118690ade60282b6855f300c15742ad97fe0ab226fcbfb0549098600384df09d22fe41308c0a89d313a460c44df89be309a12fcbc904bd0a2e5e3828a850f2f0c14342c9977e09b2003c5a10592001c5de84f3179d001e0038bdc8b432e9c2cdcb930b332df42c8cb6709db2d54266cb41098f2cb415ac2a316310aae55e822e8547132426382b505562b7c55d82a2898f131c58544c9954a0c0653d8a90811b283c04642ff941a023214ec2ff053a13246b3429d853a35ba17fc30105fe13246b242ff853a35b2106c20d1a5e1334693420d841a34da176c2ed1a5a133469242ed841a34d2165c2cb09a6336a165c20719c90ae615c84d319b10ae61038ce2856f0adc15c826118250ae62748c20856f137c61742af855e0adc1308c10856f13a460f42af89be30b2156c2ad055e098460742af89d23072156c4df18550a9615282ad04c23032156c4e918350a9626f8c2884bf097c15284f317ad0a960038be485170bfc14584f317a90a2e0038be2850f0bb414384f317a50a1e0038be084db0b2c13684f317a109b60038bde84b7096c15c80ab15c60aba12dc4c7161d08be11782b7055a0a94570422f898e2c32046c28b011a08bc143825b04da13b22c5c59b11dd138e271803511d111266658269199105a647f8475089104b60ff8169028204b2267cca919561294267450b866a142a25fc8f906620c8a1cac86707290296475861f097d01a60fb80a5010a01a21edc3db11fd12e60fa84b8888707dc04480688883209c4148443088116260fb806f00d110d6474853d08690e9e24783a684c70014131436d86da23fa2c3c2ef12620ba22aac8e90aaa26441b2415d840a0f3409e81ab02660572226c44d11fd101620280f8875b0eb447940a38402028a2c2c61311d9160e22488fe88a7114c47f43b9877223f22c0c61511d915fe30b88ec8af717f447542dd85ba) (ReplayFast.packedGroup 6 0x133a346c8850dcd07f634688ef0d1e07f4474468d91d61a344774829824620a238dc0130e35207608d881c8147007c051477f8f5a20ca3b2c6f70efd1c9e47c835304e21562335c64111fe190c31c866a893723f423b849a88cb121c2324029808200a2392c75709521d6c35541c58eca23da0dcc1b911ee0714393872486eb0dd412784bc8c9b193447a48358922121c44984a080eb01cc47080748993169426448338a4a1b0445787789063330415c45018a0210da417c8ed10fa061238dc5fb0e3520a630b85951019135647584d50f45209e1bd837d03c51bf637e88ee843713440a540b18162086c47440f981ee249407c4825868e1772053cc33187500a605381610051208e21e88fc90430ad4167841903662ca23ceccaf040f1e7465e82068cb7196c478418d831a07ca40fcab902162ada3b6ccf119ea341c2f884d307621ccc1f485150eda0bb240ec4990d7215e240dc4ef11e9206662d896f18b9205e4798299042226b40ef4491892223e23f2c5e10fca21221b8c6e306e1041e083857d11d1035e06b88e88fff165c430880a8dfb26a4256427b84f61bf447a47f1818a07a23b4cb8317311b4e47584e10ed11ace4748a8f0da5085e3cd86b280a301442fc40a3865e028a082c3b901820f02081c103020a085c19744f1973e13c45bc8b82888f11e422345c389fe170c3f7c4d502951fb65c7866917210a4647a829312ba0a42043c08709cd1fae6598d111982341415c87e98f3633da3f3c52103e51f661ee882f11f91f46078893701e51b162c588088b0f03642c3423984721b1447a47cf81b209442b3c8fd0ad226742b347cd81160baa114c6830a4a154a039c07304511f2e39787c9800607a23e2c80d1332204a3dfc7a70c2e000c18281e88287050c1dc47bb807607a236fc6df0af11b8636f86e08f7323c40f0892f03b9068e47681a3124a0692370c6e107711ede104819c8f6b162c0bc46878d021a1c0bb43a5811603ca07ac133079a0e92028c0f500a203c20b7c081005a12740f4415382a606d40b7415b988e319463384ef186613b207fc54102b607140f9408181fe020407b41c3868a0c9a0decb3d167e06f40e181e88f670d7c3d5c08b05cd12162b78484812305d404881768f4b040c08289088f4723ac2cb88610895162604485888da71af415546558a8a172c27e86548d5708140f942ff91ee1c9c2a5408d811a341c2f8876d0d5508d617f8b2b11da23ac58b81b3046a2ccc5a345e5811a1b4a2eac08d0d550d1e1a385d4840f0d1c10345a585fe1692164c44905910ab622482ac855f112415745b5889216d212dc2ff04b50a8e17f8234806b00d417f82a281570bfc055426185fe112401a8260800f00d417f8449000d09b601a82ff089209b463a44c7806a0bfc26344c1806a0bfc2608ba8859f0bfc01a82ce856b0bfc01a82b485570bfc01a82aa84330bfc01a821889270bfc01a8493170916ae00585aa89a70234269420d811a0832176c08d05d9142628485e48bbb14242ee42b9868e0ae2165c347198e0b2a3cec50919d51e6e2848cec8f3314f429f81e68f2f0514289478f83c6093c1734789828e07823c3c4f116c62db224ac85710ba242a052c8eb014a136c30f84948cd319b433481f2873f18e4477425391fa07cc30b86d707c50366129839e81af036448e80d68eff1b7437447658a9626c42a347638ec61d940f34777815203da2bdc8eb0af612564cc84948eeb316c1638c5c80e701cc477477384ea09e40f1432391f20cd4191434f869e23e23b8cab90aee2ada10fc8f719060bec10f476f91e211ec0a381da8edb3444689843d1a02340a3b5c8eb09aa1da6345844a8ecf34343978d0e8eb300d417f82b508320b3c2938b2a8ea30ec428a83e90e651d3637b86fb03cd1d2e24888ff119e23ca3a3c82f07be23f2398c8f904ee0ce418f46d190be214a364c6b9101516a61b083fe80170bfc2d486c916521ab4398800a8d93096c00546ad83662c52284cce70ca633a217fcadb0b162b72046c50911fa34ac3568722806b00d404684e305fd00d647586c9011a00d447484e505fd1b2647a82ff00720232224c6c90da223d21a3cccb19921cd4224834711e91cd61a288e88e67357c14e4731846a02aa0a6c14d11f91cbe41d883903e51096212841b10991cb6212841b10a51af655c8107156d1ade2ca86b710151aee128835305dd00a601480268c6b1aec47c41cb91ea07cc31a86bd03961502395c98f0a991b1e47b86c70a4a1142393c99108291c960e281b90a951c8e44088ec8e431b8c412471f9102140439d471b849a08921a2c71b0f6a0d1447a471b8f6623da03ec02b004d01ae03e806a8e2f23e413f871586a60c72389c8f506ee07cc35e854088ab11dc22a407b80f601aa388cb3d03762cfa1cdc8fd027a0f341cd422f8a4e2cac152421f991632746574219843e0864117403585fe00d404647079876313a318cb3d0c622cfa37acd0d1076343a0d9cb3d03662cfa184cca9061232aa379ccf51a051bc604580f08ddf2cf43178b3e8ddb2d945b6443b995210ec6554171882a05c422846eb849e0ee2374c6b50af11b9e21288ec84fb0a0413e81e2814701fc05146e58e7e26dc3a046db89ee1cfa36ccb3d0c4e2cfa369c8fd1a020ed42f58d051a221aaa368cbf50d8a2fda1a3ccc9068e))) (q (q (ReplayFast.packedGroup 6 0x151449949358c7e079a499c69913560a62498c6c110be22bc405492f89da13ca496c6b50dbd24ae47a8339051d249e32088fe874311b41d0423f971e08fc5c8492588da241248dc91b11de1904479492189b615c42aa432986720ca248fc8eb0b8a21842c9491b906e246a2e1c1130b85246e48d88f30c7223ba48dc8ff07ea0fdc19088f0923312b433786651215245e3b888f2922b1b042574913916a242a30ac7d30c2924460ab836e804f00ac02088f510be1be401344b188da12c22cdc3670a4211820a5c4ff029512c635c87dd0b350f5e35c859a80fb1494258402780fa009c47a84e50f5a1b041eb490f847e07a2486c85f0df221523e3c7c70011241e360845090571afc41549058d721b742bc46278d72114227ac6270c5e07ca10dc4f50442086c0f34903971e2e622cfc59f081123661ab86f0916708040f94007800e13ca3e5c74113161d122f4c4fd0bd11cce3ab81f28cbb0bec640451589fe0e121f4c51507d1115e22b845b1211179632e88f8886710cc399408d88660adc04685e50f95208646c88b310411db6219876c8eb3236445987588bab10cc2ea44f398e213ca2decc710b790fbe63883ee806b22cc01a40079166236400344c79166131a260c8b311b21302167c8b311b20b3a15ac8b30569086645982188833236420c449391b222cc24945ab91b216aa005c8d900162d7c5bb43b188660ec21f4c43307d124066388c7891f723645ae48e791b22d6a34ecc7118f5125e34e88f5092e0a5a34ec7ad09ca154a258c7ad0d390e863e184fd0e750e36258838d0741114e47f845312ae0a9a472c53b090a1572471c359074523461e4893d064d125e1a288d088bb23f42ce882d092d03ce03f80f2805700ac22e471f8f861c7a470c8f9114a0d5c0e3880d8a620e8a32ec35707d909b647a83390cb9098646c8c7111660984279865f04d91d46219820d0ea11cbe43882010e5d1b162c5880d138e1b1246fc64111fd237642f87db1095144e04b81e886bb0d7411d4139827204bc289465f9032311a219c4330cbe23f46a388bd1a9110ce21988f08cbf351c23e8d4889e32e24278453586de261c1b2423f8cbe07c4478416b91ea08fc0b589bf0a69177e2ef816511d9236e09885fc91b320dc5a9478791e22dec5c38786914b23fc23c87a0913b227445288f48dcb045427f86e4913b23dc18e832711d209a444e47a191fe1e842c148bf91f20ce445f4023846e209c011828e91af1fa468248d58bb2146a415c82b1025234e27684e989d20b22271c4e3007223aa468c0390aa523165c781ed17211da60f88b6317222db43b448c391f215644b685569183162c40648bf91f20d6445dc0a90ab11b9623686e48d6711e428842ab91660aac35948b394ee02c453c48b196de2e0c3f34837906e23ca227c479089d22a63148c52914f23dc3d6889c914b23dc193831d0f5e23a444ec525095d226e47c8335112f02a42ab4893891e23e2448c6ff0e02079a447c1e3111b0224173488b90be204a3d0c97709411dc631e863f03cd0aae15582190ee22a8a385c87d0fa6213a0a1c8fd0bf609440a147098a3e12b2355c7090e16154a24bc3e31376125a182c3050f421aaa3d5c47b0f552226128847b0f65221e32088f2910b316c2548c5c90ff0a1c5cc8bac8e4b316c3928c5c8127024c0f4450980ce076202cc2dd00b20b8a143c509050d0b2628482c88517142414545b38a1216ca12fc50904bd09862848260800f1424003426d8a1209b2436c59509091aae35581e8882721b420988f488bb02d4020802688b3116422e81b090ef0bbc02a82e68e67322c65185d3104a17ac26983b10e660fa428a82ed1a2234143f48831196616642828c968ddb2e7427885070dd921ce3ef836a90e31f643a381e890df19a4477457f91da1674311857e8c6f2cf431b8b3e8eb7316c3ad8c5c8fcf2e6c5b184cc8f9733c467a418d8e8e1f2a0acc159031a127a3c8c79111ed1f2e3ec87ca8f231f9c0df457b91ee1e442bd48698d1a21ec17c486591fa108c17c441388262184475486381160d5c1734509977607f45dc40ab8a1202ac42d8b32815702ac5a5485b967a2cfc595895516511a36346887b11f9216629f85e8908f165c36088099012271440540bb817602fc17040c3818e030c170424384860892321c6390c82190c47888ff08ee123c1f5484191d61a043d142f991fa11dc17c483b901a26cc40848378c8623ba2a2c5430a8a079a0d8c1b1035a24220a2c011001a23f42fd8477028a0872419c85313422122016c357005900f647a8331046e00f23cdc8f906a618723b1cb17099223ac5a38b4903662ca415246e78a8e0714347c26911e9187647c82710d1d10de47680fb086d140e6578cb10a0a325c281415591d6136c0aa459391d618742c9849e870b052c2f483848af71afc17f415582aa15ea25cc1170971170e23685c28d1f0cc419345b18ec6207225cc24109710e1601c88f4829b23f423a83850299084e45482128b5b16c42d68b8f17222e1c5bd895916f11776451880a875b0eb414c849111fd1126125835305cd0d1e1a3844885970b2c22442ad85961772143c2870559096e12d8b4a8a1302ac5a644498f36142215bc79b19f10abe1578449056e3112316c2af188118a61578c3e8573330c15c44cf85f623dc21d862d0c52) (ReplayFast.packedGroup 6 0x197649988f28cab1f5c48243d78eba0f5a2e1c1150b8517f635988f08aff044c372444f889e23fa25cc113097114d609388288997045c40e44c1801e1c6a051c01d01450a4e14988f8892f18e447941cf86fa073a10ac48b042901f603e88f688ab234447c416b8a6a23a20abc15702d5106637d86548593197410f403980720b2219dc3350675105e3d28776874323b4348857e865b0cd4354402b84f200aa192c1c703921dca18bc16102be078a17fc8f108f2077a149c271117d00ae0b0802a82170a4c47440f3821603ca177c1d900a60782134c26906490ba644b88f88527125c14942598e2a23e211ac259116108a6402880105fd087611488e883f7217c360880a83f31b8c1d041dd99fe23f4678843d0d6107561b3877e83271064265403996c61302013c8f3004e249c477402791e600e44778475106e18e4013894b0a2102be0628950804f23cc01380af11de19ac248863d0c7e224434688ed0bb225420bdc17b123a05e20c0c23511cd05de3b188e6828b319c48040c590be17842f1889112c102be346865310be1be44a2402791de23e447980270e9619ac47c88f3004e233c47f874b11ea00e41c083831249009e47988ef124e009a021c53b1265009e47988ef0d1a064c3c7890f11de00e447988f9004e23d4475803308ea1a342ec85df0bc623b420b894b0842259402181d504f202bc1a6831512e6088424c881d10a6036420981810bf619aa057c8f504ea09e42ec88ed0bc623ac2ef8033067211d41a7848b03ba1f7440e890510a6036420982ef10ee223c0a2828d018a03b42fc80d1015e05da0eec5e30ee10756475803911e623e4013890f12ca010c47a833906ae15620c9c9510e0a1c0c3b8418191d602240e482e9065a07740c0810902ee07ec10140af83f22422021c5d911da252c2f185df11de23d40198339115e11d43468659015e02b449582750ee60c6c0ea81c70bfa04e430784550b161f6c4298413051a25cc0c982210d72207436280d9043a0c5c47788af05de21dc02182d7031a1a1c0bf492b91de24ac20989450fba1dc24b9c63f11dd259647988ef0bc61c0c3b8478f8f1e23ca487c8ef11e218e4479478f8c7223ba013c8ef11e61a344b9803911e623e447a88e9121e11d44b288eb0bb2177c476894b01160d5c43186b3049e071c0e485310f1e1dcc013497392de25424b8c47510c6093c1ab808b0d66071c0e485310a521e3a4b7c7050e061dc24b4c7a90a5d259631c88ee921f23bc31c88f0917730ec4b1425984b22e62456c8ed165606cc130404380860bba3b4c8f90e2b0cc42ac408d9062081c165808c81ab03541464005883200143b481bc88b72ae40888ab683fb05dc3da81fc807300e4479868d0df223f44a1440d84fa1c5210ac40d08b60cf40fd821483ab02bc0ea46e9835e018a319c5e10442224437444ab8856145a12cc50716f507b642f870a807323bc4798641007107563318827095503765c78b9103da243a01cc8f511f200e419c88ff01ba124444b40dd91fa1f4c47a88f9007223ac01988f311fe2594478868d115a176412c88ed03ee03743b981c702821aca0e7c15f0955064e3e982591159043e31984b281bb23d419c806786ae22ea01cc8f511f223fc4b4849112ca23c401c827904ea183c13a827911e211e41ab834f016614c406e80670d66043a01cc8fd11ea23cc47c88ff12d2124448888cd11d61a3401c826911a100e647788af11d2149434188f506de154c01c896f08260a3c19886e708a2073c40184ad0326075424a496f91de1f4c4a287050e061dc24b4c68d11e625a447789510e0a1c0c3b840f1841203c24b5c8ff114a183c0e480dc92d323bc47e88f30fa618fc12c47d1811608243e842538256049409482528ddf2dec5cc87e70dde1fb20f8cb8f17221fb40f881ed09f5251e5c78b9103e207b4183489786ae225a456c851128e25420d6c1ad1159259e15b8d0492cb23bc31c88f2922302c41ab834e8dfb11b44a841fd83fa1bf225ec82709791cce62d8c5d0eb61cca377c6ef08312066488855282b7240440c815a92c7313c4a64961893225124afc20503d1257647c85310bc9256e5d8828a92b334344388d0e925723d4019892a92af0d5c2ac404390ee010c3f84955968e239a4a8c84d138e21221f2c77307c912062408b3e929b319448042678412099a4a3c27b082624ac47c47158e2a23e213dc27b11f1251642789a710a5250e42f87d30da2269c427493b8df224ea4a0c1410a2124961ab8531069d021e2988086885f10645b74429893a0b9c12ac0d904a909662f089250441043e346808b10c602cc05a849d01b20acc04f81e304aa019c12c81d9085e043c21445018d321402469c41909990c166548cab06120c12279c8d309e50c163d38304920f31944808c8a9143228448344f58d82222a253c61707c5080659e8b3f037a080427a424585de0bac12284a6850f2eb4143493f85da1d4249ec08b0a51248e49188f4844b092c112446988d203b417746d18fa61b4214ac03105820a52491c29712460a52358c5eb0fd21ac42ea450d89ba143249dc7d3127621ec4d386d0927721ec25b49398ca612da18fc31f11f11cbe686872f1a1d236e47c80a90e6119766468c9d0a06197465748ad83f205da255c1c711b50e36255838c915722b4455890a926f)) (q (ReplayFast.packedGroup 6 0x1cd609187348ef3048c3bc421b924a23e208ec1170435028605088e880af047402b41f9822607e242cc11310b124864c088ec90ef21dc476478186fe24822ebc5d70f0124e620389388eb71d6c47f49a18fce23e24cfc64111e5261e31c88f2925b18e447945b3825216ca426c75d12591e5e1c181c70f2d1b0e42688f285030a043614223844632a24c2c985045d181647a83310c09243647c848f04ee1f9a00dc01b002e025a471c021003a025a39ec8fd067e126a2e2c5c509750ee6108869703b102862b988e2813b027405083b8805b0824016464d90f62432284c8fd08f60922016c08b0059090647a8031048105ce0b988ea80f301e428442438ee223ca120c2c10c99024e0d2802f0125076e32088f280af23ac12088670485013e02b804f03b5015602f805503b51b4e47c83610152230a111ccab0612088a2c6c6d5073a1cf43ab829687a308ac16e42438b1a1b4a037c8f7066a01bc16e4227844e090a11ec98707a106ee0f485f9037608f242cc701044221620fcc87b03f1091e12388fc929723e41ac894a933b03641dd402f834a00bc0ce41eb865e07ac3d2484d93560a623d7c7af1099253e4a7819e8a9b1a0c2a6836f09ba147c30b4999816215624cbc86110be23ac01988f4845f08bc0bb40a591d61a242e080a48b2723ac2e08592932b01bc03449938fce23e24c8c94111e5263e47e85fb048f091c432498d9946174c41285eb09a60a741f482ed1a2234143f4883113170bec65942e788f20b9a4c4c55506ca153403981bd05b926164aa852702ed176e2ed88f29307123c47c4235846a0a1a085c3bd021517762cb85dc92ff01c406b4877835604ec0d242a18d221a6c150452d92fe23fa20ec8ed083a011c29647b388f21eca3d7c9c910951bb61158273044908be2d288ed16562ccc117462196da1e1c5c486ec8b4705242d181d8836f18840db88ec8d1f1ebc347449386a6094443b423585561694599895516de124c11a88ee835b06b447547ab849e1eaa4abcd110b0f0bb42c3492791da069408285f88ea31ebc19a80fe8d9f163c3674735824a137447240f1810a03c20bdc17b11d5131e55186bd098d1c4661889268b0f08343a883e912820aa219fc65306e607ea0dec33f0e69025e59e8b3f037a23ac29388ed0e22255a047c097011e076a288c8f1027614421e4c3c911f10b4e169858705d60d8439d4981835e00fc21642b79a020adc47e497f88ee0e4a4bec34508a9179e35c85e692eb0fbc2df4973841e08ea4b8c247057a0aea24fc5f903510f2633183c886bb1a042cb849e8417082c1ae452d841214b2162c7d705891a8635088f4908f22bc42349658d721ffa1eac617102220ac1ea476b8ed6079a423c86b108d1856236861492c3190447f411181e604424abc1b703d10cce1048332929714c42ac480d83d20c1c01f82ba8d5f23c41048788845f08bc356895488e3203447c436991f209fc357409b91f2123c04d838906d10d76238835c8c3322bc30c478991e211dc0a381d8889323c423b8788845f13244aa822f08fd050e47e84750285099e023847904ce022c2248530901b0d6440643698cc60da24a0c491119e23fa0b7c0a90412022c1ab816e927f2e6414544ab844212aa49cc4130fa625121f2c3e503c5225e3148896926f217c37c894489af23a429f84d6822304440f448a79386229a499cc690b7924ae2778c328e531ca44294927988e13bc497432984ee0ca2490c653096d247629184ae921f24e42c1472786721c9a3f9c7f31006213a25ac89109691fd63fa8cf085630d5c05488c2853b0ac414e45d58bd6322c2ea8ca30fd5241629288e8920720dc32085828ef30ddc3bc49018c7223c2290c5210c2d23ee2d0866308851a9e3e186a68f0313fc42c450b81b21b8c431441586ae1f320b8c7810a1503fe0b880ff0829239e14180870b41238e33f836e842722d410948d18c5a314a034c1c900d11de627c87408a4314843ca87788f9b11e43e6461983ce18642c7880a917f23c423c81c712810b1635c86de84db23d413b826c85530aa4162488d8c7223ca312c4791119001600289028c47188c312890a89af23a43d684d7043922f64bc82a6916318f4477440b8fba0f5a06ac8f508160352450c2190549225e629882998d21e3a3f3c33108a9139e04284e68f2302a41e4476d8c7a23ba3adc4750b050fde4a681450eb613b43f684e8804f0fdc01346ef994632ca34ec03b08d517c6478802b03c617a60e485f0804f23cc01388ef0bd218fc258c5e1096208822f4c8f311de1a342f445f191e208241a8400596f623c437780050fcd17a624889510e0a1c0c3b845b3824e04843c8448189022cf20c6cd0d031a343a15bc2b70eda34141da8d110be224fa1f6c8f906a60fb229bc1f306ce14da10dc53f0226086a134c26911f1050e008800d028516c608b811d0b6114e637d85390bd10abe2d982ae84bf097c15745b58b6616d21d8c25f0b690ac61d882b085530ec415445bd8d3a16f240ec69d19211e3e34e8c8e84b7096c47d40ab815623ea145cbb3051511fe5a488e688fb11f447e88bd08fe23c2011c02311e91dfe49288f88eef25c44784763926e23ca206c40d11f11c6e05888e2865b0cb447c471592ae23e2021c04311e51b9644b88f88d8b228447b46b38c7223ca358c92111d1) (q (ReplayFast.packedGroup 6 0x253c47f881f186606641f08aa304321694055863903990f865d28497039a02ac12d82a3165625dc58b40438bb2010a0e6c809124906664bd89810c7e125c34189830c7a23e4054883709c21a0c338856b0ada158c14984190e9a1dc4433819910e2123c48681cd0aba23da0ccc5f3072a06640758743071e0f843a487190ca223924c1c5cd053126060c085d9008525ee5518219045e05dc47c83990653123c19449778b82010a2aec5250ab921a6595825b030220245d2825f12b6125c43440a386ae1f4202ac0550145253e32088f2924b097c434895a9237256c12f44b7910212da434cb730f0d207e4348b17054602ac40f8ba5076121a643480ab04b61694595821905562a8c54788f30b8214ec34c8689075a23e419c82e889731c1425c49158432169246ac8cf0fb60daa25cc4fd097121a65d283b1103f002c2d68b6316e120260058b730b5900d655186bd00691f8621588488e23222447e46df8e2223d21b1c3590fc1096638186de847723e41388258841f083c1b1823a8fc3011c07847278e4e23e23ecc8d511e913ee40f845b09f613123b2c27b0df2249447a432391f20d5c1914723922223e2333c68f0f5a0ba4474462f866a1b922a8c8f10116082428885b9065e14040f444ed8ca61f8404944dd90d21c8a223c8ed0846051c4bb8209008e253a1ebc8af122906d6457866682cf320c47b85911331055e3eb83d7036a1d92098c8ef115e04c42c58167088e23d4203891b02ad111e360885f1011055e20088f8812f23d426e81570aa1006e6868d0f10721f6459e8b3f0036025c39788eb0c5e06cc476415b82b625321c6c983088d03fe0c580fe80232334464838c801b0054006801111fe118c2324145929a051432f84ec92ef23b402384230a99093647e824d10c91cae3e984ba8c8b1dc447944f9914622f21c5c3770716220c27c8644880309dc2478400810f004c0088086878b011c1e244838e56120a26cc8eb022e044c43584d9130122de23e88b70b05258e55c8ab7103e041c392495986ae03da484c12b10dd1e7e654879f19552306346841b12a103ae43d80eb11f9209e13d89a081d723c4346888111da0824357814701d606764a7819c8f7f23e447f848f06420e1c1c483fd12b91a763f488268a4f25644d44501807603f21e6c357074505d64768b290a4e255a048c09102ea1efc46043cb8a0223b21c9c8f9037a1aa205bc4a112f60e4a040c3cb079a0cbc1ab80b701021a723dbc60705111c4e23e88348b7323c4041805303bd06960d288ec82d323fc1c08168818323b447e849b05f2030401745b78b6e16e432f8c5286bf2d8c31042e786be022c12582e6854b0aac15240c9819202da286c48b091a24221a0c50d11e90c2e012860685c323dc038830b06820b82286c3770a1a1c4a2a6c8ed028e1eda002c005050d060e220854c80a3060c028495f903e116c4af84c492af2ccc4aa490590be22044a24321891e0c820a6c84b0f5e0532364c0e70b45082e246820a8ccf1f5c36442b1856223e2330c8ff091e1e82232c8ff091e181c190414391fa108c0a1418f8b2a063c3338661092a20421a5cc4709de258a02fc34b08c9014e029805f05d521b6089877111dd0f6613f83d88c6f233c43640978c6e025a436c22112ad070e13f81c2809b125402643a990c20ea21f5c3eb11fd184e1258612834b04ec0d581a487cb08ac1f24093864223fa017c8f1028e00bc224878900a6024a409c6831209112e22588ea901f21bc25647c791fe11dc2c1445d88ba23f21ecc27b04e20f6211dc427047517fe409899b101d138e2cb85fe8967138c4c442318462248a16ec8b90d3e21e43e3404d915e20ac43684b2804723dc47a823712ee008c02682dc88bb21f422e495788da26aa494c5d910fa21221c8c7ad0721241628f816a916714642a945398bc614e21a1c8f5068600cc2fa41c386a6070a225c4e108951e961a9832687b3250c47a42b79062081c16582b68207040c1e983d90f491bae37588fc828323c40a085fc878304fc1e043f7989e25341fb8c5c911723bc5c1849716f5000e11f800290e309dc47c48279a0a17b44ab446b88d621c4445422d904e078c112c22d04490ef61de8905021521363b888f287d711d41f547ff88fa22dc3d040038a0e1fb44788003118a07a2318c7d30ffd069e3f1884c834b23b40d28929034d100e31c88f287f3100c43e83f8812f18c44598096909f21ec236884e87f3103c20983f911d510c641b86410511088e21880030445249647c83570ed1024e049813d03d1075618981d48e9f0cd44924029850a00a22eec86b0bb90ffe05888f906ae0ffa088cab902222ada36dc74f0db526962ef868d134a24820e0c59710c20702296c8ff08be0dcc29649ab8fc221ec424475784e20dc21fbc94d07ee1d5c62d49a9991626324d1c20713330bec657440b8e06102a45ec8ff117a12824c0c8eb0b8e112a4bfc47b111d254e104804703512496474832f12fe07a211ec8f5047a1502410c0b106ae230a3c8c4e311e91d661ab8998826723ac09981ab02f51b9e3ac882111d50a3e3738239051d157627086890ab9192647788af0b2a12b40c7864884b7096c59e80ab05462c5c58a8953167d0d2647b868f069109ae47a84e304d51d4619c8750859f1e4447c41118aee044211ac2cf0469) (ReplayFast.packedGroup 6 0x14d41e4836f0aaa1ea43d883e70f8a09ac275887b08ce15241f141a18c721a5c32088ff11e220dc23c80b711f20c8430a88f5091e09dc0b18049042223dc198860b064e0d341aa845907ea068230ac8fd0cea18fc31e861511d5075e0eb89128ccb11b433246ab91e205041334697906e18e433e86710cea18fc31e88fd08da21ec4a846198a620d8c0f145f591e2051c2f885c1802a004c3b989928aa7253431444f38d821862259c85f0932212a171c2770b8108ee5b1862080b30d6411d403d91ea0cc411b805905c600f43f8892288df23e438d855288971dd4279428b96f62e0c225828a868723d4198823708be0d0c25985f486b711bc1ad897280b308dc22f8058895730ec255455392fa154a1cbc87b072d1a1e27e893484b31d7412c4589885e16222e3c8eb0b8e1daa337c8f90ab209a419c852e89630c4c258466590f6254232fc14708460672316c6ab0c590e3e4758597071d19761ab88f1117e14c4378461590f61852255c5a5095502e605c82e88c6f1f9c47c45a78bd6169a225cb6311a50f8647585970895041e43d87e48193041c1f040b981720322316c4410bfd176e34b82ee85c723dc11b845f05c50ede387872887670ecc1db819c8b8309ec43d884888b7116c0f8405d80fe105402e8958898721ec24488fc822f045408b84c2894f0dfc25345af925e231411f84e489e7000c2794207840e33d22d3c7eb0b0d16265c180c28aef328417d85c919662094418869c85730ae4156869c86672e9447688eb03660604217888b01850bd619988f085e30bd4178450185ea0cbc280424991fa0dcc124411f8aee047c4744063835e00fc031456b987615aa004c879117200222bcc2a511a613a4623892f12c60982281c1bd0662114226fcc3d09bd0f2647c827706720f221dfc8f30c8223ba1ddc8fd077625e41df43c991f2123c1e444f9890e13e2203c423008e0d644b8416d82da176c4764401880e1002272c885103512ee49984a90b7905d61558175162d12ae414862d0953197c627408d8b2232d4281808c89131a3444088ed0412051c01d819c889723ac435844a88ff1704244854c875308441d6439788da20ca18cc4e50f210aae155895508fe216c152431591e6176432e42eb864a1dcc03788f305d623bc47e80850c721aba175c27b04ee23cc0cc874b11da17644408950833b067447640c396c623bc43f82870a0e2dec46940bb818602ec1dd41fd8b06194c25d406f91e609dc13d806f11da1f4c327874b04ea1dfa037c27700de1f4c43d8773064a09d4331807b03ee09ec1cb874b091a122c18a88491066214c479822111d6104c4cb85df11de162423c8089088623dc03988af08160bac24e82fd0f6a1a1c0fe8319095a196c2d787c90cd10e5e13a877e8267121c45184a081e319a4332866f0ea6242a037c8f304ee21ec13d806f026623ac2e6872a80df1dcc13c806f04e209dc43d81f704ea198c13d833901e21dcc13b81f704ea198c1928339022a045c31b8397062a22921cbc2770bc609c443d827b07521c741cb80d90dc618921d4c3a90f5d03c621589450e3a03c443d827b06c20c543a286dd12d6233c25540f181e2069c1d484aa81e309ec31280d90aae1f2c3a089410092193c07843a98e96155a1cbc7cb0e82012427f80f181e223b2099c033081e1dcc037827104ee21ec19282750cc601ec0fb827b06721f4c4a28861100a1ff41d488490c9e08842ef88ed0dba04cc2bc85690e9a0c54205816f01121f2c24e84a903d20a341cb85a68e9b227c3d0406f91ee08dc22f806e8ad311f423b856887531d2c46788a48447250424783a8840f081c1118cae8e870d4c13887688e63234c35684cc874b082404580a901f90c0e10483a485fb17e417e830303611c6647b88af0a951bee47886070d5d130e3cc868909850d761ae88ea8ddb158c3c346e7854a234a328c3570f55086610c895508fe216c450407d91ee1b0445788a700f919362ae85630b5a1e1c48d462d98d61e3a314cc6b103916f663585bc8baf31a440e45b78c5a16da2d2c62d18a915b631485b68ad718a462a428b97360a2a143cb9b050d096e12d8b708017096c00540ab81562dc22b1c0ab16e51576055800a899b1b9c26644c98dce2dba155c2ab0991120e15585a484330864264432990d60ca2060c0c111e10f9600983e4805f00bc4764097812e23a21e0c7b711fd061e00986ec80a3061c028408f91e223f404783c084e718e4479422d84e608b2213c77111e509663f1825887af0f5c47b43cd879a23e21e2c3c511d9046e08d886c86430c8447f420b884e082a1c8c39111e90f8640988e8844b09bc11243998fa619321afc1210ef1047608a811c85bb120c47440b7816e23fa162c8cd05b9069e37f81a683f304540fc4119822e216202bc11900ad097e3ae82c4845f1bec2eb41cd824624220bbc8f902ee250419c82e883330ce4372417783322a3c0e68199151e0aac4a788ff103e30cc12f822f02ee1a6434085c1053202c41cc88f9091e1cc212fc199151e0aac2d280ab16e62e94404825f12b62d8c31041cd974a0aac2d280ab006a261431c81cc8653165c30b86c1115e20520ccc199129e23fc29d8aa3043223e440f8c33065216940558ba507c20e64117880916e6097c1af895a87c316940558ba502ee24b40e64199974a))))) (q (q (q (ReplayFast.packedGroup 6 0x82447581b3174a11e41aa883700ba0ad40ec8511032e044202ecb1716562284199402d8c8223fc19788fd06e600b42488430805b0e94320832f11d623e401686b316f623dc292837511ea1eb434187350a76320462384ef174a30c458b82a30aba2d8c05585ad076216ec1f786f9036634e468c8c9700862cac0c0823b12b622a44148ca10b9e0174320832f11f223f447f88eb0d660dcc0f5405d951a14bc32382a511a60ccc61d83f700ba1b7c274812b03e20ddc26185650ac21cfa02ecc970b320b2465d82b6805b23fc23c88fd06e6051c1e38249039e08240458357082a1eac298802d00ba03e429481e901a60f04303815d091a11340f284568767188c30d43a586ea23d449d864111fe0cbc47588f911d223f41b9863903d50dd61ba87030e0a1dc21bac3750c72190447f88f910f623ac19784790a1600ac18787d3128a1ff41f18149106e17f21bac64111fe23f4197814711d6073c47c83750c7217c215cccb305710e6e02083b2871b0ce403343658c46133a083c1070bb2193c3f18762865f18e44784305860a169a16fcc4711a20b7a026c56f0ae215d42b986170099019e03388f8865323e40548764842b23e40548714811302241dc41eb91fa0824045876f06ae085418781eb00820e92187c08b08f61bec127886283d723f423d8147078e142419781eb08420e6a0e6ccff0d39056e61e8c4f02b5001e495800682572e440e68b8e8043008400f84e4824304840918732825304a409587328033005c00c84e485bf20a449584aa857f03fc46f42598c8223fa0d8cb63099903fe41b80fe80e323dc0d884590bf201c418782de84a722bc37a876706ce24720fdc3ef0956172441285d483df050c20641e1833223e20e0c19911f103fe47480ff11ea23e419c82e882ff23e419c806f059d05ce097817a82d3106c1bf81ee81ff03fc47e893b009207840b484f711d2028c47c416983c205a436088af01fe23f4024817f11f223a40e0817306f219aa0b9c8e911f222bc47e88470cd6194c1c3838908c6198c22181fb07fa0fcc2c5831f019e032c0b9417f91d61a042cb8847071a22943ea817f0651078631c88f082d323e447488f7066a1b9207fc0ff11f1054632987db0b0503fe23a80ff06e6240a07fc1690fb6094c46784750266217c0fd889f0df205440b487db04a61b042ee88eb119e11d4099885f113e1be4396837f03de03fc47480a903c103fe33380fe82a323744a281510e7216c436786670d8a23a405481e084a723a405481e111ed07be0b1840083c30c8c47441c1850a18420b4c1c110be1d6c32986f907d625141c1816904361b0442f86670e6e15020e0c8f711d20cd437240658d6601920aac0490d1a18340ce406580ca19044788837004e051c23b88f90092190c2c18653071e24dc346888104120672032c02711e2051c47c88f500ca07041b98381070622bc2f8815483831904478883701250566177849e82ab18fc31e868311d6173443085970f4613541ae85c70932179a032c8f511e223dc104802711e220dc32088f9117a121c23b85830706194c032814703c217d434188eb0b9a21842cb81c102aa2044437870902b1070e01388370c7219f2013c0270c7223c2013c027106e19043df4027804e23f449d40c38326030a0b6c16d02c60f8203bc07711e105160e188f881730514645408782ca1b0a03ac64111fd009e03a863f004d01d632088fe804f18e447c863d009223c4013853b0f32000403b40278d06068405c88f90c7a11b447e887b04a623dc47a8837075a05442e68221085623ac000893900ea094c64088f90d0606841d686030b9a21a46198ba5162e0a8c0c086ed12b615b41f788eb02ca06cc0008b2b0c8234e40a888370c7a123c68c848d091623dc65d88f519fe23f4024827106a6021c47588f108f223d418982590472009c1de842d057e0af42fc81b1010607ba043cc970d5613dc043825311f21a0c0d083ad0b9a23ac47888f711ea073c29885610cdd021e678843d115e1ae429a843b0b7e20942f585871a2234143f48831196632841b284aa80eb102c4788479082a218c0a083570a6201d405f855080ef082432e407591d623c423c841510c60d5c104802b017e09542dc81e304ae021c03b807483df07bc32d436586aa0a941498a8c86ab2dec2c440b98d6623d439188f911ea0d340d0863d04a623dc47880490412102c110868703ce1b0c09a88cd119202e412988f711fa1f4c371887b0d0614941b2844107c605241aa434d91e211e441b88630282086c04f866a826304c409642538c7e18e447888f90092094c058853b04122362129c3f511f223d447e81a10d0621ec41b8467091e0eb40a885cd0bc2088421588eb08da000436e894511e211e40248357117e08242fe802b0a621bc40a481e3088613dc12983e300e60f243fd834c88cf23e413a88f487eb190447f4275934222fc13a877e85bb110416e403d807a23da1e4c6690116196a1aac8370c7217f21a6c7f709590a2e1458507127d061e00a837b030d0a2e217828a834320dc31c864111e21a5c0d088f904d723fc1bf848f05110686338867511fa0e6447e86970c8223fc31c88f10ce618f441b860b04221a0c02488f50342149423c80b7090e23e42478321114a003432983870cba1a7c349855f09ee13f43b886dd0d72) (ReplayFast.packedGroup 6 0x256c326864111fe004447b82fb1906017423c88eb0366006469c8d19192e2cac15283550b6e0fbc2df893b11ea30cc2558ca1196623e465d874304e20cc441882cb087a00b420781870046181430383da805b33c441887e90bda161c6888d05111233fa00fc8f90c8223fc02e801905ce011c35980768023190447f805d08f223ac00c80d511f20d4c008864111fe006447c835300ba007c23c86b3106e014a008c8fd0a66050c2118251028e1aec24983810c4a020c44783bb04fa0c5c4748045018e03b415d85f901a2036c21681a90086080c0448010803f24ec00f8019052623d200fc93b11ea190447f80d511d21acc00f8043092200b200fcba5162e2a3415582a301aa23a4359864d127630cc376895b0ada018c67887d30a7623e400c88f504e2190447f83531976017447581b31a72346464b8b2b054a0d5461d85a50976007c41280e5119a12443cd832719021a3c255852f194201342528cb31062035c0ee40e591d603940b2863d0c7e1992072c93b0d6623ac32088ff003223d402e8479106e144447c835304e20224105847901ca011c3d982b30859022647c833709160c9a031c0d511d214ec47c801911ea09c402e88eb0c8223fc0318089008620dc24888a48113190447f805d0112124441b88a48113017409d88eb0c8223fc0e780d508f2006404488eb04120692044c161010e20dc044822c80c723d420788e90a4a14ec3418307021608cc0f480310482018c347811f0a5d03960d780e481070d4c140888e80a7020c029865a81cb0bf412240d58c8223fc02e8019008e082417388f90d661972069c7dd0871007e64b85cf0b7e328417d8c81095500762eb84a90c51005e00f801d002e23a4054874e814712943cf836480bb18e447840198c8223fc00c85cd00ba23d437c8867014621ec3d789450922194c33540a391fa20dc31c867c80bb00642e6864111fe017447b80a30922035443d80d310f623dc2e683290e55034e47480d3016214fc29e87650fc1038e3e9836a81ab23f441b86390cf9028e320805d11ee23fc47c86b304e9017602e80a301aa006432088ff0922034c29f853d085618f41cb40d591fa100c41b867c81a712442e68681075a068431e863f08da0e5c3f7842a814723a432088ff065e028c47c827300dd028e47e8639106e19f202ec0190b9a028c2cb886100ba21ec39581b50e0a1dc202ec64111fe006402e80a311f222bc19788fd0c72051c3bb84b90c7e1dc424c89648147190447f832f08f220dc3d0405d83c223a2016c64111fe0d3447c4019805a24ec47a864111fe006447c8491065e11e443186b3117e1dfc04f88370125004629d88f510be1be43418525115e1eb40728647068200442ca84ac805b190419788ff0c7223f40a388370bf900660168cf1162e0a8c47581b3174a0cbc3208d3911fe346464b88f901aa038c49d843d1866006447b8c8305f618e402e80431656060443486ed12b615b41f785bf0146038c49d863911ea23e4197864100de23fa051ca8d054a0d5416f8ca119660ab465d80d31062073202ec639003223dc17d8c83005a038c49d8c3311ea10f406a864111fe23e46788b17054623ac5d2832f08f2311c69c8d19192e2a8c051808b06ae035c10c8a8d093a017467f864d0dda30ec4ad8c4f020e15b445482df0b7a087c65085c90571006601680e3127630cc21e80d511f233c458b82a311d606cc5d2864111fe0cbc6238d391a32325c07c80430d662cac0c088690dda32ec4ad856d11520064071893b0d6623d447c832f0c8201bc47f4019951a0a941aa8c3b0976034c67f801919020bec2df88250bd6161c6888d050fd220c45b1811080df22fc037838c82232dec6238c9706aa234c61d83f7189e18a4650859881f300b406a80e3127630cc21e864111fe23e46788b17054615745d2832f08f2311c69c8d19192e2a8c0b980f901160d5c10c8a8d19fe12742b185ad07621acc376895b00ba16dc4688cbb187612ec00c8c4f020e32043148576820f311c6278b7b186623d41fb894d12c606c207cc1470c721dda071c6b3022223f206bc02b061d035632088ff11f223ac197847911d2065c43d893b11ea0ce4019815d11ee028c08381770412022c1948357082a02a4317849d01f224e417982f70a5621dc0d6850d0092038c06a82d301ad028e475893b11ea00cc43d8479014605bc104808b0652142c1ab84150c5e01240d5895112721d0417b848d091605940bd8417025e0b34037829082bb23a447c8197127623d419c864111fe23ac197847902e6041c595815d190205dc104808b06ae1054054849d05b2140406b80e30a5505de43d816512a21c0c3828770820f041c18a863d0a8611b20aec8e9005a065c49d88f502ee30cc5d28b1711d62a3c47c815d12b615b41f7864111fe0cbc65d843d1a723464152838d03ca09ec67f8121066600666788c47192e30ec16f8c4f194210cc2e7894d104a00620f2c02b130e0c3a0b9c8eb127623d443d864111fe0cbc23c816f03560e3413d806f1272057c0b941218bb222044a8401999e20064090872f0609065e47e8837130e19f20aec2a30556158c4c38786822320dc33e402d86ea23d449d8641005a0cbc47e88370a5903e61ab841501521402016c37511ea00b449d40d388f20824431839b061d017658b82190116)) (q (ReplayFast.packedGroup 6 0xec400b863911e201a43ed88f711fa20dc2964017810e33c410488f900d200643ed88f716c601743ef87dd0a8a0c5407c818116da320c62384ef0b760fbc58b8b2b174a34e465d8d01036634645478017054a030c61d803b0696149a04ec8f911ee23f431c88f104b20cd403840878fba14e43b8405f80d200643ed88f70c7223c45b185ab00ba2e945bd8c47013634e43ef87dd138e32ec6418d01036634645518915015616b402f88f911ee23f431c88f104b20cd4038405f91ea30c437c84ef076204842dd8b2b07de2ccc4aa878716da256c031805f151e1e6404e8b171142030c4698c3b0696322c651898b0ba60adc0b386df09d22e3c5c8812b047e19b40c68377131a1fd411e405f80d2194c00c87db11ee23f45b1805d03662a8c48a88f50df204845958b3312aa2db464185ab015616b412c8ba518620ec462384ef0b760fbc35e814708ee34e44e38cbb1a32131c02f80c318760d2c6458ca31316174c15b81670dbe021c2748b170b9a0e542128489020a037204ec5cd0d861a5a04dc8f911ee1d2c191409991fa0e04126408987ba20e43a3844a80d323e412c88fd11ee0cd4044806911ea02a435980718cfa0c9438a406991fa022400c825911f201a4246848b092223dc19a805d10be1be449b884b09461cb40b286b311fa051c23b88f7041226542a681a3008200bc2fd809d044e1374493807101320b82044c63911e101a647c88f7066a01a41ab8556804b23f40a384770412265444d8455033a027401280e90c0e17ec37d864b051101a605488f880bb23e4054801900d223ac2e6887b0e5623e402e865306d61d2c49d827b11ea0ce418f4069803223ac02e865306d623e43a5859704b223f403488af067e070447a406991f2006412c88f711fa23ac02e865306d61d2c32c832280bb23ac00c88d511f20174071874b0c7223c441b809280bb004400c825911fa017423b814711d621842e688410d0223e431c806906d621cc3ee8431106e18fc3b8846d026e0e9c1d684dd04220b940ec40698e9610c202ec63911e1012e47a8c3100b9006647c8019091e0962014c0e90ab1006612c801111f204040548209021e026c00c802906fe0224231808500d223f405e83690dc621ec1ce401991f200641ab831c8033026c087810111f2042410480a9002209fc00c80fd0dc6012c2d0808500d202f443d839c817b0d843e186d3017a03da00cc8f9021e23f41418029083604040a38477020a18e400c409b821223e4087810111ea09b413b810711fa026c025817e821f0964475810f10d604243608597115e04443298379101504460878109002204440ab811e82230444080411f91d6165c34084d90ee1044621888fc821f236c47a410991f218bc47b410782d20962081c7950a460e4c1eb41018c7223c207fc505190223d43608c311a0230ec1a581fb0cce1a8412940fd838603fa07cc419048503b604e830a817700043b8407f91e2051c2f4401991e2082423b814702c6106c37d860700fe02140ac80190f75012e0e38130805f23c423b81470c0e1e24060802f0bf6012c05d40e591ea0cc41184087965622b401c8b8f172204ac497866d0e6500fe211803f1242197c108808681b711cc107405191fa108c1ac8247049a051c1b1844700a20c5c4a940d78bc20c4c31940d591f20a0c1e640d18b961fba063c209011602a41ab810301ed02561e78814810308240404089804e0afa041c6d70e92098a005c00b0b5a2d8c12d403b8116040401d80a906ae03f2031cc3111ea311c277889680bf1af455184c70e61017661d834a80a723fc32b88a4809b23e40548322808b125c5bd40118c820042021c8af1056185c087401191f2004447f848f00860dfc23a8902808723e41ab801111fe123c41b86390cd617f40a088f1070e0de44a48043011611e43e6853103be10a405b88c30212095c168810d00bd010e47c848f04fe0b9c23840238d7e12ba00fc963007100660f18463025e04b2008c0110032190447f804311f20d4c022864111fe0064008801f008623e41a985cd0d0221f431c88f10046013434c8491075a18f43b180b10fc61c9c3ec404d863a0f62022c8fd0c72108c12888f10c4a0be40f7865309220daa021c0190c8223fc02288e9003e00442e680190c8223fc43e88f906a618e4478802308f2010c41b853b075620d43d088cd119207f4276863104f620f40ca8597064e109c4088345029e0b72022c8fd0c72094423a88f110c623e200fc0110b9a006432088ff003e23f412880450c7223c4299865310c223e41a9862503de124420f40458c8223fc00f88fd08ea00641288423028618e44788533028e0e041dd804511d20064223838e808b23d447c835309261aec138897f08d2031c044880d008a0f4c04a819f05760344101401f8032007c49d829311e900b631f8890803f007c00886810032190447f88e911f20d4c31c80230a7600b4248893b11ea09c43cd832711ee0c4435888610fa622bc1ea8837114900b600880e2804722fc133401f8c7223c2008c01900ba004432088ff08f223ac00f88fd0a66050c1288381010623e200fc011127623d414980188023017400c8011111223f2008c8e90c8223fc00888f70032007c01185d9008621f4248863d0c7e1e6c3e988f50969008e5d28b1705462a3415586b30dda) (q (ReplayFast.packedGroup 6 0x45e2f18701109504462c889a2821f0bec377410985f61722083c0b3016a17ea082c8fd105a167a080c13d0201040e47a86ff072104060db819e81db08645b68a8d11d22e0c43f8287025603b2055c0ab00d103fe215851a814723b421d80a304c903f62cd81f281f31be409040f7804204a410040f191e211e447c821110c6022c2f2809f00f214c2077c15b191502b6688843d0159001e623800704c103b626284cc81d70ed441140e989fe00fa06cc357097d035e2418174814f2344053408d91ae346404640d1842e034204dc09b055503461f58095018f346417640c399e21bca04ac063012903063468881018102f647e814708ee126c0828512814f24cc25d84ef014d02b668088fd1a22344c6868d0f0dea340c1ef8206813b03c43aa866881371ab44ab409980be0a7204ac05f055102360328d11011a0aa2047c2830cae23ea046c2ed00bd01ee67a807a810f311c2dd892b0ad902063f485ec80f71fa468340719942173a037cca1196901a62ae85ac80cb34e426940639a72083202fcd3907d100be01788fc80bb194c2534015802a0f92029c96d00a5016e2e088f880b3016447c405584e2101a01fc53f01a100ee08b88e8806b09bc30940338e0a047200cc2ab099100263e088cd0d36002200bc0330032005c49d88f504b223e431c806e806718e4478402990fa176442840258fa6215c43a8944802f004400b840b004a1c143b840258022005c20580250bc61dc2012c01900ba005c019803b04b223e447e8477028e00942488209006a23d40908639005220dc17740358022102c31f8221015e12cc0aa8118804b009400888f9006602a401a805b11e9009601288f5033223e2012c011003200cc47c825900fa0cd401d806502320174012811b0931009648289370d1a009201dc63911e100d613d863500f900ce0088017115e23f402e801904b223e40198281084600d447a885f00be051c04c8607007618fc0348063092200fc05780550299018e00c801104b2005c47e8033084600d447a805f11f2017401d863f00d2051c23b8071119e1f6c3af803f11ba18cc031822106e61b8202ac5e10bc60c4c47e84770bc608844d2884301ae0154370807b0bf501c612c801711fa00cc211803511ea017c47c805d0c7e01a414080990c0e11dc3d0806300ba096447e805f11f200cc14080990c0e19643e340698e02224424c858f00d1018e008803511ea005c47c825900ba00cc02f832d02060a0404c86070d82217c47e8423115e01c40de86a300c6194c24d829b03a61d42038c6a90065018e0c581ca8077026414088fd0076186202fc63911e100fe00880170c7e017447c828104b2026430388fd028e11dc45780ad01621964331898f062e0c5401f886503fe073c3cb813901b2162c0f4805f0d86178c110849906261ae4265883f1015017e10885da80ab088435c85e3093223f4319846b133900ee054803a806b0a4c019c01900aa18fc12c805d006a18e4031801700220064205803504b2017447c805f0c7e18e411080330e0a1dc2019c1210065018e47a86f9015e20dc075405584b223e402f806300e2004400b805511ea23e420580810bc2178c11083130a3a0cec174408180aa23d401a801904b223e402f86f910be23f4460884b06b6194c24d82e9067a031a038c48d091602a447e847706ae19f4063893d088a0f0c303406391f2004400c825900c6005c01a805511ea017c20580710c760882038c48d09161be442f88fd1182212c32980c70935018e008801700aa23d447c840b00c617842f182210626147419d82e880c7015447a80350032096447c805f0df2217c47e88c105d2212c1ad833d0ca6031c24d405591f20ce402a827b0429015601a80110032096402e88f900be18e400b840b024200cc2f18770806723f423b81470152082419c803300aa00a601588fd00fe17ec19c82090152051c23b88c112a206740828927091207a40af808f05d600a202dc8f9067209ec1674055809e016c02a405f8c7223c201ac017002223e43a5803500be23d437c80630e3e22bc03882e880c7017c01a88f90c721d2c15f88cf134e2a3c03140718f0a05c2034c6c110be22bc47e8931012a1cf2031c8f509de311c618825900ba23e45d28b2b00160ec42dd848303662ccc4aa85630f0e256c454893316f632ec03188f1041202a447e81470d1a01a447e88f108ee1a3407580ed033901a60ce80ef0745018e5b1805d0366120c599895516da2e0c6188c471152006447a86f900221f0c00b863f11f22e9469c85051a320e7436686db0daa10643f68b1710fe0a9461d88d3069613a400e86df0b9232343178ca31902023202fc8f9067223f431c88f104b202a4038403584b223e431c88f111fa051c23b874b119e269c054805f11ea00d4440878106ae1f4449e860f03361baa01ac05f11ea2a3c24186390022006412c805d11f223c45d281b3006a255432685630f0e256c618856d0df2217c05488fd08ee32ec4678d390e96005c68c8b2b098e0d54174833501fe33c41ab8081127a17944b583730785017e12c88f90c7223c447e80a9067201c2028c3ef0b9100ee1c18050802f23e405480690ca6005c299863911e1005e641809d0c7223c45d2806916c6017c04d87df0fba151418a8b2b04b623d407c81810f0e256c031800b1862) (ReplayFast.packedGroup 6 0x20dc1ae82ef020206ea052c8ed11d20394475868911ee21842c980a506ce23bc29280c30ee21d74076c6b90e3103ae47c829b020e0e8a072c8f9019a23f407288ef000609c41f680b3016a17ec33540e591f223c447e8447019a123c24888f711de04842058705122d03762ec86910cfe0eb206cc0d911f1036e236803e800f311c01c85af000d032634580c881a309c406840d3851e152a061c8eb0d16030a068c94701ca0372037c6cb00de32a46558309193a1e9c3928481191608d445d40899a1a343c37a8088819b23bc44388fe8193187c26d84e2814f311c05340c38ba21352001c837000502fe416887b0fa61c8202bc8ed1656015a057c35304960bc2049c9670bde024c04ac06505da02544a0809881273444689808381d6030a02bc1b30dcd000e4778003133e23fa024cb7b151a2c5c1558b6d170623c4475887f000a03b415a812508b50106474851f0afa0dba010c82909560084094820106a900b624182ab0ac60064278895b095620a407b8234803b00645c14003803a23cc001849111de233c4528056803b23d44778041003a23cc00184910092020c016404991ea23bc00e88f30006124401688f511de00742ca80030ca601241bf88fd105a20ec41a847d020a11e447840838ca61174329837f134e12da016c1270246233c15384870a1e23f43e3802c8093194c47688f511de007447980030922233c42f893b11fa13e44bc86b70c721dc447881f5028e0bd408e404191de23cc001804911de23cc00888ed003a165400188f50ca601041bf88fd105a167441d871308110126248866a8083020c016c63911e1007647c88ef000623cc020801d06f21244335401d800623cc46780af00061244049802d017e02bc0208003092223d447488ef06da034447e86a711e603341c483870a620ff42d484110092007406483570809007611788fd003a1bdc3b840d1800612440578093015e23d44778003092223cc020802d11d20db405f88ed07120e1c29880d1004e23f437185a9108a0e72068c3fd0081033605780410006124401680930006124447a88e911de01f41ff8389000602c424885a109ce113c16d8820817f02bc001849101260104001849104fe0e241c38470805b0efc068802d000602bc23c804109220c8400680b7070e218c20a83570a6202fc12a82570602033416882d511ce17da066c557021a03341a440d191e6000c05780410922233c1b6402d91d223d447788f3002223b405784790082000c248827f028a1c6c06888fd005a232c44c8895118e034c3e78862805b23bc4798003008202bc13f8479106a0c84329812d09221c6c01688f481a7060c47440d18922233c1b640af91e22234477404b8d0a2c5a020c04b11e6000c46784910082194c3e986a4808323d4477800311e6012c474838f134e233c248893b126e12dc47e868d11da051c104819d0082047431c807e815b217c474868303da18f444885190c5a05aa041c9a7119e1244008809311da194c25b40578c7223c2025c8f311de18e4478402d91d21a0c47b85250f5a13d429783d7103205f2001c00311e61904477400391f223cc47a8003091e00b407c40458d0614fc2f1811903420eb2016c8f5000623b4479848f127623f41cf867c803b08bc00e87d70ee1007644186e306be0e2c30b81f30ace1dec0414003800623cc1cf87bf11e1000e47988ef0006229431c88f0800723a4479802d11ea1be468c805711de13bc6238c31151a120c678807d01f224ec42f838f05f623b459588fd1a0206cc04d875b08ea158c3298b6300d2025c2f9811716da16d458b85bb054a32ec0c9828b115224cc5d283331876012c00e8109104a000c47a87ad0d46047a001cc831916043c06888311a1a343c05683dd1072164400186df09d20114469405791de23cc00888f511da03e424783eb00ae23f204bcb630c41015e2ec8398805b23bc44388f5005a23bc47984d711d21a0c3d6805711f223d447780d311e600b426b8097015e036c0d3877081b723bc47a802d11d2034c47984d7012e02bc3d6852511fa11dc1b9844d090e117c06d88f511de00b447984d70eba1dc206dc4510d6a1dc202bc8eb09c210d447a88eb09c2015c433810303cd02be00884790cc223b42ec888911fa18fc07f409791f2025c47e88f5005a23bc47984d711d21a0c06980db0f7e046a04bc8e911ea23bc06988f3025e11dc01686c109ae1a0c3d68525012e047c24780af088d04be08d848f06d9047e341852502a2192445881d481b723d436088af11d21eb4292885f034e025c3e985ff09e61d8429040d391de24b4478402d91f223cc477888711ea23bc06d811f01a6123c1b6802d11f904b613f848f082a0b9c006844f05a217da016c63d0bb2217c43e87d3005a215206dc8ef01b6190447940db81a6047c47b88ef11ea23cc476820911d21a0c0b683c5091e09fc20e838f01b609742388459070e114a08fc8f111de18e447940d381a623ca08ec5fb0f8d046e00888ed10be18e408d871111e1034e47488f511de0e3c08e40af8bb2034c3418771022614fc08c8701015e182414c40bb817614c208ec11d127623d208ec11d11ea23f407c8446823b23bc31c88f081a3043c41888fd1a0222f42f5845f19e20342056c79d12ce17bc032829d00be0bb468880ad01d633c208dc7d30051)))) (q (q (ReplayFast.packedGroup 6 0x1a438286e311da13fc39d87bd0226045447985d911ee020c01288c9013e167441783a103ae02fa04fcc81002223dc2828b2900162a3424180d70dda2e944ad808700d21c1447488ed11e603a447584d718662c5c1528c47115200840288cbb19e220942ec802f0e1622bc2bd87d303f22a8c0028707000621ec49c853f02960c642bf80330dc62dec47886410a4a23e434180c906ce1a3c38c809304721fe44018325051a15a416388e3003e1bbc418807119fe04fc40787b881332dec48380f7003d025e4798641106e229204ac8e9081618f43cc407991e617640178941109a18f431f87e3065501a64798011009f23dc20587708093102c45881e6804723dc4578022805b23c437187210ace05241a88088803723c40278026803323dc01788e9013222bc2d9401191e6006c479801111da1764017887d018200644a089508033000c47c801904e203045d28cbb11e6004447685d9005e21f454680d71652325c474868309061acc3cd806f12220fb44788b7b0dda193447b8c81037a076c23c80cd12b6149440c88cd1192222417387b308e202d467f860f0c0e027c329837d012a07f407380df19e202b405188eb162e2a8c55b8c33000a15b4016401b8c8223fa00cc0c111e6004447685d9005e21f400c894112a1006600c82fb11e6004447680c1133e311c5d288f919762a3424180d70ac601a42ec802f10fa2ca464b80030d66025c4788b7b12b611e40438b6306ae1f3404589a100b6036413c83250efe25ac30780d30942243c0fe8079070633c455182d7186623ac58b804901be33fc64188a9156e006a00cc8f3002223b406085d9005e21f400c894112a100664cf86b311e2006441b88a4803323cc008802f11da21f42ec86b311e211e4045800311f20d5c1a780d315460304431899f197633c44a1843d0e5630cc0728ba511e600444768b29192e00bc06f8ab70cd602f400c40e59206027e478808b013e01e43bf40d391da00bc1e588370d9103360178929106e13b2063c8e911ee149431e879902a60392060c8f30e061c143b840bd875e33fa003cb7b11e2000c546800711d100764038857123100165948a8d054a035c47683550db22ca454682a501ae23b45bd88e9000a0d5405e801c81730dec11240998fa6010a00fc003151a026400f89068133311c077406f80de23e2041c7d3065611b432a80fa80e333c421e808280df09c43d2402d8ad6006a00cca8d09062c5c155856300d200644ad8087188e23ac64088a900de00b441880710596020a037cb17151a120c15585630032256c62388a911d6320401688f700de000a00dc975005a2094365883111ae17bc03282a900be029c060801b0de600e43ce84df01723272009c553120e02340878012811b0bec02840838bd60232009c8251062004a031c8310222259c2f78065053a017c05380830181004e46b808100c6029c04c400f801e004c25e409b8906026c06b40c19a26031a031cd1100c5029e68880c680cb3464032407187de01c200cc01909e1029623788e8812b1a540784093838a034a022c04511e5022608e88fe802b003c00a4087855e021a02ac8f906b21872017c8ef005e19044794007800e15e409584fa807f23e43b989a0805f23e404488f1005e015406688fd007e000a044c6b311dd013e03f811c807f18dc06c8279064a02cc08e402f91f203342478491005e220447788f30bb225443818705122d00be47c88ed019a23a401788ef091e23cc2e6849110e60dac3ee87990c7e1dc4361846d034200fa017c8f911d6024c2ef8ba5151a120c4768b2b0136158c0d98b17054a10bc278895b01da0d5406688ef10d216dc47e88f1088e029c6238147041211dc03f8b7b00aa23cc6808003091e0cc40158d190bf62d8c02b8cbb005e23b42f1801108161912017cc8305be042404480950d1a0304493802f087e013c1e8409591e618fc062409391f223b447580ed019a23bc47e807f11e6000c247802b0bf623f44788147041211dc248876d106e18fc22482ef08da0292044cc83174a23cc6198c3b07ee322c08788310596024c08880890bd6025468888d719e2117c11b840f0a5a03d607a8325007903b6477863911e5039647b88af0c4d032607e88f680ab23bc02a863911e502f647184fa80ab23cc47788f9019a23c402a80bd09220044476848f02421c0c3828916817b033447e8003017a071c47c8651043502f647c80cd11fa11dc0018863049e02f41c1821a817b23f40ed875a80ab20dc02a40a592a2230426180bc80ab015433e88fc80ab20dc064805511de23a447b840b014a23b444085d90a4a1a0c06688fd11e211dc001863d0c7e191423680330afe13fc09088cd119219d421b818502920d9c3dc809d01ca0e041c1821a81cb23dc45788f105361c643f984ac8193029447e88f1019a23bc1bf84771205029606688f711da23bc47c848f0922102c09087050c89015647c88e901ca23ac06688fd11e2000c05284230412011c02a847f11de03fc47e88e9019a0394001827106b223c405288eb0846011c23f810111de23dc29288eb0d1223c443080c3106e032448f83670ee203ac076410181ca23ac05288f111fa108c023847f00060154066820911d223bc07f80cd11d218fc475886101860d7424c8601044503fe4788147033e23ac23b88610b2e) (ReplayFast.packedGroup 6 0x6c479802d0bb200144788025088e33fc003800300b2011c0708031174a2a3424188f30bb217340c086ed12b600644a08869000a06cc5958b17054a0d542db800311f20b0c01780110c821f4c21e8cf116f623c40038cbb10f624dc0148c3301a2320c2b5801309be13a45b18056803700d443d801a806b23e4001804700ee00e422280348077038c4754031858200c43744039808e09c44788331011611e42888077015e08ac14a402d805e23cc00c89410fa60082014c5e30bc218fc258402190f60082012c005005e23cc4748011003225043e9800711f2000c43d802b004217842f188bf002a009c04181e300021dc200ac8f1011601fc2fd80150df5008e2058770804325bc42440198032001c3cd8002803700bc3e988e911e61a0c00186d10a2e1c341db88b30189006600188f111f2001c4d0832504f209ec01780110dc621ec00288e911e6190400d873b06c2006445f803e801300bc0fc863f0091001600388f311da0014475802f10fa23e400187d30446209c2e2400591e623b42ec8003000e001402a89410c7e18f401787d30655001647988ed005e21f447480050a7e14f4215807c800b004401786e311da000c00388f311f2002c4d0827b0e3e2a8c0048c8311e20c940ed8a8d090600cc06b86ed174a256c0438c470bb221f45948cbb0fa607b4395870b18662c5c4548005054a0084383808d0132043c4188347004614b43ff87fd0acd008e00188f9134209e402d802f00e233fc1e083830435002e47985d9005e21f44a080790e0a2542004c8e90a4a23b40ed88f3002200bc00486e30bb221f447888f9000e1a0c00189a100b609ec13c832512a224e4464802309fe170c1c2837106c21ef41a780b30a6202243e988af004a1c2c014802f04221a440eb800b005900a62c2802908fa22d445b8061092a01b431581788053159c1f387fb032212b2011c003134209ec017825f0ee1001e4798639000d006647c80b3069d002e01788e9088225a41f3400791e6002c2f180071282044c08a802f10f61bf2003c8f30006001c4788641003223e413880b911c1006602588f9000e0d6447988f70016135c474853f000609c447880110a4a1a0c45780c30046082402380191386029422a889d09a206f411c86bf0a5e03cc01c802f0fa623a42928003024e08140148042807323c447988e90d0607cc02083028033001c011804711e2082400588e9018623dc02588f906b223cc26b853f000609c400880190d1e01ba00cc8f7115e23a42928683000614bc40c81bf0d8e03cc00c820500530c1c209810a804723dc001800700461a3c0374023974a2a3424180d70dda256c01788ed10fa23dc47988e9001614fc0258aa3018600a459488af0fa633c447c800706b2135c61985e303ea000c13882c316f623c400886410a0a14946408cbb0d0600ec10e8819162e053c09a80051272212401284ab11920144412804f1386008c44e823902160af44af82010072137c48386ef106201c467f80eb0982181a027c8ed11ee06fc2a382a1105d012e47988f10096190441b88a48097004447988f9000e23a4005853f000609c447b804b0d1e1152025c8f70096270c47b88af005e1f4c16288e90a4a1a0c29788190cee028401184850aea010c30b818f04261252025c02f0fa60b1447488f70a4a1a0c29788190cee0284230857500861e4c24a403396c602aa014ca8d0906035c376895b0c9a16dc2b68005009630ca005c8f3116223e400588f7000e0d64001827100220c4c014803311d223b447b88af000623e400382710a4a000435c8503117e252a019c1e70c7e23ca014c8f3128200bc3e98011000623a42ec89290052215c42e8033016209a4063403391ee14943418917075a1ae41508718801723cc45888f700220c4c00588e911ee22bc00180070a4a23e435c850300dd002e0f3863f11e5001e479802f10f6013c2f18705000e25044a8400791e623c43208007106e2292003c02f0022013c0fc8aa311e623dc26b8c330e0a178c0198b2b00162a34241809b0dda2e944ad808700d221ec6238b7b11e219042828c811976000c4748cf1087a030c39581b3162e0a941aa82df0e0e014400f88250dde20c404080650552017c5b180a700f61e742c88579118a001a041c8f108f21b8c43d81f7039210ac236855b0f161cea03ec67b0cf218f4186404f91e6004447b840b0ee100ce01780110dc621ec019804f0e0a13fc3c1873a809f23dc00880330eba1dc4479403391f201a4049801111e600bc00485d90dc621ec47b88e90d06000c3e9863d012a013c0898705006615fc27f80c30106213c01283f90e76145446482290f7a01f43c982a10b3a0eca049c01111e600bc00485d90dc621ec47b88e90a4a1a0c00187d3115e18f404a804f02261c14019857f09fe030c041884f0e76145449c88c90f7a01f42ca818f095901f647488f7115e15ec03e88f1005e1b8c292800301920d9c3478719012608e43fc8803064a0a342b482c7027612b404e87b880d300bc00886e310f623c447988f711d2149434188ed0bb20024034853f0e0a00cc2bf84ff02961cec3de8097128203741d4883703a222ac3c1808b08f21e343be81b90a8e205c2d1854f10de160425681890a6d025e034870511da0044017887b0dc613fc39d878311e2025c008802f10f6)) (q (ReplayFast.packedGroup 5 0x23b400388ee800323cc2ec8001127623d447c8339042a000447c83390fa60b8c4c882e880130024005889300ea23ca005c009000a001c476899111e603e2004c0090ca6005a004c8f3000a002400388ed0bb212da004c01d11f2000c05485e5050a09ec06a8005003623dc33388f3000e23b4004800f11061b8c1af800d024e24042ce805d0015003e00e88fd06fe005a006c00711da09ec00288830dc60d7c47c801b11ee0d9c006801900e60052006c8f30c7223c2004c01d003623cc004863911e1002647c80030152179414280d506ae001447b866705d2002423c800d0cae00643e6800b0b420044007813300d601cc06780cb0ca60fec1f886c1002a23f40098090803b2584479401b803601d4479401b91e6001400388ed003600744c880f8803b23e4001833505d1006e47c848f009a000a00cc00d011e000a00bc66b11e500561eb8004802700dc002c00500050026004805280230024135400d80120032007c009016d002e232800991de190447940078006005c4794005800a23cc00b88ed11ea001c4c8800904f60482004c8f511f20ce4033400791f20ce4174400591ea23e419c82b0800723bc47980030c8223fa001c8f311de000c00088f9091e09dc002838707122572002c8f90002123c335400191de23cc000864111fd0006359800111e623a429e802f0a7e10ac43d807c8003001400c88f3000223ac2e688e912821b0c0d088f311d218fc31e85cd01b6004a000c00111e6006400288f111f2001c001833111d2073c004827100b2252c00580450175002e001800f046e09c4198840f053e0a5a004c8f9000e23c400280190002006c47985e3041200bc43d81cf002223a434180030fa6190449d8021004e002413d831b064a1dcc1b88945010a139c3e087bd10ba200417f807300390026479801111f2001c00280010032002c478801b0bc600bc4a086411276008467f801f005e23a4341864110f6000c207823706621f0c00488370a5a009c3ab8014803f2a8c6238a8d1656026c5d281b30b9a2c5c152835518661c1c24186ed12b600cc0438003081e2dec65d801f11e6178c008840b0ee1007e641803d05be023400f88c5021e20c45b183470af2018a010c003081e117c11b88f10a5a0dcc01180f4803700bc479894100421f4a00ac343007a08142c68484802723cc4a0802f00421f8c426400191f200644798941000a001c00888e9005e000c009853f0a7a02c402c80e311d600ac00d85e10442000445f801503c6009c041401b800e23cc0098003005e00644a088f90fa60cc41718758802700bc4798019128200ec01788f3003225040028007004a) (q (ReplayFast.packedGroup 1 0xc149800b11e623d400088fd11de001c00288ed1322269c4408781002d002600488ee8017123c00188ef0e2e0022002c007000a03e447640018002) (ReplayFast.packedGroup 0 0x11e623bc03a88f90012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x82004008000000800000000000000000000008400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x82004008000000800000000000000000000008400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x82004008000000800000000000000000000008400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 179, 207, 218, 229, 235] 0x82004008000000800000000000000000000008400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
