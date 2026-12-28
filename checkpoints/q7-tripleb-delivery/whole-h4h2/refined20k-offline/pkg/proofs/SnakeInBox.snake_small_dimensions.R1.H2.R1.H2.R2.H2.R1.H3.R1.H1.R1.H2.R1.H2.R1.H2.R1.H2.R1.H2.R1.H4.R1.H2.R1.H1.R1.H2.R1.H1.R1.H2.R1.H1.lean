import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d84f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1171a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3945686d)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43685d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b45588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b435865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1da3ac728e3)) (leaf 0x16a2cc51833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842e851) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1181d3)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x13e26c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d432845) (leaf 0x124818))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba344668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5602c)) (.fork (leaf 0x16629c51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e2444788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c72869)) (.fork (leaf 0x16625449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1121d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b23544c859)) (.fork (leaf 0x14622c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca1b432863) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e43b875) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744680d) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11a804)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e2644b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1111c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1722dc5a8b3)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12589a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1b23542c855)) (.fork (leaf 0x1622bc5388f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x72064)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239c53867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbcd722e2)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc29833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x134838))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc35863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x110197) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15a2744888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb1d5c2b6)) (leaf 0x17a2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21e434865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x6604c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16626c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xda1341680d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219c32829) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xea1a432825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021e43a859) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20230440841)) (.fork (leaf 0x1622b45288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10d1cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x14e29451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e18d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe619431823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1422741081d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1962ac45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10f19b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10616f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d452825) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de39c638a7)) (.fork (leaf 0x11318f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233464851)) (.fork (leaf 0x1021c436851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12681c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b45588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842c851) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba354698c5)) (.fork (leaf 0xea1cc32855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456891) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5a034)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23746a89d)) (.fork (leaf 0x14624c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56891) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca19431825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021e43b839) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec5588b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4d62234)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1762cc5589b)) (.fork (leaf 0xd619431823) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63b4758cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d639c728e3)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1da394668c5)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd219c32863)) (.fork (leaf 0x15e2ac5382f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x79072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x11018f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xee1cc31833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x105163) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d638c5586b)) (.fork (leaf 0x117197) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43282d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1422744c821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xce19431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ea35469855)) (.fork (leaf 0x102175) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d21a432829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846f8d9)) (.fork (leaf 0x19623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac578ab)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3585b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da3346288d)) (.fork (leaf 0xde19c2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13a844))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842f851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c64869)) (.fork (leaf 0x1a62cc49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x10f1d3)) (.fork (leaf 0xf21d439865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1111a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1be2844f88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15224444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1d436865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1722844c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e434859) (leaf 0x132834))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1942a845)) (.fork (leaf 0x1622b45282d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1181cb)) (.fork (leaf 0xe21bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x87)) (.fork (leaf 0x16629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11718d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6d66234)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec5589b)) (.fork (leaf 0xd619c31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1b235c6a8d3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d88d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43a86d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x15e29c4782f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x10c15d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c437831) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1c61cc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac738e3)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842e821) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10e1f5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fa3746689d)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b454831) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1d432825) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5702e)) (.fork (leaf 0x1662ac51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431845) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722644b889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43b869) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d63346588b)) (.fork (leaf 0x1da1b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4561234)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1181c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ba354668c5)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc34867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20238440861)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3344684d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x73066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x10d18f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbd5732e4)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xf61dc39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3783f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d638c6586b)) (.fork (leaf 0x114197) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8)) (leaf 0x1ea2f45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe619c32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023846f8dd)) (.fork (leaf 0x15623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1622bc568ab)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3a473867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45a839)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a626c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1101a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0x13224444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c457891) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43a839) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xba15426845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x10f1cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7)) (.fork (leaf 0x15629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6565234)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1da3ac668cb)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10c16f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2402803004003004)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c53867)) (.fork (leaf 0x12223c46889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10215d) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466891)) (.fork (leaf 0xee1d439863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x19631c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3282d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb155b2b4)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f62f45d89b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba35469895)) (.fork (leaf 0x1ea1d439865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c456831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xba16c2a853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x5b036)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e27c4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb956b236)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d454839)) (.fork (leaf 0xbe15c2781f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a473869)) (.fork (leaf 0x1a625c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746689d)) (.fork (leaf 0x18624c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1b434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b45582d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1da1b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xe619431843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf616c1d81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x19626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3946a8c5)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x118a2f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b452825) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x11218f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x13625449883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646a859)) (.fork (leaf 0x12622c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219431825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c63897)) (.fork (leaf 0x106a0b) (leaf 0x105603262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822844e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb355f2bc)) (leaf 0x17a2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xce19431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10f1c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128820))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846f8a1)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1f63ac5d8ab)) (leaf 0x360300588ae1582a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x6d05a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c638a7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbc5712e0)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842e859) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239c54869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1111d3)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea19422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2944682d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1c629451883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2444788b) (leaf 0x139842))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae15429843) (leaf 0x15a29416825)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844f89d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639471863)) (.fork (leaf 0x15a2444688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1d239c728e3)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33847) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3946686d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b859)) (.fork (leaf 0x1021f43a85d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437869) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x3e4207dc0f518fe03f40fc80df18b503d607d81ff01a203d20ffc1f918b107f61018ae683f704dc0dd81b483f3314404d8c5283eb1f8457241f38cca199c05141f194da29720efcaf30856126c24541db9e42127479141d9927a2bb20d5c7d915c901f657181ab00fa1e2a0ebcd891b16206c57241d394b22eb453041d18a2a2bd20e6c9bb137a028a0e5c36115dd071e54e8ae4836f2b7c35881b7038b1af405341b9920a242c05341b795be1ac403b86ac836324fc57641af9316264405341ad94da234452c41ab8f0e2b8a0d4c48f1686122a0d2c6d50dae2c020d1c7a90f4a2c020d0c98112fa029a0cfcb410365067646888f6833734ec6a84199928e2bb20a8cae302a22d0c09c40b59ea202d47a94197969e08da0a9c25b02a5065675283b31d4d064e57783d516ce0f4204dc09b15bd064673b8e8c81673b9c0598ee883073dc40c1418f95de0d441e8418b8876143a0c4cb690a2d06163ff8ae6816f02dc7bd4183816e3de20c0c41915d505f6437886910ea054c573417795ce07c457288050ffd05be2038aea82d7199430f415f87a62bba0adcae309ce04e20accf2109363c8a05bcf75016e3dda0abcadf0d5a2e64357415596d60f4a0a9c1e5046905460db8ae2829f0f44577414d8d122e64343414b87aa2bba0a4cae10eca2eac3b1414795de266c4d28aed068e0f4a04bc07b012e029a097c12f15d90516570884f0e862b842e78a750ec9050e16682c7014104ee0a08486827306c457141358a7e143a099c545156e2b9a096c971025904c61ae835f014104be0458943025b25d4053412b8a86143a094c913122a028a092c50f06b20d5c050408b95da24fc045894282470d241a280a082433e5c7d340e381c637aa08fc0e31bd104760718de68237038c6f2411981c6378a058c0b119f9045e0588cfa822b02c467c4113816233da088c0b119e9032e0658cee821f032c676410d819633aa085c0cb19d104260658ce6819f033c6684107819e333a082c0cf1999040e0678cca8203033c66440ff8016330207ec0e118d503ee0708c6881f3038463340f781c2319207ac0cd1891036606c8c3881e7036461b40db81b630aa072c0db1851032660d80e501923032078c0e51811027656d809c81df0fbc57740eb85660c72074cdfd1bfe0ad457540e39bbe00046f040dd835a2b8a068cc41188618bc572409b8c86026c57340cf998a02b466340cb99c63394063c0c70e262b9c0a38af2818f2b8c0a28af28183334c59f8cd4817b33fc680816b02ea2b8439d8ae2816333c40588cf2817732c46578b391909002e0058cab1931002e07480c101c231b406f8c5f01ba313c06c8c3f01a202f406380cb019e02ec0058fa51f462f3a005c00b17b902ee05d8bea819f033c5fa40cb8196300a063c0c7182502f605e8c2281a3034461840c181c2037c06680d901b632046418c7118d6316c62e8c53189630e461580e3019203046058c0d180e2fec0338bf881c7306c60b80e281d3038406f80cd192a325c64280e718fa31ac62e8c4918822c8462140e7990a31bc5978c7081cb03945fb80a917f103960608bfa81c71a8456f40e198c202bc63140df819a037462640cd81be038406680c90182307460f8c17181630346038bfb00ca2fe2070c0db1859037e06c8c3a81bb037406d80d1185d037606c8c3c81b730940018c2681b330cc0558c3481a302f40668c20817b031c05e8c10818f032c0638c008197033c0658bf2819f033c0688fa31f422f32068c00b17b5033e05d8be8819b02f40648c0e817b031c05e8bfe818f032c0638bf08197032c0668fa11f3e2f2a066c00b17b1032e05d8be6819302f40608bfc817b031c05e8bee818f031c0648f9f1f3a2f22064c00b17ad031e05d8be4818302f45f680c1018e3e6c7cc8bc4818f002c5e940c181762f8205ec0bd01823e747cd8bc68183002c5ea40bd97c602ee56d8bde80172b5c5e8400980122e0c00540b980122e0400540b780122dfc00540b580122df400540b380122dcc005400780122d640054005800a2c4400340b1800a2c3c00340af800a2c340034003800a2c2c003400180022c2400140ad80022c1c00140ab80022c1400140a980022c0c00140a795ba2b6457e40a595b62b5c57d40a395b22b7457c40a195ae2b6c57b409995a2002a04bc8cd000d024e465800681232324003408d918e001a045c8c5000d021e3988006810b1cac00340838e52001a040c725000d01f6390800680f7197c00340798cb6001a03bc651000d01d6305800680e7182400340718c0e001a037c605000d01b6301800680d717f400340698bf6001a033c5a9000501962d3800280c7001c2d2800480c3001c2d1800480bf001c2d0800480bb001c2cf800480b3001c2ce800480af000c2cc800080a7000c2cb800080a3000c2ca8000809b000c2c78000809715fc00440498ab20022022c5570011010e20f800880830b0c002403f857e001201ec2bd000900e615d8004806b0adc002403382ae0012018c11d000100be08d800080570294002402981460012013c07b0001009603b8000804701cc000402180c2001200fc05d000900760028023000d006e002801f000d0066002801d000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x7fc6bc42b59ac635e2110cd631afd04460888d50817b02f469642059a2634b2085c0bd1a4d03ce6898d26800f001c15e8e82800f001415d8e70800b00141108e5a800b00141028e44800b0014079810b000e37d2002c0051c5d03ce11580f3057236ea115c207056e3692103c201056a3642100c1ff045635ea0ffc1ff040e35920ffc1110402354a088c109022234f2084c0bd021234a205ec101017a34520fcc57b0a5904862bd83fa8193032416040e58192327c07281f9196d040606481010242328205ac0b503fd080e10181fe85f73c7c79742f99e3a3cba17bcf1f1e590bd678e8f2c85e73bf478742f19dfa3c32175cecb02390ba67508eb885cf3a8c75b42e59cee3a3a171ce511cc90b867288e66822b045471c40e39b5e038a16fcdb101c50b466c38d9a859736146cd42c59b0e3672005c00b1a910b0e0058d468583327c08040c98582032463b42c198e6322a05ccf7f0171045e7be80b8821f3dfc7c140f99efa3e0a06cc0d91a6103c606c8d2e801703640058d3281b703c468b40d9858203e408b810f01b6036466f42c181e2346a15fc0f11a3102e67c080b8816f3dcc05b41ff9ec207fa124cf5d049102d679d80b484073ce405a411f9e6a047a08eced90239046e76b811a81673b5405982031dc102ce0598eec857b39b415dce5704433904102c0051c5504566fd8114822737e4089410d9bee0432074cdf3021500160038205000a37c40748e00800b00147074205840a3872071cdc101c5040e6df810281ef36f407b41199b7203ca003c2b90232001c6db82211b8d001e0038dd48573368415bcd8d056b35dc115cd61040f353c100cd3902233494084c0bd1a21040665a80e4817b07e405e81110212335c6598100817b02f468141f9993a04866398c8681a3301c06840fd980a034205cc12101fa02e47c640fd81fa3e52090c12103f202e47c541f981fa3e4a05ac0b51e9e08047a240b5816a3d6208fc11f1e9a08047a1411f816a3d5a08ec11d04063b9208ec0b31de1046e08d82031dc5046e0598eee822b045408d80e91c11046e0028e16822b08147124113822604540748e06822b001470a4113840a388a086c10d022603a47024113800a384a086c2051c41042e085810d01d2380a086c0051c21042e1028e1e81c7038c08582211b9d042e0038ddc8207047c08182211b99040e0038dda81ef047407b82211b9503de0038dd881e7046c07982211b9103ce0038dd681e303c408a80db19b60432078c0bd1a0d039607281130216040c66c40e5817a3412068c0f703f2034407980e501e2081a0b6c6f915c9049657a853d0249049e0b480fa812b0fa4115407f8156025403f40ad815a05b409e812682d702ac0b5417783ca05da157ccb10d8632ba154c237169208ea153caf50a322d4c28942a58f162b8a150c50f15e90a7e28c8af48537121c57942998ffa2b9a14bc7df15c90a4e3ee8ae4851b1fec573428b8fee2b9a144c3db15dd0a1e1ec8aee850b0f5c5774283815e198a04ec94115d9026e04d809c80030004145428192862bb213fc8ff15d109f647e8ae884f702b4093427987062bb213bc2f915d100b6054802c836706cc571427585ee2ba2139c48915e509c62478af2831b06345704187830e2b82137c0ad0dc9082e1058ae684db0c7c575426b86022ba2134c2ff15d1099e3b28ae084c723dc574426191f62ba212fc7db15c909762888af484b302ac30f42578d6e2b7a004c0090b19041653e81c713ad036e08280db197232bc65886c315bd036e06d8c9883433a940d08ea684ab0b5c16f80a0849f212c316868c849b34d43cb8d368497297c5dd8a56840f081c60c40db81b6328a0ffc1ff1ed509260ff8f6881a3034462241f983f23152120caed1146267449f423f95ca201c3ef42319e8e3d242778af2845b13a426d8afe84572bb41f683f315d2228c4a342299ca60ccc72a42279b12202c6c542239d4a25dc75342219b8a03fc6e1421d9b2e36646c48d8b1afa2d546ba421b8fea2b9a10ccaef07a22cb41ed421785fa2ba210ac141091906d60da8ae284270cf41eb421187ae2d8c1e8420f92e625bc580420d922e04d609a8af484132bbc1ef840107b5041e39f8745014503fe1308ae710e62b7a07dc247046d03d60f781ed0141039e2088adf0c821ab2070cae900da01d447a40df878a25dc57640cf815216ea066c74f0e92028a065cae50fc62e8c3ef40c194da26fc0e940b19ca60cec72a400b8182041c05880cb01b2338406780fb01ea002c06680df01c2330466180e701fe31c4658867b188503fe6248c5d01fe31c46588c530d2a2b7a07fcc6b18b231a463f8c911932329a07ac0f518f203fc05d8c8c81f703fc05d80fb192232a40058cc2820f02f468540c19a3e34740838d0d0182343a083c0d919ba043c08b80f9817a342206cc10701f2036c65480d901f6324a07cccbf01b6328c64c40db81b2323c64680e7019231d206cc0c901ea31ea064c0f90412083406c80db040e0322106c0d1188d08260fc8c56840f2bac1038adf182e179c60a420795c6305c02d8c14800f37440038dd2800b382c0028e0c840b2bac70c8aef05ba386a101cedb03023b72100c2011e7e29fc79e420195d2080479e8a811e7d08065708f3d09ae3cfa0ffcf67038e3d9205ccf8701723e2207ecf8f0012) (ReplayFast.packedGroup 6 0x8521a9c1c70a550b5e16b841c85a7234c1fd4291887e0a420edcf211e46076c1e241e385a62bb203fc1e301a60d4c03f4205857e081210dc21b15cd10864518a6d04c5107e31688a31536252220ec43d0719106e763811a82e305c402a802c8833028c066870b0f6a09ba20bc3030719104e06a80f488230354050426f8dda09ba1fdc5e507f5103e57a857103a105ae311816a87ff10dc21c80a087af2b941eb825e83772b841ff81bb0e8a0732205c1cd03a5101617582f0866f0cdc2028afe82230424088819b0386348202dc05b0bce2b8a1feceaf01670ff476180b288130f9c56f44059ca6101472a43379caa394c19b8aea86730cdc19c8afe880b0ce457544038ae62bba200c16502ce02821ffc6f514de275a1ecc12904b10f5e5d881aa85bb0b74575434b95ce35cc1138d7d1b250d1657085cf07ad0b1e13d834483f707ec571429186960a44163838c843b366410e8d731af90f1624f8afe878309ec784436b8c52029a1b3c4a115e50a7614e88a715d10d0e425862d0d110a6e1d78003014904f609e829a85f729b41d1409184fe01c4048423195d2228c536827f064e024604880a683cf0f140f38ae683bb2bd40f2812a83ab34d469b81d503ba02920e2c6bb038906ee57086f514de099a02dc05b15d5048e5778123069106665718137037606ca04ecaed0332027207ec0fd1e360bec1ec834281b708c46918ae315c2343c0e180db1a5634fa1acc0fd06d50bae1e082ea81670f0405942bf84620afa074c35901d104361ac810c82270d64089411586b20452068c23101b502f606882310179036611880d883ff08c406881fe840308c40688200800b03441188359000a39ba085c0d10462042a115c23101a208aa103c0d10462081c6d141118462034408841098462034408441018462034408040bb8462034405d400784620d640688006840703f410140b581fa02d208fc0fd023d0bce1b382f285e30d9c178411b8782046a08ec3c11d9a04721fec3671df109ee1b38efa827f04fc13d43f390960fca105c14104150fee333874f019d0fde10e8d5d1acd06de56f805d0bc606da1fac819102e029a065cae50f66201c06543f390d21d3442242d3813a2ecc14042cf859e0b4c050421395de0fa410943ef82ca03ea108c21115dd0f9e65886c3195d0f6e637866b18e103265768e7d032a03221eccf2b1e263c5a1ebc85504cd0f5679083af1e450f4e06882310212066c088824d1a450f46571825b028206d21e7ce3f15d6398473183cd8452391c1e5ce271c610f1e72e8e5f0452389c15d43bf816e09240c183be84370a2c5d8821a878b1ee457243bd95de0a2419782d506310b0e2518af282ab0fb40aa814a81e329b4530400b84620b0c0788d2107860ef400540f181e2002a1e1c1c31a190d9e779830d1de908c6669816d19a903f61188aea81a30d9c06885d101f90d9e570836701a2174c07e436795d203f402380d086b30d641b38ae887833b441c58ece877f3e1405c43bd81b603621ddc4df097d0ee61268d0e876f2bbc0628348876b2bb431583b3932207621d7ca2b1452029a1d6c6f31132275a1d5c2b3080e0e9a1d2cab7053d00de01b802c86930d2457743a395d2029c184889f012609fa1d0c6bd0b960c8c1cfcb8d0d150cb6573863506590e6e35f86c116010e66574890314ce09fa0cccb8f03310e3e1c78b8d05250e5e572805900be1bcc184808703e90e5627084be872718ec0b5439190aa173c0a6429395ca2014149438f95ca201437981f482932b8453e86f502910a5e571805515c613b40a0817101b9020e12f8083052d0e36156800087170e2c4d283f515d10e2e4d08aec871300ec01643878a3a146a19ac4070431073e19a80a481cb34d40e78d3681933a1474c8eae8177032405d80e4870b34d43d18d3687073c845158f22838734d40e18d3687033a941e18ea686ff357c6b341af9d4a06bc753437d914629b4042437985b60b5405041e183c2078c050436b95e63c4c0ac82f51e323ca41a143679bda229c6f741a983522bca158c625014506a615881a886b70994275800886b337b414e8dee869b2bbc06283ed02be0b4c16780f486930fa40af43459e123c6479440df81be02921a1c203023e02dc12480f90306045a0bbc1e515ce0a645cb8176867f201c053433384ca2bfa198c2db05aa03d2197caef050a2d940af42598c4a0962196c80705190cae3108258810b275c04289de847708d45a3823a85332b9c382880505310ca609a8af2864f2ba45368325914601c6131807104fd0c8e2e586bd0d1d05de0f2817715cd0c8657688a3153606c218fcae90b9e29f413142519336173c31688550d11041645186f5020909161228251047505de3828176863b2bb454d8240863302fc06180a0853b22a414e8aec862b114c230829e862702fc0618302831b2b840c38b3d03190c4654d8ae4819f1714067430d95ea110c579430993be277444f86f3014d02364ee808d13ad0a4e3798292833f2b8c0cf813880630ac4000402f806200bc1504305908a07944328ae683d707ac0f480a08607110421f80a0835306a457943018ce2096217fceb31d6a065474c8e7b1d09001e0038e9a85fb3a0474d42c19d023a5215ece591cdd0aee7168e42823338b472440e9823203a215ccd8f1b450ade6c78da883ff))) (q (ReplayFast.packedGroup 6 0x275a255ce8709560bf2257ce9f09563a12141c637050505ae31e816a843315c40f68331026208620cdc19b0441081e6ae820685e30d1c17840db81b61212244ce5f09110f762b883dc894312846c944ad95c6348c0e18004895710bc73d415582aa2bba247caf515de2bcc57583510a7a0eac2478ae50955123e57484ad0ae20b24203848e895b15c41648351080e084406a835889570a945b883c4895329b445186ed13c105be16e816e894f101c198818e894b2bd41a8845e87370e6c13e44a1844e35d224fc401046d12766428d0f15c22b7c64c83e70221126e57a81e50ae2117a24cc4271e310f7620382c907b9125e1ff8476892b38a45748aeb1c7e08a413c43b387661a22249c0c501f503c618680f089230b7419a8aea891f110421f8411031d12366d5810282df05bc0c7444d9e421134791443988722b8a13bcd3f090909d613a82768917296c5e08a568077035401d43079cba12220aac2c902a909d61838274890303cc0cd447f85ba0b365778351066900ee57482cd00750cd619a8aee85bb0b74577447994ba2ebc53044618156118a1e0c19b1ad10efe0cd82b4825f04bc24443af91461182155c3c11eb60aaa07bcda701ed07fe6428adf19320f9c0ff42ab9e323ca408f83be84d309a4574426b85560002134c26b163209a2115c22b01d10b0679083af1e4509267438e990582092475743db914629b41ed43dd86a20fb406283dc806f2bbc0af814b02620c6c01b407987da29b454d831d012a18942318078860318f41804447914629b454d89d687b71bcc4f04279857609e20f1c7b50f6e028a02dc97503c500b602d802c82570d4409543d3914607621e3c6f507ad0d961b28377090106de69081b715c50ece036868c87271d24385826e86b32bd429e8031064303d415041b7821606da187c38b02950a96316832084af0ddc0af41b783360ee4088412f9c7e2bac7198e47078d01ce04e812e80df18a41d9406b838a06dc2f18b9504ad01a6035868f00d201bc152406b80d601cc1524243815e029a11ec24304a608f2179c7b7072500ee574803b005a0c3c10b4249832a39ea0c1c249030503f623f842701fa0d64223411188f20f6c08842bd88f20f6c1e9427984f20af2172c27905c9064613c8190817b0f6c05e41ff87b611e40ff420187b611e4100410b87b6042a115c3db08f208aa103c3db08f2081a05dc3db0175066e23c819a801711e40058d591ae1001e13c847907b60bcc00340b788fe02da0c1c47f0305122613c8e72890f11e46ab448588f23552241c2791ce911ce2418ae908e609aa241c99b0ba61a22190c99b0641120657a829f16a20972239c38b08e50eee25884af096a12dc2598aeb07762bca19fc805067d001623c827907b638fc00243bf88fe02d41df43af889a02bc1d741b9815e06e215bc2b701ed105620a800888ff2bcc7b6854b1edd11f66c1821c84fb1a345c3869080eb2ba40708075177609f223dc53d15e5058e3a8816315c511e66a581e71a990fde5738d751b020fda23bcaf50a4a0d1c12e446995ea0d442a1845e88cf119c2348ae888cf2bb414480ef08cd117e57a845f054111d61e08f1885730ae407440478ba2011c5704473808e1a22238c1cb029d11be1c5828882130f6c56f8c9907ce0422080c10107b70f6c56f44499ad235f4224446d884a392a235caed1336119a234caed05122674233c62d03b1119641d8d9e88c7234446980a288c329b44ef445f96ee074222ec369074d11663dd87bd0145040608080bb07ce326a143caef05122cdc143413d95e60c0c159813c815b0c0c056445781ee364c6d340338066029222ac0c90165020e11f808281ef0bcc07b40e985e603a2081c2f302050b7e17982de81c70bcc071400585e600121aaca7f06aa2ba2229c0d702bd114612d8234889f147c29181bc80570e9c015839c879f39341e7437f8cd2212c422426f937a09ba048cd97043a089c1bf407980f224d44988090889b0d9c16180a4819f179406743f587ea2b92225cd350f5634da224cd951aba0ad2223ceff1e090a6e161829a86d724dc49a89d68163394c72a80b1039d04be0978aec85370d9c14d412f86d604ba04ecaed12e20272222c17502a5110e72981b91ca910d621a8af2887b107c2578a5e887313b4575443589da04ea1aac4d714de2b82179cdb5083a36ca06cc2f301b20d2469540d981b2350a1a4cd351a6e348c5a68d2084f339ac1aa8e68819f19bc0674041868e0d2201cc86f15bd00d601a803904f100fe020803f04f104ee579853f027507064ec8bb513b906f60e081bd15fd10ce16e815e885f2bbc19e840705e110b60628247032f065c11c442981de2ba2178caef05920bc2041c083014d0b067578eb104463a44160405b80b62b7a1aac35515dd0276450809c85e30f9414442eb95d2226418f42d185a62b7a162c2d1058a36246c58d811aea2d546b9427b85d609ea08ec11d04f5043608e82f081ef03dc08642f381b2351213dc27b05e5109e13d8f0a8227044c71b4425822638d208dcec9023510460698410883f107c57944238cd62b7a20fc4ef15d5107642c8ae4883319d456f4417839a10621fdc013082d0f6602883d887e719a41f9417783ce05da1e2c99b083d06de02c81b6871f0e3c572434d96a60d32180c7bd0c4a0c0210acaf30a7e) (q (ReplayFast.packedGroup 6 0x29145758b6115ca116405f8a9b09521bb413784b1018e077a05fc46306022b7a050c185172e0a6204cc34b01ed000657783130001025601d803715de2bcc0208a6d083e123c066883b10862b9412c813108f2073404080c500ea0c645754081933617141a14037808229b401d841f15e60334570803715ce14fc0f28aef01320314123842d048a0fbc040816701a20b74522843302460c4457583f107c6025412082a5045a0284055846315ca1bb41b5842b070d0266570803715ce03342478af3007601045778adf03ca14fc536841f15ca01d41e28347017e0d1c54d899b05ba2914074852506ee12c418b86f3013103a60f2853f081d02fe05f841d010203540698303054102fe3168a9b1336228c0a685cb025a1bcc0d5808709362752040c081032d02661d0812c810307940b1816514ba03441868134806f01042478af3019a2b84577808101e207bc0f68ae501d2031416e813101322bac312835d017e100401b40f195c202041238aef018a0104536841f15e6033424983ef02c60344572809914ba0c3403540e995ca079c4cd807501e20d1c1a640999536031416e843302620edc312824081032bbc02088a300762bcc247899b15be02040f381ef03da05ac5728131153601d41e2862d01d20e3c1a383e5059e04fc0964081819a123c579803b00822bbc56f899b114629b45728a9b00ea0f141038975026205e457283c512e201d41a3862d153619044cd88a314da108c06a80d307420c0c096833f0de60f5c150831d026a215c09989d501f6020404c828a82f305e41a383e5065e2baa0bcc2630462171437981cd096210ac23b413f862e0e82098c8d311a2105c21c40fd96f2097207dc99b114629b45728a9b00ea0f1431683a1025a1bcc1eb8853041e288c1ed89d5061a11da074cae51536252414980e881e32b9454d83c5071e03a64ba82308083010457780cd15d22bac16482cc80e702ec07940699cc20e4a020caeb15d201040f68aef03de0b3c0f28ae715ca2bcc24780cd15c213b45718adf00e621bc09e80f50802104403483888083010457540d186ba0d7c208849e80d70d4415d404195de2ba457980cd008210fc22080d0808303345778af301d22b7c57984ed15c60104434866915c20334577806b091e2b9454d862d10961ecc259838f00ba020a074cae706a204d2068c2c908220c3a020caf315de01cc06680e91c52343c06880d900163214080820515e613b469080f306aa35b4162849d1ad2360c10e810f15d208a46cf848d084a0b8c57782c900e604f475e8adf07ce326424782231e6203345708e3f1c963984172830f01aa034c208840115ca357411382211b2603dc7188e47060e0ec41738041092a0ae415a82011ae634d409a813f079205e40bd827481d32b9c1a8813480d72ba416482f107ca0b7a020cf5b1d0e3a7c759841b023a03f40598eaf05fa39ec29e834105220c8201dcaeb15e613b406680410076107c571874d08fe122a020cae1019a123c579803b00d62bac20f8aef018a091c074823901fe2b942168ae701f607b4276833115c609240bb804100f200da074c1630496122c18689bd05ba118c57580ab027a1002035caeb15d200ec57783ed15c203341648269061603140a5403b95e6123c066803b15ca2bac20f8aef00ea0d1c53684ed15c604c43a7874901e20d1c16e8463054a03a41a3806b16f211040e8841104ad03c6078840b042e079c0b58ade842f04d4573820715bd04c65778075068e092c245830d137a118c03580e983ce05ac56f406b826a2b9c1038ade80772bcc0668ae115de2b7c0358ae515d613b40988ae3061a10fc220874d01d200ea098c84b0cd213b4571874d10d204241828ae706a204d201dcae9059219a4425862d042e104401d830b026104263d9837e80d701ac0398aea80d72bac7148d0f01a203646428101040a04241aa8d6d093a35a46c1821d1b3e12342128ae51aba088403580f71c620f3c00582c5021e393417082e515de2bcc2478f31019a2ba411482231c7e391c18383b105ce0c6c7ad8ae90446089c75e84af1d66106c13d80fd01663abc255849505720ad46b981e506a204d218dcae703ca0d4409a406986360bc403442bb8a7a0a8214dce2701dd06c674f8eb281df04642448e3f057503362b88aee80fb3c8414d8f2280e72bcc5748441087e2bbc164857108220c3a034ca9b083e18b407781b111362b8c1248207019a105c0f985e500d201f4039430f95de101c0c7413182620842077cae901de0c3c16fc30b04d104f61ae838c80230044006813c82df05bc577411595de2d4c25340ad83da0044056410f85be0452071c0e3022902de05b810e81f302dc07c42e589060b921d8c4831d150e4e2418e8881b3036424341039b5a040a1aacd4109090cf62a58af2863b125c57a421984322bba182c1e706090c662248aee8083010457740cf8e96033a18bc57908a5023e1d88549067a101c04782b307510bce02683d8854b003c1fd42498f6a0e4a103c62105e501d61528aec80db01b403a40e986aa10f2064c249019100ee0b3803a8187081c07440bf87d20c72000c0bf01862cb418c83790262000418b83bc88930d1c1f4832e85470a8c00042598c7e096210bc473042d0ade6c982b680d71284224405d95be017403544b395360272258ca6d1146) (ReplayFast.packedGroup 6 0x3a44064402b8a7a00aa12bc44315d208a457540b181622baa119c24d0465082e07b820b1a1d06f669081bc84a70904126ce3f1c8d04f616c84e7027908161e083b90409077e2b78431097d04065708a7d03bd011e2e9804681ef040413b8355069203ca01fcd5d15ca115c07b82271aea0efa01ac03f006a09ca0e4c3390391000e05980031d5d092e56f8c9907ce042a123c3bf07860442072c85501c90916572862d1536063a05dcd7d023501ce05d827706aa0d2403941bd837a34ac1aa820b1a1e01ca07dcaed11462a6c07d807484870bec57440bd837a02f2120ce63072508fe73183b08467398c172411382263932103c425040d040e6ca810281ef365407b40d981b235aa111c0d91ad9002e06c800a8223044415a4205822235a2080c1010409034608082be817702ec102407987d201e201ec03d15cd00860108ae2812b2bd404a8aee806300540688af48027004c01842158f76088a09dc13b15e9007e00f8ae0819f2bbc0678af4833b08cc576405385b20852026c0530099015e0ce8ae880a3014402b41098f6e042211cc463081506f605d82be82c310ec0b0418d95ce35cc113818c836b201c0da4187837a061a018c303006100262a3800884672a6c1e941fd83b20e2c14440cd83fa2b9a00bcf211e4628a41b38d351a6e005c06682c115c21e7c0e18ae2845b2bd41a8840e84471d1c1bf422195e60ab421a421d9132028a10bc39f0d1d085616e82c903562ba2075caeb080e03aa107c42115d1082e5718d21049a08020ceca6d113206720d2c38b065d04ee0f58134824b069415a4015802a003c57a843f024900f65718af3042a04ec01e8020840f0b8471f8e4a81e7040407940199b3e006407b42019a5609da0ffcaf5068e103a008caf309da00420a4c14915dd07f64378641043506366c08d9682932bcc57a80d501a60c0c0fe8af315ea0d1c575801d05aa06341b88149050d07f65798b3715ea0354069830301ea00ca0c6caf50a7a0d04153418595ea0d040cb412b81aa034c181404d809a2b9442584590c421bcc12f40cd88960332091c1c5031902b60c28af480672bd429e80ac805304ac57a402195ce05040108123026200a4019418d90960632049c0930391077e0ef8ae08197212c06541f18f660e3a0dfcaf3045e08cc0df806b15dd07a657a853f015906d631481b483c31bd43b741bf95de034c06a8af506062bca0c6c62704f9054653e86f50689007e57181bf031a007c0a840e1852a03820efc5cf04cd075614782a2836b1aec4ba828283432bd41198aef045e12940ea418b8b8a10820c2c53d0315058e0c281b50515035e06280d704a105262038aea826f094442a862d1732058a072cae10b9e0522066c3850486039200cc1e515ca357406640038342000c00c4033806604dc05241d58a7a2bca0e9c33d0159032e57286270195074657782d9061d073e37a8a6f0119073605981951d5d03f657a80fd03a1072657481c904fd011e0238ae882c305841ca41a582020692088c2bd02222b820c4c41d109608da013caed004e0fe203cc07915d900ee01d8ae880af015c0e64109922a0962035c06b15e9016e02d8aec81bf219408440b988222bba056caf503120a8200ec43f0171003600680ac8033037c75240178032005c072401b803a006c07241b795c605741e841b583ce0cf415041a5836e0692019c1b5004200ca0e6cae1020e29d40e640df9d4e0e0406f40dd81ba2b920e6c6e9068907265c3826081bb189c11f4021836a008406e41ab94da074a0d2cd2115c62b84686824d0901065e57a853d06060a9a0c9c41d048e1a22048cd6707ee360c048418f95ca21541e3417b86c611720bcc2dd032505ce211814e804f26742144025804a009c0a7416b880e00ae159802a82cf1bb41584133861a10ac25840e59a6a34dc0ea8ae1049a2b8c072813282cb10440f0845082c7266c2e78686829b0cec0e740e1869e03820a1c253066504fe1928ae8827b05cc2ba84be82670724052413195ce14fc0a081fc82472b9c29f820a80232bcc29e80108237364c08141178b961af4345400180022bcc2768aea81f72ef423540f99cc20b92078c1ff0572089c57240e9845e0452000c00115e5038616a826a815f02c4057844281a32bbc03580e9061d00060008af501a22bbc57581cb15d20b242b8830f01a6035418180e081d3110420840e18a7a0a841ac81ef03da050a068c00115c62b9c0688913122a03a457240d181a2000457a8aef1336072c29e8aeb0756038457240e9882e0b42070c4070a7a29b4451857103962a6c070830d088210fc258841102de084408a832f064e07441bb83b50de60e8a070c4070ae201ac05c81ed0662104423840d195ea2bbc2b8842b0a7a12940f68aeb01720cc42038411031d033e2b8853d094a104c08a40cd9ace0d2a000caf5000102fe23181f081730b5409e40b7816e02e204ac11500d5017657388630f66025202dca9b0c56016a000c3bb0001016602c805c81433abc08d409595ce1c1440280a08103033c56f404199620694657403b8b960384347403781f2045a000caeb019a123c5798041006e025401d841f14da11e41868ae515ce2bbc05f834706ca0cbc09a841903d200040408adf0602073205fc07515c900ee579809515ce14fc020803700762ebc24788d311a2)))) (q (q (ReplayFast.packedGroup 6 0x2c07181830446097c2468207032215c45748ae3007209245768347023603f42928d5d1dfe359c04c8e31048201bc56f80bd0c820b4c0f982b903c6028c02c829b06563af47428405020a0f544b1832c80673a14082402d82a22b82010c57115da034c06a83030065001e574800915da2b940108ae3000e00b4577400795de2bcc004857115da0d1c73e8d9f1c4e321406880210306088c0a580e304be1234103819115ca2b9c1138d7315c61ce46878d211e6203f42928d5d1dfe359c04c8e31048201bc56f8c99017a0f9c15c8e3f1d7a3c4c14d84051d0a0484082841b000d00b639c8ae10e921d445798adf0ae207a4186843f08820304029841111a205e4231814702fa08dc0f981810156188431e819302ae00b402b402195de00240108aed0ae2111406980d515e6015e18181e880432b7c0108af280a32ba42e7839100ae1884083402195d22b945768aef0ae2016c691834715ce03f412c852500a22bb473e80091b3e389c6b98c8501a22b9457382270016038c1f3817515de3264039822304be123410381910ae235746b38099048201bc1a380fd0a4a3bfc718821b05720a6c7428121021a08f42918407002a14f4008835b08223af4197802102090146570805110aa063c2e787450c4208740dd405b95ce19043bc87750eee055c06681490302074c0bc80c080430f7c0ed40179e262bb40908aef068e15c412c8f311cfa389c1c780dd04ae065471f827905fa3af4050801680132ba4572802115d22b94004814480432b8c0478ade8013032c5748aef15ca00245768aef01962bcc3a680da80132b7c579853f09da016c576834701be023c12d815d052e06dc0ff8009016e008206dc53f09da0d1c12d8571037e06dc0ff8009016e0cba065cae515ce042c7138c8501a235741058ae501b206340878ae7044e032c6b98ae903862bb457783471cfa1d0c3a68d0f01b6348c0798d6703360efc01182b7040e38c4120819100de2b7c64c83e70cd208ac2b881bf1d7a0a6c0d28e85074204841ea841b023a0412085c0df15bd0416090841b15e63c4c07e82f50a4a3bfc08240b787be113a047ca6d07e6042c16987bd0471005e1fe849905f2050405b813f023e3ca400181591dfd001e00b8006809f13b41c1844d009e023a057c2fd0399001e7138ae908ea07440a080b7027e047c79480031e423c8c1c18007058602ba090c195036101be0ca82e6804f01bc576402585ba0a2401280430136009c090809e83172ba44cd89bb137a028c231818a81ff2b7c1f38c99190a359c03980fe808f106c173811d05ea06e2016c0470059086e6428c990406091a075caeb09da015416d80ea842b0574164805501aa0e2200dc279003607aa105c0d9029502f664280bc83d7321456f8c9903d5080e642824a81f303e4119822907950496782819901da3c4a088c3bf0772044205ecadf19320f9c09240b59d220294742841b1d3202f423a838303a206bc0a083fd016e3c1405a42018242009a088cc85022107ae1f3800483a30be4789415982b22bca0c1c0d10415031e0638af4801310342b5800881db0b9c1fe84051e0a0be478b8f2b0305031e063857115dd031e57580c715de0b34062835106620aa4076832e836713c41328414820b0b1c01b40f7836603da05acf17027e3cac08f4037815a00dc798811e81630c340824037816a00da00dc01b016106e60a083fd093206e2001cf1315e63ca47958f211e460e0c78b84a3000506ce1e18200830705040d94037827e00da05ec14d1d3210140c181d080e701cc1e180bc83a30bd420d82aa83733ca40d9c037023e04fa0cfc42705ed06662138f1a83073a7c75a414d9d3a0ba2005c00b0595052e00582c482833d6c10140b59eb602d209fcf5b030504e61c58579050900860108af2811f023c575403d807a2bb201ac19f006900be0178af4823315bc08c413184a62bd2009c3570025042e434821481ff042c56f40bd817a09da063caf515de15c457780c5018e2ba41f68aeb0592101c0a540c795de031404a8af501f60c6457540bb810a0e8a047c19904da06e40a6405b95e610fc110403d92ea18ac02d819d122e069201ac1b30272031c07f821a80472b9c6b9822701750086573853f028207ac098803d00420c0c011803480fb023c03e4119837e074204acaeb15e6025409f811915d9025657a8af3037e10ac5778571012906b619e845e824719a402f8122814b3a44052414f95de0fac2af8288827f2bd45778351080e14f415981bf0ae203a4197817b01f9046e4dd81ac82332a6c57a8aef06a214f41d58407037e15c408d832f029e0254574836d05ba0c3453688a3027d029617f8e9d00c7093411f401f803e0292030c06100c6095a064ce270536046411f40b3819202ca0f0c84914fa078209fc085034a0eac09f83b5048502fe31080be805f00bc0064205833600fa091c0610245046e16481bf061d040e08182270235040e1e08d751afa081408142419c6209020a2cae10dea0512070c43701c1094e29e842b053d09060898252840b35741df410195c21bd408041bd95ea14f421d829e821706f46908ae3193232141f3810b0409000e0018f0480d301a41e6824084c710ac77f426188c6083a12fc18d1abe0242065c0cb15c90446088840884b3071c07e420595be326415782048193) (q (ReplayFast.packedGroup 6 0x11a400b8347001a001c201801b061a0ca200dcaeb15e62b940038003002e006c1a3840304b22b7c5748ac515862ebc4258123004206fc0d2402395ca2ba400181450386321406880070806357410580d9068e096477f8ebd158a2b0c5d78e271a4603dc64c820301fe02440cd810f0206081c0c882051c620904037821b080a008c74280ef01860ae46878d891b16075c0f081cf03460fd2011c34700fa0412010cae914da045c1d180a7061228fc0468a21144a1bb405f839a803719a456f4017801a001c201846915d22bb4572800d0006001c2018a9b00520c3400b866915bd003600680070806006c23b842b15e5006e00380031066210c00681a115d22b942018aed1336093c425862d0766006c54a8adf15d22bb44cd8ae50006212c316824f000e2b145618403038a0e6c44e816f0731006e576899b0c5a2b9c3d9801b067e029c03d807705020a340e581ac80372bb44cd862d0116072c22f847a801b00340038ae50806071c54d8aed068e03f4579400d800e100c006830d00d62bca006cae9000e000c4218ae50806005c1a38aeb037e069456f8ae914da212c2018123022e05bc006401790962bb4316899b075e093c0ce83b3012d00365748309014e227c049400980e202ea001caeb00060024577802c8013000c0038a3715de100c572802315e5000e577800315d600345728ae9005e0082001caf31c4e38fc6cf8c8501a2001c2018ae515d6005c6ae80d90066060c048848d08da082c07182071ace348475e834701fa2ba40048eff00063cc420382b300d6005429e8031032a110420882dd06f2069419780ab06ee0da41ba8e7d075201fc0c8808915be32641018ae71ae602641698111044e01a420b8f1305720bac0978d0f1d0a006c09082fd015e106c24c80ec8067001c2018ae515d6005c1a380fd0a3e148c001815d00662b9c574815d15be0b4c57584ed047a29b420382b300d6005429e80eb00621104181841103660b74055823b082e069c44c81c904d9005e5748a6d0806008a001c01715c6348c0ae8007080608f40e18e271c7e367c64280d101ee088c23e848d08da052c071820704062bac003840315ca2ba40048a6d1dfe008c6ae819b007e38c407c8e3f1c8e0d1c07e851f0a46357475e8adf07ce2bac6cf8407056601ac00a853d01d60d6c220841102ca0cdc1978ae71ae60c1c1ef837702f6089c10d806303b639f415c806f1d0a09e42028121015e0bf420d8f05033e0664001403383d204ac0a94003800600da011cae900122bb407d80750c5a266c4518a9b06c2067420382b300d614f401883a7061a0b744c880850461001e0038aea802f2b8c64280d11a4603dc6ae8d66801310ac2b8806a800f2bbc5798ae915ca001c0048017012a03ec1a385710045005e00b8ae115d2001c572813715bd008e0f4843f01fa110405c8377065d005e0048aef06a2150c2b882a1061a005c571805300622bca00bc57102ba054c06980d506062bca006cae915ca2b8409b8ade80130024577856d06a202b4579400b95d2228c54d899b0c5a29b4019818b13ae0214376812d08c6252410785c5025100265778ae90ae20024577801705ba00c4579400995ca001c5738aef0ae22ba45368f311d7a228c54d8d73190a0344113800b133618b47138ae31a4603dc111825f021e0024211800d08462b940038aef0ae22ba407d8347065e0ddc07e8af2801b3a4404a840706a205bc6cf82a9064e083c18f827f091a107433e8ae11a1e081c65881c302ba03cc1e08d5d07ae026464c80f1000a1bcc718829b1d0e06bc08980c90466029474c8ae315e63c4c01582b3009e011a004ce271ae632140688ae515ce089c0058ae31a4603dc111825f021e001c57785711e622ba4451899b04a200cc5708d0f038603cc1e08023040e003404a8d9f013238c40788113019208cc14d803915c60034577800915e500e673d80a51d22053475e841b023a2bbc5798f1300d6098c05a400d95ca2b9c5718ae9000e2bbc2b880fb0212062c5798aef068e03f4292837706f6111c197801d02da003405c4007800e2bba019cae90b9601b410b402f81ca2b82003c00715da00b61a3856d015a2bca010c4070ae22b8c5768ae515c221541a08ae902022b7c02881a508de034c1bc8af30a7a00ba003caef000e2bb45748571080e005c0bc8148802f03040358af2800f2bcc576800715c62bbc004c3410a7a0acc2b88407045a00bc00a817b08220cba003caef002e00845748ae5000e00b400b80090ae22bb40ae845101a6035402b8af280432b8c579857115da2ba40f4843f08820304208816e802f2bbc003800900b62bcc73e80091b3e389c6b98c8501a22b9457382270016038c5748007193200b40ae8adf07ce01cc111825f091a081c0c88571047a2bb41a3811b01fa096400b85250a4635746918eff01fe09241698417007202640f981e30c4238fc0a48e310482016475e832f1c8e08d40c4806f010610141ef826500c2076c1838032802f2bb41a380090ae203f40ae800700422b940c48e7d1b3e389c6b98c8501a22b9c113800b01c6357406c818d091a081c0c880f71ace0264120806f0a4a3bfc7188ae904062b7c1f38c99048e0ae414d8e850242043453680170f6a1edc2318a59061a01aa02dcaf31cfa367c7138d73190a03445728ae7044e) (ReplayFast.packedGroup 5 0x160028003045e045457a4005800600140f28af4800b2b7c5748ae5000a00a457a800315de0cc45a9862d13360c8c211830e800b2ba40018ae50052001457380070c5a079c54d8249052604b456f83c505a604a2003caf315de101c57a853d05660d441ce83a70056000c19881ef16a6045414480d50292026c0218197013e012c1004005800600140f28af4800b2bbc57a8007000a000c19881ed16a62b9457480fb061e038420840059d7a000c57a83311b3e2b8c64280d11a4603dc111825f091a00647138e310226052c0718207046635740f681ef16a6001c5728ae7044e35cc0058f3102ba070c014862d15d2266c0f3840706a20c3c0b98adf1932006c11280d7043e0354208832307ce0ae468783ff01c2001414d80c903aa39ec74380a505fa008457184ed005607ec00f40219e22056454d8293035e011a003caef00062b9457a8ae900423af40018ae50052002c57381e715ea0cc47138ae3190a034469180f7003238c46cf822304be123408982271aba35cc0e182451a1e03cc1df82b901920a6c0a580e3040e08cc3168a9b0526001a010c0fb022a008c579400796a62ba453688a31dfe3cc44cd8e91014a101c1a8841b02e62b7c64c81eb0076001c74381af1d320492005c00b0006079457a400b95c6139c0ae800315ea07bc0f68255005a2bcc577800303ce2b940148ae715ea15bc57181ef03da09540b084c9087618b454d829315d2009407d834700422b7c07a864105ae0dcc0af842305e6002a012cae90052228c5728a9b0c5a266c1a882b30a7a101c0b581bd07560e741b7802703fa08c4012402d898e077a014c00315ea2bb408a814880470cc41a381ed03de03542088303071a101c0c28371050d00865718aef027a130c26484e715be19041a3820902d2035402a817102fe056c01a81430a3e0e9200dcd2315c62b7c1f3821a802f15240fb839c801b0984574400787ce2b9c1138d731d22389c5748c8508aa02cc09b8d0f0959000e57a8aef00062bcc003840300d5000e001842b15e5000e5748ae5003603ec0068003000e100c57783470042008c00b402195d22b9400d80fb15de0d1c0068003000e100c00b8020804703ec579830d15de0d1c379884b080609640e08a6d010e0eb40fa804d0f7611642318080802f09740e38af303d2005a010caef000600843348ade80432bac572800d0de60c3457484471cfa29b40018007158a2b0c571801b01f60d1c02f884b08062bcc12c81c1075a0e5c5118a2708ca1ecc22c804115ce35d42e2802315be265c360821680372b940018094802f07c4573400d95de2bac0068119000500360038403001a))) (q (q (ReplayFast.packedGroup 4 0x31c571824900f1001e5758ae115de0314579800715ea0d4429e800b15da045425280fd01620a82005caef080e0314109400795d62bbc062815515d100160f2813480072bb4315897503b10006577800115ea2bcc2b88ae70a7e07941a882a1002a110420880030422101c5754001800e000c575842f000e2bac0058adf15da0004577800510de001c5758af515e6000c02c8ae504922a6c0da8011013a245c007401195be0004572800515da000c57581b510de016457782c9000e2bd457980a702ee00c2007caed15360b24320886f177a04a405485e501ce084423380d3053a2284181801d014e0cfc09d870502c5000657682450001002e57a800308462bbc164830e80032bbc5798aeb05662bd429e8aed000e0d44203800b0856129418a8131002e000422d827080172bcc57a853d15d60acc1a88407073a05ac1d580030592001c0058441087e1044187400b95d6101c57a835100060b24579853d000e0774035829f03de012404d809f03f2053c1a94005800a2b841228aec800b2b8c576800315de2bac10a815d0592001c57a8af30a7a00441a88407061e00c40d98289029e02e4069821f07c2001421f81a9032e091417682ef008a061a003caf50ae22bba002c00f0025000e5758af5000a000c572802915c22ba412884230229) (ReplayFast.packedGroup 3 0x26573805d0492002c09489150152234c006800900ce019407382190025003e20380e909220acc29e8013001e0e9a00acaf515d62bbc0628318800f000c0638ae310d22b7a001caf315d62bbc57a8351066a0b540678aef15ea2bac062811515d62bd457783dd15d20d442488407000e03140638ae3024e2bcc159853d04b2004c0d58139002a2bbc57a835115d6101c06283dd15d2031c571849115e6004c0d5813904b229b40018af515d62bbc062831880072bb44518002802b0e9c18c800e8007000c0044013861a01aa008ca6d11462a6c002830d02660c0c00486ed08c1003e5768a6d11460ed4004400b95de)) (q (ReplayFast.packedGroup 2 0x2bb40018af51536003c5778aeb018a0cbc1f68ae9002a2bb44518a6d15362bcc0d28007018e2b8c0018af5007a002457780c515d60cbc1f68ae9002a00f45768a9b034a2bd40f2800512262ef41068011033a04cc0548166800b00545768a9b15de2bac062832f07da2ba457a8005061a04cc1be86ed00f1) (ReplayFast.packedGroup 1 0x15ca000457780030ae22bd2001caef15ea0d445778aeb00062bd45798005085603a4035400595e62bbc57580c5065e0fb457481a5002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4086004004000000000002000000000000000008000000810000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4086004004000000000002000000000000000008000000810000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4086004004000000000002000000000000000008000000810000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 59, 87, 157, 206, 218, 229, 230, 235, 242] 0x4086004004000000000002000000000000000008000000810000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
