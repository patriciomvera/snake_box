import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca35462845)) (.fork (leaf 0xc21742d84d) (leaf 0x122894))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f89d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1962ac45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3346584d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744a88d) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x640a813024043084)) (.fork (leaf 0x1161a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de39c638a7)) (.fork (leaf 0x16626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc157b2f4)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d236464889)) (.fork (leaf 0x1ba1742a81d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762744d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a855)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8569236)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c2344668c9)) (.fork (leaf 0xd219431825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc8589310)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1ba1742d81d) (leaf 0x123896))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ea1d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1b435863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c48821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb4561234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3746684d)) (.fork (leaf 0xd619c31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e879) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f636c5d89b)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4d82302)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b43582d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6604c)) (.fork (leaf 0x1c629c51883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbd5732e4)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8a1)) (.fork (leaf 0x11e23445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x121812)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba16c2a81d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b22644a889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2344580d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a23344684d)) (.fork (leaf 0xd619431823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc357f23c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xc217c2d81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0x20238440861)) (.fork (leaf 0x1622bc48831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4e01c)) (.fork (leaf 0x1171a1) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba56d236)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234466851)) (.fork (leaf 0xda19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1da394668c5)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xca58d240)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 7 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742a84d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63d479873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3182b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f460881)) (.fork (leaf 0x1822844e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d2394628a5)) (.fork (leaf 0x11718d) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb6565234)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31823) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee39c5b8a7)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x108a0f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744a815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021842e851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be3646b897)) (.fork (leaf 0x1da1b435865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x79072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215429845) (leaf 0xbf57723a)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc5388f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10d197) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xce595242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x10f1c5)) (.fork (leaf 0xba16c2a84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63746d8cb)) (.fork (leaf 0xf21d439855) (leaf 0x131832))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0x129822))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0xe61ac32863) (leaf 0x12689c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2844e88d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x110619268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x11e88c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ba1742681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c457831) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3544a855)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xb956b236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233464851)) (.fork (leaf 0x1ca19431825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x13224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63cc5d8b3)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646b899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a473869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x120890)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0xc21742a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ea1d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c69853)) (.fork (leaf 0xda1ac3184b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x10e18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb5563234)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x2022043c861) (leaf 0x1358ba))) (.fork (.fork (leaf 0xda14426845) (leaf 0x17e2dc578a7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x19222424809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f88e)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23346588d)) (.fork (leaf 0x10aa13) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4d81b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x6a054)) (.fork (leaf 0x1c62cc51883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d80a)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623445883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2c4578ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1111e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xcd593242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c63847)) (.fork (leaf 0xba16c2681d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22844c889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x107145) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f4768dd)) (.fork (leaf 0x1822844f891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb355f2bc)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3346284d)) (.fork (leaf 0xe61ac33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2cc52835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc3d802fe)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10f1cb)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b435865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5602c)) (.fork (leaf 0x15629451883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbc5712e0)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x19226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xee1cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xcb58f240)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19426845)) (.fork (leaf 0x1822c4578a9) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235462895)) (.fork (leaf 0xd618c2582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023c470881)) (.fork (leaf 0x14227448821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea39452865)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11b806)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1a432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18622c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1722dc5a8b3)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10e195) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc758730c)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a32c6284d)) (.fork (leaf 0x1021842c821) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x108177) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62d459893) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc05792f0)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4e899) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c45788f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x13225c4a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcf597242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xc21742d81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22644b889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0xd619c32863) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c69897)) (.fork (leaf 0xda1942682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11e80c)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b62744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c457891) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b23544a855)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x85)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb8d6a236)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e2344668c9)) (.fork (leaf 0xea19431845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2844f897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c428831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x120810)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0xc21742a84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2744d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be36c6589b)) (.fork (leaf 0xea1cc2a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69893)) (.fork (leaf 0xde1b43582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb4d62234)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3344684d)) (.fork (leaf 0xe619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c871) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f80e)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da344668cb)) (.fork (leaf 0x1be17c2781f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6704e)) (.fork (leaf 0x1662ac51883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de39c718c7)) (.fork (leaf 0x16228448889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbdd742e6)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1181d1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x202384688a1)) (.fork (leaf 0x13623445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x121892)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4768e9)) (.fork (leaf 0x1722844c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x103145) (leaf 0x720dc1a833)) (.fork (leaf 0x15e29c4782f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4c821) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13a2544681d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21bc3584f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x10d1cb)) (.fork (leaf 0xc217c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c457831) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x4f01e)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbbd702de)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e234466891)) (.fork (leaf 0x1ca19422825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15226444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc31853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xcad8e240)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232462889)) (.fork (leaf 0xba1542681d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba15426845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde1ac2582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844e891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea39462865)) (.fork (leaf 0x15e2444788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb6d66234)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1c61cc35863) (leaf 0x12789e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17e2ec578ab)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c437851) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc758723e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 6 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021842c851) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23746d8cd)) (.fork (leaf 0x106a0b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3946686d)) (.fork (leaf 0x110197) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xced96242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21d439835) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635469893)) (.fork (leaf 0xd219c32829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3446684d)) (.fork (leaf 0xd619431843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be35c63897)) (.fork (leaf 0x1da1b42682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11620c05803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc2d7e23c)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b63346588b)) (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62744d81b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c457891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x87)) (.fork (leaf 0x1101a1) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x13a844))) (.fork (.fork (leaf 0x107151) (leaf 0xb9d6c236)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1d22c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc9d8c240)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0xc21742681d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf21d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744c821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a472865)) (.fork (leaf 0x11518d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb5d64234)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220438861) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de39c578a7)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc658523e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23346584d)) (.fork (leaf 0x1021842e859) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac3282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11d88a)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623445883) (leaf 0x118629450))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc5588f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xcdd94242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0xfa1742d81d) (leaf 0x123816))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b22e44c889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be36c6985b)) (.fork (leaf 0xea1cc32835) (leaf 0x106605262))) (.fork (.fork (leaf 0x109145) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea394718a5)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11a804)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1da3746688d)) (.fork (leaf 0xd619c31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be36c4f89b)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1181cb)) (.fork (leaf 0xbe16c2781f) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5b036)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbcd722e2)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0x1922a444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba36c668cb)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xcbd9031e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d234464889)) (.fork (leaf 0xfa1742a81d) (leaf 0x124818))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b62744d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x20238460881)) (.fork (leaf 0x1822844e821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ca31452865)) (.fork (leaf 0x15e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb7d68236)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219431845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c436851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc7d8830e)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3346588d)) (.fork (leaf 0x10218428821) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43b839) (leaf 0x134838))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4e891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc4782f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1121ed)) (.fork (leaf 0x1422644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x122814)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164649f89391589163e1d983b506b5160618d88ad0aff237c1c7457d8cb62aa22bdc33906b515e638d8b570e29116e222845b156e29542ba4577824e04a41ba45758ff227544d245738896260c55b431b956a22a418d88ac8ae30eb41d4835a8adf0ec41d7835a8adb10bc219856b90ea24c22b4c38307120dd22b3cf3d1e9911ee23d8da48acb11ec6d1456388f636822b0c47b1b3d157e23d8d9c8803100465d455d880232e22adc401196d15662008cb48aaf10046594437886e32b22aac4371955154e21b8ca88aa310dc653454d886e329221dc43b1921152e21d8c8e8a9310ec64645438876322a2a0c43b191114fe0058c808a77119c614453788ce309a299c467184913c62338c2289d710f4603445d88ba2fda272c45d17e911862308be888d311845f3443997b211a421c8bca89c711a45e344e19546200a26fcaa70b451376551859086070c0c4008ab689b7298451444d1956e1fdc4ea89a6893b1fdc4ea8822812302441ad448187b6173c44185c288ff0474555447d9b7220346dd447b9b3200046cd44638ef21dec3be877f071e219c4358ac4888301dc037443f97fe3004042c5d9010a2ad221dcc8507be321a21bcca10daa328a213ccbd197e06760ce8aac880332bc1f48cb087f731c46378c4315ee3112005c00b18d6316a005c47b084e119c6158465183a118c606845d17fa11042008437087610fc1fd800b1e963d245c6400b80162e6a1fdc3fb175110fe21f8bb2887710ec5e04437886e2f42200c40117c111062208bee884f119c232843d08ba118461f8c41185a30bc6148c191836303c6048bf717d211f421c842717922f2c5e28bb903662eda23ecbd917a6042c555447b88ce119421e8c5518ae310c622846b187630a460d8c0717fe2b94600446b988a310c6168af1185d11a62348bb507462eda234c4271771119e60f83e11841119621e8463181510f62328467087a10e42138bdb17ba2f545e48bcb178a2ee40d88bb688cf11845f5446588ba2fe2231c46308c211045f6446388ba2fea230cbe300062f9222ecbf107b62fca220c401087a2f7a200c43708022f3a21bc43b086e2efa21dc43f08762ec221fc43f08823d247a38b8a8883002c5cc443f87f62e9a21ec40108722f32200c43708022ef221bc43b086e2eba21dc43b087a3d1c7a28b88887b002c5cb443b87f62e9221cc401084e2eea200c43708022eb221bc43708723d147a18b868873002c5ca443787f62e8a213c4011756109c21b8f411e7e2e0a21bc00b1721109e1fd8b9e880310042138f431e822e12213c00b172510065d083fb954a2e72005caa1171d00260048b3700150fde0048b3500150fd60048b3300150fce0048b3100150fc60048b290015001e0048b19001500160028ad5000d0fa60028ad3000d0f860028ad1000d000e0028acf000d00060008acd00050f7e0008acb00050f6e0008ac900050e8e0008ac700050e3e5538aa315810dd65528aa1157d0d7e5518aa715790d6e5508aa515750cae505800a86532824005432792e6002a192c96f00150c8e41080068643207c003431f903a001a18ec81b000d0c6e40c80068633205c00342ef902a001a175c813000d0ba6408800685cf203c00342e58fca000a171c7e300050b863ef800a85bf1ba400342dd8dce001a16dc6e5000d0b66371800685af1b7400342d58db6001a169c6b500050b463598002859f1abc00142cd8d56000a161c60f000d0ae630680068553182c00342998c12001a14ac607000d094e302800684a3180c003424d8c02001a125c5ff000d091e2fe8006848b170400142438b7a000a120c5b7000d08f62da8006847316cc00342358b62001a118c5af000d08be2d68006843f16ac003421d8b52001a0fcc5a7000d07862c0800283ab15fc00141d18afa000a0e5c579000507262bb8002838f15d400141b38ae6000a0d8c5710005062e003856f00090626003856d0009061e003856b0009061600385690009060e0038567000906060038565000905fe0018563000105f60018561000105ee001855f000105e6001855d000105de001855b000105be00185590001058e2a6800882bb152c00441558a9200220a8c53f0011053e2718008829b1384004414b89be00220a2c4dd0011050e26d8008828310fc004413f8876002209ec439001104ee21b800882730cac00241258652001208bc32700090456192800482270c8c002411186420012087c31f0009042618e8004820f0c6c00241038632001207ec2eb000103a6174800081cf0b9c00040e385ca000206dc2e300010356170800081a70b7c00040cf85ba0002052c2d90011028e16b800881430b54004409f8316001204ec1890009026e0c380048133061400240978306001204ac1810009024e0be800481230544000408f829e0002036c14d000101ae052800480d302840024067813e0012032c09d0009018e04d800480bf0264002405d812e001202dc09500090166049800480af01ac000405580ca0002027c05f000900ae02c80048053015c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x14ce2998c5a8f4f07c43cbc2bf052518d672886351ca506fe0df8aac8f2b0d0c1a4835a8f272ae453187430d191e4606280c106b51e2655487bf0bae16723c0c92b16de24c22e3c5c7156d1dd6224835a8ed700242a7411f823e2aaa36cc6d917ad14ce2998c628a23144478847698a223c3a21fc43f18051ace3598c128ecf2ac401d804f06c51d8642c8ab08d5b032c0fe86ac8ebf089c57e822a88232ad4206841115621fec458475782ca027c114474f9c1a0e2c70746ad87b60eb4356474d9a7e1e046a047239ca2238472947159a7e1e1c6a0470981162aaa382c9470c8624b4413835e8e0721742c68aad007e2aa2380cab106c204441b146fd86960d1449646fb8e52079c1c786f9800a0dd237bcd7f059235f2379cd4d1a9e34fc6a08d33162a34aa374c76b155d0d961b28ab08dcf2aa40768aed01d5135e26b8ab28dcb2ac41b48ad906c91b8e06382928dc3129c591849e8dbf2adc17f852308dd1b7646e88d9158916562ca8ab88db72aa407a8ad901e118ee0cd829b051d17ee26a819309550b261648aaa8b070a84144453f85420a2429bc21504260d6a275c5fb157111ae369871088cf066c144446582d2193a21ecaad02d20aac0df443b956208c411e885487cb0f944708ab486fb0df455944378746160a0b4c1691559100655786cb0ef61dba068ce0d0736383a005c6db0dba100421b845d193e10ec29b84eb001610f423284671902320c235853f185e30b46388c6f17fe3004068863b155114fe6038c1b0a7e30b46378c0f01f22aaa29fcc29182e309c61e8c5118b6319a275c4eb186e14fc1fd8c4c8a6f14fc1fd853718a231a40058c828dbb109c66446db999a336a2a5c427198d11762a586db0a6631a422e853718a51b6e63f853318c6316a299c45d189e31342358461887230ca22ec43909d630e221cc5330db61b7422e84610db210e236ec43f18091b6e3598c148db32aac5e9805317a91b5e6c580071b191b0e6e380051b9114966ea834b1bad145674089651cfd131e2638515156e3b8c4fd8ee0898f2ac45568ee1098e3b8a28acee109723b8a288c5111e1a14547854511956e149478685111e1514962928ab88d833cb41fb8f2e8a773cd40048f368a6f13ac61e853b0d66119460c44eb8a6e1b0421f84ea8d831acc60b443f97fe10fc55480831801093e1278aae8d7f2abc36987c90ee51ad669f82751a811ace607808d18211ac66378c710d3a1a5c1c746af955e1b4c3e485bc8d5b01e403746ab9562209c4a3858710ad1a6e55c88810d051a662e887608d2b09041c74693956a1a3c5ba88ae8d232adc4d38b6b13511a3e4538ab48d1b2ae45148b751461095e12b8aae8a231444345c515156d13f627e8ab88d132ab40cd84bf03811a1e02583768a2b291428a8ab88d0b07cc0fa835a8d0729044bb8a328d0312fc0cb84a08cb31964554467f95ce08a233ecaad03262ab40b081d9038919ee12d8161045512be2bb8375007203da1cfcab1095e0e7c1b4467983ea01ba243cab7096e111c2374485890a121c1ba40b7816602dc1ad467788b2115c1ad4675896212f4561467390ca21bc1c74671956a1fec49e8881148219aa1a5c34b156519be55a88ad16d622ba336c56906c519ae4548ab48cd3268c55b466784ba0dd2332c08101d9198e34c869b158919864eb89d313a227541c786930d2a2b1232fcec513b23b1a32dc8f511f20e3a32bc93316a224d2328c7231589193e1128ae1045113862538b2509410c6e5588ab5063622a418184e08c9b0b140c7828a80a7014c55945738ae61282325c69f0d422b12324c5cd0ca5024e04983748c8f1d0439f8645904a0d7a321c897104a24b2320c61f113224b2292cf0b1e1a14945248ab48c7f1e243c18ac48c6b23bc474838e8c67276c4f08ac4805f00bc556437b86f62aca318ccf51a1518be69f82611a8104860908aaa8c5b1134315c4cf093d18a64588ab48c43281430b45c1888a170230dc80b06bd18662e285be8c2f127c59584a28bf3133c2fc43f39dea0fcc77b461596220a22309c80b1385048e0918aaa8c230e3c3fa88b0823b2aac574811c8c1f28b45b28a32811b0234555460d9c5638f2305ce8b07e23a322ffcf170bfd182655582c50239181e59384fe8c0b1dd45574603888a13ea300cab309aa0dea1fac3f51e4117fe1fa8f1e8bfb274c4e88ac48bf7140458784f8863b2ac418e832110a917de1458b0d050d0c1618285f68bf3110c24f45f78ffe2ada2fac295071d177e2ef8aae8be72acc26a837c8be31cd435b45ed8a2613f22eeca6b0bb9122676284891d8d149678585251e190fd678d83f51e3917ae36989c28bcf1d2c3a4835e8bcb168451445df94c61776369876a8bb71d1c3a2835e8bb3187c32945c9841a0a1a2e0cab903ee17022e3c7fb1482268a2c0c5811569170628784fe8b7f22643a3861f0b8516f6557874314c61daa2ddcab306fe2c7c1bd437f86fe2aca2dbc7431571023604685f5155d16d616282908b672aa44a386250ca50cd619a832f06b515ee19f857a8b632abc532876a8b5f2abc0b682568b5b1b3c38845ab83e20a422d4c8d316da23422d3cab91476295c2d1cab914622dec51645a1930a261c1af459f94c22ae22cec6571551165e22685958a6213e22c9c95b12c22b1229ac53514e22aba2bfc8db0afd) (ReplayFast.packedGroup 6 0x1ff64a48ab085cb0b8c17289c286070c0c3fe8ab091c32ad449e866a91af09cc11048d39d4e3aea42bcea71d6d158674d8e770ac1212672a8e64908f38cc72348319c66390a415ce111c4911f623e8dfc904737a46fe46d79bd2380a292c6d70a4920866a28d58903f35146af481d8aae34ba37dcd191a5d1b0668c8d348a9b15346854335866a339a353ccd119cd157e19a8ce08aa3334467044e589ca212470944e588fa211c6ff447d88fa13942a8855f1b5d11f623e8dea89cb186427288311ae118662f8882b1ab517c62f088231a8d17862ab88211a61155e2ab881f1a35155e2a6881d1a191536220855719ed110619a854d19c5109e1ed80130ade110219ac511084e334a016c00f001a0e8c02583350059169639081e30df51666376897b07be1b3c35d85f08acf0f6c2f086188a8b1f6c2cc454194e627d226cca890d4d10d654485a4861f10d418743a789b20e9a186c4d9061907b62a281ec887310e442b44698872317c23486c118ed144621c85410ace31821f9c3f30a2121461f988509097212c42848c39d863b4a45fcec11da522c67618ed0915f3b0476848ad9d423aca455cea11d6122a67378564914f393c73048a39c9a398244ece4f1cbd226e7268e5e913338ac71f48919c5a38f243fce091c3921f67058e1c90df382c70f486b8ab637d2361c6c31be911ee6b2847a90cf359c23d48339ace20ca432cd3d1aa1217e69d8d5090bb34f46a9485b9a263492005c00b1a0521660058d0090af317c2a0443990ae10e461a48579862312a263cf25098d157679184c68aab3c94794454b9e463ca222ec45d19d5138e22e8ce8801711740058cec88c3138c66a445d90ae152c2ae855508c2117464e485789c6336242ac4e319ad131e79384c687eb3c641fa45119e121442428cf070a211da67828768909b3c0c3b443f39dbe0fca425cedd07e51b6676d86d88d673b6436c460b9dae1aca2b2ce7d0ac9158e73d85628a2b39e430585151d09182e3058e90909337ec423c47d1bcd156e6da855a8d8736dc2ad45599b6615622a9cdb10aa514966d6855088fb157c29286c31b5611f46de46c38d86372a292c5251bb111ee6bc847a906735ec23d45439aee150a37bcd750a8513c66b984f08daf35bc272455f9062157c36b8d6d0dee360236bc6d71b1d20c66ab882b9a86208e69688219a2e207e684881d99e6155e66f854d884e333a2a0cc7508d1109e36084270aae153464b8c730a81109e2138cc08d8331742b3cc31188d10fe5e2843e8a772f0c21f44c7898e14ec3608f328a7714ec79d44c78ace131c3608f30898f14ec79c43f387e63bcc2638ee887e70fcc77e46d98db23bc42638ee68db30fcc77d46b38d663bbc2638ee48d670fcc77c45658aca145474445658c163a522b1c5630a2a3a1a2b1c60b1d2515862b085151d0515863058e8e8ab7156c2b0847d1b8915863618dd28ab714946f045598ab2156c23e8dc28ab71b0c6e845598a4a377a2a9c5530ab211f46e045598d86373a2a9c5251bb915462a8855308fa36fa2a9c6c31b9915462928dda88f711ec2a886f71b11154636b8d968a8715942a186f71b0d150e36b8d9489e3158c27886f71b0913c636b8d9289cb158427286f71b05139636b8d9089c7138c2ad84611936154a271c427198911a623485590aa2150c64c4469884e330a21fc4f10d6610fc272846909c61b62225c44b12fa2ada341ceeb09ae3bb233fc9810d761cec35b46799cea39cc33c8e73083a39d233cc943156910ce55584331565194646e88d90ca215fa048c4a3095206b4048466387b6022c33c415387be068c0b881528cc3066c2c1441188121042212c41b156a109443a88ac80df0f6c03a806e8cab0f6c054808b00dd192612d81610cfe19ea2dfc6831571165e4e889d30cc619822a3caa90c3a192225dc3db0b7d12761998ab28903001424e44738b2e2ae2205c6370e6e12021fbcaa90caa2cfc2be41c388160fdc25d8546824b2adc088812508e5070655681c115f6070a08ec11d0241029e1f080a689ff13fc55c44f989f22ae2280c50115711dce3b98aae8edf1dbc55747718ee22aba3b6c76d155d0f461e88ab48fd300043f4481b934a2ada40cc0051045205e1fb854681e303c455446538ca62aa240ac6551551204e4578ab4902322ac55a42ed80020bb2407c8ad156916e600185b8900f0fc44ba480390be2ac2400c85d156111be2378ab68fff0f7c0a943cf879e2ad21e9c3d315690f561ea8ab487b30f6455a43d787ae2ad2375c3e90dd51fb61ed806e81d703ac55440f581ea2aa2076c0ed155103be0778aa881e703cc554436186c22ac23f5c3a300590cb6002832c88ef11dc55b446d88da2ada3f3c473156d11c62388ab688eb11d455b47e583822ab2030c00300c106f60de8aac838b071455646b787be1ada12ac255155d0de61bc8ab286d30da4558436786ce2ac21b1c36315611f8e4d38ab68fc326a455b47df90aa2ac23eec9ab156d1f6642b8ab08faf0fdc547438187022aca3eac37715651f4e5168ab88fa328c455c400980122a4a3e6ca2915711f2e4d08ab68f5b28cc55c45c3945e2ae22a7ca2b1571046e08d8aaa8233046455544fb89f62ae22a4c3db0b8514ce004854e807f00fc55644618a9214cc63c83fb18f62aac62d8c5f1892118461680c9185d))) (q (q (ReplayFast.packedGroup 6 0x215655b86831d7e230c54d897c8cf31a0c4be460b8cf222a22b0c9ab0cf215822f8c6830c15145633c85148a7714ec42a4525931e14922a9c98f0aa510fe29d843f0be2357a2acc98f0ab121ae4c7886a88c314ec2304335887e14ec19a445d8a76117223ec43f0a76263c23e481d8a7610fc40e45e18a7610fc2f044e5887e14ec4c784e51c49157e21f853b0abd186629d843f0c312b1e21f853b0be235622a6c53b087e1532220c53b087e1102288c53b087e14421fdc53b087e0fea2abc53b087e155c69a485b8016216a425c68310950fce34183f290a31a0c42846d98d061b62359c6830d6522b64d588ac915726ac45545638cf2158a2b2c6791ce21592182c9ab1d390c0e4d58e9e834b0c0c1828ab482eb05d43ff402b837e00ac0e241a1834206941ad4885956a0d7c44287ef0cd52b060d581ad06b52afe3178d4c957b1cfc3a087c90da60b941af891903a211aa55dcaad0542066c0df40f381e62b5c0784885910a221c1af4aa794c628c65208a3094f3044c1ba41db955a00f415581da906713540d4849e8d8734fc1398d408a87263c33c89ab0d062abc695862f0df6352440f8d630a8620cc2ac86c31be221fc702860d1c32226c71488a91c7222ac72488af1cb6212c73583f50ac629e474f85ff1d5a213475e8ecd0d652a9655a80810a460f3a551cab90e8629943e64a9f955e298c3698772953b25dc48187e09537197c7664a99857e02b41464a979282188c4964a95897e066c549c4a1165a128a548c7fd081a24ca1c3c2ab01d90e161c2838715852a3e04080830cd52a364138a8b927a24b2077caa901de2b840794a8980f609741154665955200f420d866488d3148c2344a879bf22acc70c8e1b14ef1d3c7008a1b9bc637b24d8ce151c2e1d3c6f1882290b30fd442685ff14f1138e3b68b5d0dd1002e29d885909c633744d68a770015138e271800a935b077466549ab9d2e112c74c453b992605a464a443f955a26ac21f8a1b1552163429d49ab956214ec020843e931f26ac55a898f13622ac233cce751ce62a1c33c89ad15612a1e20e8aa894f33cac2634a7788c211724b2c965156929d6056819914b529ce0cd8a71899e12aa534caad006212dc021c167037d00be021802f0fd51936056864c94bf31c40978c6e85df0bbc4e54a5d88120ff24b7c96f155d296e0258a5780621faa487cab715620e3c48787f70642200a527cb3d1029292e59f86289493069c16285f693f727ec25c8ab686331d8418c87d892b316343f581991559255618a82ec883b25544ac841d156125564aa8ab4948b00d43f542ef85de270a51fc2a103360a2a51dc19b146712dc250409d813a0dd2518c9770fa528be1c88374945b14c42814a299d7e230c4be8a279d9a3b3c2448eb51d7111a604089de887334fc3c58d4087f710e41fd8468943714ec01f843e942b3854508cded1c0127c676289f11d8d283e078802901d9077667781dd19e123464688aae8ca319444038ac4941b1b244e582dd0e31282e7548eb894131e341c74a078a9615724d3c46b0da6269a4faccef0e5233c24f7cd3313db345468e49eb955e1b1c38c82db0c09278e55786c70ee60b6c38c49e1849a0e3a4efc1670445277669f878d1a81196e728865b1ca5276e0b3847485ab1dc416a86e8853318a414c866a86830d1c1a0835a84130824105835a93830adc14549bd83f607f41ad49b98112029a4dace311c6926ce677872119e126c66d383051b5126b673984211ce926ae6d383031b5123462f488d105861dc24d4c8d504a2232a4d3c21f0e311dfe3bc877e934b1af44eb87ca93472abc3bd893893431adc1af477f8efe2b124cfce39133b392472d499b848208bc38d407180e21fb24c7cda7060236a24c6c4cf09510c5e18b82ec8b930afc2e449899d5a260e75e8ecc87cb0f941ba497d90961acc1fa884d0a9617fc2ae464d854219324bac77d071d25ce68e8d3292e31754459496f8efa17a43b8423d95522ac42c58761129e08f459e865892db19a416c87dc8b0b0a1c580828c886f161421b496b955e1b1c3bd877292d30b7c16b877292cf1fec11ac7d9046a200a308cab50b0215fc2ea861092cb15fc1c787f51025258e0cd895f896e13824aecab903fe255e28984fa92a72ad43fd8a550cd51a2e0d384d5093d149e293868a929f08f411a8814929b2adc481890e817302d405c835a86030c0c1808ab492972ac425f803d06c125261af8919086d24e63658772920b0834482492389ae128a490c44b0de1247655684bf02ce24740cf81be923b2ab425f816705ea24540df491b8b0e10da48cc6ef0dda0d7a378c6f1094124560cb835a857b0af414947858f0a1db20b9c15b02e61ffa489cab50b9e2954488cab50ff62382487cab70fba1f843fb86bd071d243649d89450bf9242e4bc897b06bd24263f887e8920f18145ac8770920b02ec47b490393aa275c1c74085810a2aa2480c4a1160e12a23bac4470ee9199655482ab0cc923fe55c8513040e13f247ecab50a2601e41e848fb8422083c1ad41db955a130c0b381bd15fe06fa0ecc1d903b60dd247cc08107a123de15e82a1031e0a4a479caad0556056c0df48f192ee15cc25a8ab691d700cc0d487ea884310844a98ab491d30d341a7835a91cb25fc4c0835e840b08140ad82228ffb1ff44a1841d1569) (ReplayFast.packedGroup 6 0x2c2c1104bfb89ae133c4e54bf988122bfa5fbc3fd081e100c561498f957225dc4c74bf5956212d417a836097e7209c21b4bf1957215bc4ab498d889a26325f7c19f14612fb6554841b007a1b9a40dcb33084d1f8655b881b16d21f822e0c5c115712fae5598051085e1f525f4c5cd0a912f9e0638aaa97cb0dd4333807f00b3018c0338059014d2f8e71c8ecd1c923af472d8ba5164d2f8666686a7155a33e467d81dd19ba15425efc0bb0542185630a828a97bb0a6c4de828897b72abc5318733134625d43b942bd83e20af25ecc7231cad2f5e14e80b70511014e0298aaa97ab020411148118ff2204246ac57f071e202446a4bd3853a02ec1444bd181061962573c22915ce08aa432c88110c92f3e0638a48979b2ab414d867c87b334fc1378d4087af2ad41eb8ae707b12ed62908816962b0a24579828e90cb29044c7485d90ca217469f8d411a6e34ac58a8d28973f2adc521866897372054129865296cb0a745b1c1ff0525263e55c854f16c61eb2455ca850511182e7068e0f0e9e21b455843038c160c0a2b2c5650605154e2b288aa89e313c42a948ad88ba33fa181c3031159156e1818eae8ab315644c7855b1bed2c7e2ac8df295ef15646f845639cda158a065c0cb173d2bae0648aaa95cb032455542af855e2ab2502c0c9155516ee2dd8af686ef2acc4e589c7140a20341bb4aa783062e6a42acb65163d05f60be8854953b2a7455b4a5b92a22ed247ccab50a4623e2518c0ab14b516262c38aa90b120e1c5564a2b94622ae20c6caa7157105ce0c6817291d72ae4520897714551c0e19f88ea8aeb15d455b44538e062ac2213c00d084d0cbe229832e912f225c5724aa1891e2baa184c1a515420c22183c1a515420c1a353c53b0d4d12ee2e685ef09752e2e3988b8a97970b2415f84e389c62aba5e4c2bf155d2f1e53087ac978b2aac0908af302352f0e5428ad69783291c2e14bbf94ca170a5dec44f08a20d6a5ddc7390a9d2ee63e489190f752ede55c867709f52ed62eb8bae9767162c4004bb194822ae25d7c7fb14aa22ca5d6c19b15592eae3fd8ab097532ae443c8a611461189e53085a2817b24cc32b828b0c4e02f45544ba7896a12825d2ce6b0ac52e6e5cd8ab6809b01343f54ba3898a205a5d0c0c7015a03242b58aa8973f03341ad4b9d817603da5cdc9030d7a206a5ccc6bb0d6d2e5e4ea8809138d2e56177838e9727012c0904b918472087438d4b8f83fe2e3614e82269717173c5ab4b89885e0ff25c3c29b044d15ae4a0856a970b02fc061835a8733182c4554395872a0e645614b838882153431881dd19b90fae1f587231569048e4a08930823f2aac08f8adf0245016602c805d044d1826554807b0db5145672b8305860a399c28a413186662d2c37e406b82622aaa034caab00a21822033c06700d6089a031c06300d2089a5bcc7410e7e0d7a4dcc021003e006433389b887d739441f58e5296eb31c463781311555212652887d6873338341cc8e0e872b383c706839515650e661cc8ab28ac321242b04b7395ae1916413864496ab04bc34b8aa88ee32abc2f4878d0a231dc45aa876e816302c43138c2f07f6316a058caa9188a02c4617851096df187c2e5873116ad2d9e0ca819906b503ce0798aa880cb088c032822896bb2abc694874d16b734cc6a449898606262256ac62715a92d2e49e8ab0925724d45a5892a937315dc4dc466784b6199a075caa9007a0aac07545dd8bba2aba2d8caaf0bde1d1c2d84b59911222341af4b57911a17bc2a449559a7e350438a878f15890cbe1d782f3065e25525a7c1ad001a0cfc0198b36969b00cc1b046f39a9e1bcc6948d32969324f44408a8d0c860d7a5a2c90313952d0e53085be967f10cc4458780967b030c3f54a8b91022a2a59dc2f306d52cde1ad80b70fd52c6e21c89dd071d1f9655682a10fc90d8e558836516360d8a59acab1096a19b2599c0a901560d6a575c48d06ea279c5754b31882e2b0a3b3c7010ece0dd2594c7fd12612c9e1818eac96432ab40cb8af08f831f044fc87d6963f190c49688270bcd2c660408670962f174c1c74b118c7218dc1af4b0f8102020c4704aed82322bb408d4b0782d21f2a180ca651469069618081a51561024e0e2802b01252b8e55a83d915c60f4a0abc7390e86055a582c2fd06e92c06028860095ff1ff449649cd939a2d5c4e34af9808a04720abc157155d02163df85d70ca5020e041808495e32ab425f8af095ef0dec1bf84d7101a270a57ac74314c628d2578c03d037d19b655883330cd9055e0ab825b0c9d2bbe0af822295d7000c1c747e990161fa2574ca4314692b964bf890895c301445554adb82b62b66155822295af189456ac94712592b4e558841b129524264128908872f0e5c5614ad18ffa24f41e84acf86be168440588250fd12b361648772959725dc5308a3480b711fc02d8118816302c4555431f900608d418f838e9593298c3e641e7817628fa0f1ccef19e2078c0f38374812b06fc04a87e49537088c04b822694972ac417c8368825704ac0968ac28c072ae42868602945301a4031822093572ab40b38035033206fa2f2cab914c617924becab9135611644be867693572ae428984ff0a02080c2b7497d8ade23fa288c3fb0a22297c62c48a98a260f4242ac8e51211204655a8a4b10211a0e42a86831451)) (q (ReplayFast.packedGroup 6 0x26c66fc8ab31bde38044d84cfd8ff619aa54ecab70306061c35e8a9c99ef331458bc811162d33d63908729071d2ffe0ad8bfe99e71f0c2cb4ced9a7e09bc6a04ceb82b61ffa674c59b071d255e55c83ab12ad339e2bf88b299c7059c644488592a22212670c9590ca5337e5c28aaa99b7188c2c386529947269c1c749c1852e2702503c2b715851d9655880350fd60dcc1b247638eca1d8c4e145ff87ea17fc5034ca181b2252a426c84d0bfd327e26983849913149c520846e9707327c64448919942328c448468399461a0a064cc9f01922e0a2a1cca11946150a33ccca30cf120ae650882a887f032464f843e9133328444c460d9942183219ac0c9066911f60648c9f08f920760648c9f103917860648c9f0bc1157e064855e8c33032464f8618958f032464f8ac68a9b032464f854c8883032422043fb81920fea318cc9f0c61155e64f80c90aad216e64f885a8017327c0058d131a4d0fd665183f48bff328c2ff4cd99942389a66bcc9f1a21335664f8d0e99a732847144cd18a4e143c2a74c9199a22ac4648836899a325442c6865292a725444a94ccf8bae1efc65e82310ca532f655887bf0f1232f41fb45019572140458984fa99930dcc08e4c91883a3242663c6c905be2722662c6c913ae2722661ccbb0b1d25d63bd8974998300d40164cbf8112046a65ec041083a0d8265dc035018a00b265cc035189d32de0b3850f08dd05ae0b587fe996b2ac4206894a89cb327c65080c91bf2139242ccca310a22162659c62f1a510b3e16782d30cd132c66a58d150df530de61b8caf9482020455a4b9f8d762e7a656c26b1585207e40f84f097772ae45218bba9957130c0df4c3982be30e2654c7fb18cd329e55c8881178132960b38c3899473c4c5368f14994338844478e22967334e43794b0196022aca2bec59d167215f2137c27304de0dd264fcd050402341a480c4bf12012afe5578d2b1a6e2afa60bc44b182d2bf655c83ab0c0511de23b8afd0fcd3276333875e993710845584c63956225446314c9980760e241b14c97964e3af264ac5910c512d3620d8b4c922b067c48a4c939042149259acab106ea00e459a404180822ab2648c0410ca5323e19983851586132c1c04c8d85fe0da2190c2e906422732645c3330696246c5584c8981922ab40f18b751705321e68a862f1a3a2d6a642c2bf018e1612641c50f0451320615f819b054202b414948cf82ce233a544c4450a1e276a191c2eb06462732467c2ab151123364678b77119931fe26084a298fb032407c8c5b18de1102636c15f02a530be1a5868b1565095e3338256985b31b4064cc2d185e03245554c2b9a3e34cc6154c7b95ee3812347cab512a2175c3474c798a1a11143018b130a01276e55b84b713b531de3d98d5498eb1cd439b835e98e702dc33042698ad209a41c24c6d87f6316a635cab10b0e209c4a3880098d311144b14c67956a24f43144c65956e148c25b8167187e1dd423a4c638b0e20025b6c19b107712fc2514839907220ec32949c993922db44e54c61852a19ba62fc19f032e163a62ec29b03fe119a62bc623123531562788d491ab9314e1648a9e8b570a6c2d548ad9282175c45944f1915a13c2292c8ad0a491bde45686f690cf22b4433447b915a11ea23ec8ad08f9139645684e498a3149c3d648c388362ad2341ceb50ab63af434188c31d5219e4752865f1d99313e06280490fd531360ff829d1629142628488168cff1b3433f44a5889a1292323c8270c8d0c064458300989712dc2524c499572291c43c87d2988f0d144c4c4d50c2d22466f68e07188221bc71488911c72226c72483991cb622bc5d289890cf131067038a86987f059c14d89bd00f2088a61ecab9150a222c3e64c3b955a00f455d49ed9a9a1bcc3a689ec959b0a2c30a8acc9873148c1114c378a4e290c1114c358a6a14c44e24c338d921c7438c4c31897e066c25049eb955e27ac5a389e2985718bc6a44af595ea1bc2338c50b102d130626089fb156113de4e18b7d138913a633884f709d22ab433080ad155513a62748aac98173b1476389e9181530a67068e0f01a228ba611ca41159513a600080170022163c4478c2315620ebc55a893d184e2a142748a41159513a627480d3156e059c243498d931a2c0c3164c2790aa1d245884671955219c45564185830a06244b24671875e2ad46118ab109d213dc07380fd185219c404185d7033628ec14d84a1044627ec6134c2981a62adc0b38486984f05a44bb85c688cb09642324c258ffa24f44a54c2381fa2acc60a8aac962f2c5c55a4c21800a0e3a06fc07b01ed037606e80df06c1307e2bf88d50bd216a260ec0ad1555306e1148225055e020c3294c19813211da60bc19d09c1179e54285e715952c5e58b8580937301ec4dc4811956a236c4084c15897e066c2704af5897e2ab22f9cab30ad217ca12fca8515e9096612f825915852b7e044811e8e7b2acc1c08adf06f91cee39d873d06bd304e70686731c1d182655481270c11304636886b6981f097403d8b8e981b2ae444a87cc915b35ac1578d6888bb22b422e8b0919c9117622e8cfc961333bc6788b0919b9302e7628aa11d8d30263e58b7d0cd1301e14d80c703361e9a602c52714820f52601c4d7093d300617e846c85a30914168835e97ff07cc228817497fb020415582231617) (ReplayFast.packedGroup 6 0x2fa2656cd3f1a821ad46564d47999a2ab4649852513ba34b66bd8cee832b065466d4d1999de33d46784cfd970a2aaa669c20d0542303c6a38228987f00540068c3e9037004c00a881a969f07fc5e948678022003c5a7455990ce156223dc47b0ab121ae433886a8aab11ec43543f587ea15522a5c3f50a952266669889899f7334c71d4cd799a638e222ec45d19ad1bde6b186f699ab33ec66a4c8f991e2aca2f3c88b0bcd14362868ab89917188c6454cdb83e635f23fac7f51569330667e8ab497931ce45e44cb19a5a2ad264cccdb1551320668c8ab88b932b942e44c5799322ac25a6cb4d15612cfe1068c80830b062c0c24ae1956610cc570837a954f112c2534865830e2a9a414c865157105f62178b3e82f305e40be41578402055a397c34b105102ae4bd872e805b02ac01647698ed22ad22bec57d155130ae4138c5695132a2455b44df80a6137a5c3cb8719610b466158cb083ab0754168419983323302341c3991c6a392c72d88470d0536d655787410bde1f242ee4af9955604a457c4c338f8a30ca6d9c08b06b510de2cd84369b3301d432a4afb8df62bea415c823105638da166cab71b320e3c48184d1059a27226ccc9d70d8a272265fc50f09f532e672d8e411c912b1e55485971206174c2be433d86220bb20c8c33d0321198e03c866280e7030404380728a4b2b1c2924191832232e2648cc9115511ef63e187bd0bf921661cc8e5b10b101ae555806b197d36565bc85dc94cf2abc53587c91b310d663e4872d0f750d5e1ab83588013299c0044cf79286101411843c98832144c1e4841304b20892648cc9106c92f8e6a4881e970f365461547f98afe240c2e988b2873b0e7433347899c823912118caa9010a1e241188b868cf315fc48187f9071d098e558874f1bca0d941318df91a9221fc6b1860d0dee226c57b83991c0a22bc70c867919a62f8a5c3ca5519ed13c62bf866f162e020c2e98527170e0e3c0028666887f10fc2784d6b841a0afc37149e592c2256c3e187bd0bfa164c55b89e51ad502160428aa88a1b14342b785009b6319242898be49b5f187c311835e9b5b2acc2b4837506220dfa147c29b03fe0a3a673c7fb198a339a4efc50f13bd36ae44d8e490732396c6d4cba51b4f3ad455b8ea30cbe260a6d2c57f14b5368e46f88129b4318c43604d9f9286106c33748ad94aa22b246ac5e9118e23526cec2bf041a16122ffc2a90cb117c672d8e57174a0c145938ea91d7a3ae47668ec90d6617c42ff4d9b841a32123fcc8090ff220626ccc6d309c5267e669899f1749365e4df89bb09c52f865f08cd499b3385c66c4b6796ce1e5a6cacd8d1a91356662d83fa942b28546ac48f598e204cc63747f58fea23d46334cc1818633026c9c2c5052536466378d35826a34d211cc239043a1c4a6c7c3e9185136363a68d2a90432084292426585960462131cd3f1a82099413185689b03156c75e4b998082194a14bc297052520866b888208e5f1cbc5cc4b83988633346c08631000a2e0a684cde515622acc6fc874f1a2d2a86684865293d327a45504583816e160a6c5c0bb0b0536267008d788b570afc2d54d87996218bc6a44cab955a00f46554347868e29d26c2c3e906e935866b086f69acf09646b34c8382ce320a67cccf919a9360e4fa8b1a9b03310c5548ccd155a18c406489b30d6135fe1c18a4a9afb056c0ba4d7b8b4a33c26bcce1519b12bfe6898aff06c10e761ce82589aef080c103835a9aeb00fc01e87d896632ac41c28b3106cd105e20b8366865b0e0c1964683974a395c3414afb903e2242112c22515f6089a6b9c6311a3d1a0e18286829ae318c437d4d6f9c1a383c3058869158935b66588d490c621b0c0f14d6b82ce143c2364d699bde38026b3c0830ebd359637d8c929abf0c146f68e571c0235767228d5b9c2a356666c8e349aaf38341c88e0e936326c466c4cfd948233f26a9c9a71419354667680051635351e0b085689a8b33bc67881e307c233d2658cd1f196126ae556829b1355350e00286b0996334a45ae8d33196134f672285149a773574278407380e61fb201dcab100760e241b24859974a22bc5938ebd1d9a1acc42c4d35826e2b0a1b3c36715612e5609f8ac295bb20341bf4671855a19c21b3c36915ba0d9a30cc6190a4928365068b94930722bc59389830cf1340e14d81ff1a0534c6246848f06e934be2c587609a5b1fec520829897331b445cc4703809202ac3814aed8c1215a2016c03300590576555811d02ba2bb206ecae5023a0374555415d82ba04aa06ec57701ba0252693ca9b095d3496056829d0f4d2fce2cd8bf288fb11f4272882b1a371d3c6f14cb7996e2ada207c40f102d3466295850709fd345e411882a85d71fbc3f442e785d60b9c31447318e5e1cc41af4d13956210341b04c7999c62ada4f3cab9075631e23e7c80913cd00263e78008979308043998bc9050d344604483749a1f1b3435b447788ee2ada4f3c9e713892fa63a08be89a1b27a44e44d0b8b2e1f722e4c6250b922aaa684c2310b39341e100874305360a2250acdf915662ac46f2874f142934164a0865297d317bc5f44d03858a1b8a1acc359038134062bf85d30cdd090e121835e92a71b6442c47698bae254a2ffc3f30ed217fa611c20319d5278e43c8c2293c3278c35f82ef13c21ba267fcccd0191)))) (q (q (ReplayFast.packedGroup 6 0xe3a09ec53705420a4a01dcab100760ccc55940618d9213da01dcaad027a038401d8ab3099e098c0308c250cae135c1548aad167e2aaa154caaf14ce29ac36988c709ed0a9e3f987e881c32ac419d8cb480772ac401d8333156500ee559813d155a2ac425f86e500760aac01e8aab01c2115c22c84991666025457640e1955a30c4558404f95ca1824555403b956200ec1998ab28077098c3128aad027a2ac401e80611daa12fc4a58aff15222a1478082a700762acc5568ab1097e1b9401e84990382013c1558ad31c5e252c0708ca1196a379426a874f06e60e0c6fc82a880772ab4558806104c6189409e803d097e2bfc54282a712962a4476a890115663c045568ad31c5e252c0708ca1196a2ac425f86e5055637943a7803b06e60e0c6fc82a9999a118466e8ce50866398c22e800b1a2a348442e8aad0e46316c08e847f02420fec5578d29059202342a88a6b0da634dc2ee876d040209bc7208c8306cd0a9e2678ab284631ae435b413d955a2aa415385d70a8a125c1318625156212fc3df8c91128202140208361027a333c65e8b2d00c2135c55984d306de0dc41b9838b055216642258aa9128218941188cf7198a0ef41e38419125a19e42bf8a8515562d5412588ad08161fcc1af83a30cee1c24108811b09fa0aec2958c8e85532ab455482a70a8a125c1318625156212fc3df8941199e32f4596844b09ae2abc39686d305522722211c29b08450a9e2a2844b15522504131862500c22ab41538a41150a097c4968aaf180e2aaa338c9a713c10a9e5598aad0a8a125c55884bf093219c472087231e0237e45588ab30e9e3794666846108ba002c68a8d2110ba30b435384d519ba154466a8d1d1a721bcc435887f0a8a11147518497165a112c1318ed5155a12fc1ed854b054e38bc306889b1556316c5c18b410dee2bdc7028e1919ae392472d85531b4e2e946038e628ce319dc3b280c31555175653587c90da6307c27b89a70abb202c48c454b89ae13546628aa9128218945578a6b0f921b4c5fd84f713a2202c48c89a708d6278460f8a0d16f227942e981b10ca51516558854506662aca2a2caad18622ac2278c90b16f2278226ec8d509ed116e2938a4109f509a636982ee84c72ab462e819b051e2bcc555406180c209a41318739150a278a131c67108b2115c3d38aac81bb152c2ae4061999a118422e800b09ba30b43538ab309aa33742a88cd51a4621743388b2d04d220b42cc834b133e2ab455884bf15521b941b98371093200f41c180dd15a638bc65a8e6312963c0432f84451d463ad476a8de509ae1c8c13186d309e21bbc03042639a5615145968723199a118422e800b1a4621745568ab1097e2b4c7178cb51cc600f432f84451d463ad424c8de50baa116c69c86f310d634cc72082628a8b2afc6cf886b11be116c6998e4104c513764cf834b155a2ac425f84dd12961b9465080e11566332226ec941105a189413485d70ce21114225834b155a2ac425f8085199e01040e484dd0a8a20bc39742a994aa275c48187f913320aa434c472f94aa1cbc3f988b310ca15fa4cfc269105a19c45968599155e1b4c26b8db514d60b94559891909aa13c222dcd1f0c6210f422d8d18905b2ab4338845708b21e9e5558b8518b919c65568ab1069630c2278c7c90da629ac23582e503a22c4403044df901213da134caad1b763704225845904d2115c24c84f509be0a6c2118aaa89bf290412f8aae886b360c7244423970a1e5a1e4c1ff05362e146c943679a523a8c66a8d1d13da34cc4358d6d10fe1bdc3068af7113638141cc8e19133e369a134caad06962acc26b8dbb1b7e370424c84cb09aa134c21a8aaf054e38bc6958cdd156212fc3a78df91e0211142258ed51bca0f2457b8e051c32335c3918ab10e9e3794666846108ba002c68a8d2110ba18bc69b8d4d10d621fc717860d113a07dc6628ce5155a0d2c01d8ea30536137c73183991b4e2e9472d8e4b1c6a35e47008ded06ce154466a8c87103e1bec31889f503ca09a44a084f084d32aa4372842304d22cc42838cd289bf0a6c6b58aaa87932abc3178ccd08c2117468a8d211a5634dc6a68ce5155a1bdc643829b19aa15441b3c3fb01621e9c62c42a783ee2ac425f803b09a6132c1e484df06ce0d8433882a7193e00d4295897c89bf07dc5588db107060f2452544358da629ac1728ab3156210d448c83db17d219dc554802d155510d63698a6b05ca1f2423589a703a21cbc416843509bd37065568ab1069630c26dfc4cf156536f65428a41060136ee556819b053607fc58a8aaa92d718145a3896a96bb2d7469d471f92a22fa43ec858706bd1c7638e871f1589351e55489510b0e0212597cb2f09f510e61988b888267324c21c86c31a8e31c463786b1026600146764db98542063c6c94db787f615426c3ce051b07386466b4d7d9c8220c26bdc08b0fd917b61d585ec9adb361c6b68d490c6200146c144238a16108c5d14d638a2602041134d03831e340a664c371199105e64f18c27104a202c0bc4c6792ee097a079c41501e501865358b8b05ca0d7a022c04500c12d0668a8d1d0d82361a292ce4b1cb5079667781e519e1105e36b8cd91bf2208a1d0cd150bc2324c6598524873b24f463383859682204a134cab104d2105c12c426984b20e841ce426784d2099c1c24be98c3a) (q (ReplayFast.packedGroup 6 0x1e766c88c708f0b207c6c6843e8ecb24542504671957a11ac0d887d88cab0a6418f86288beb24643ce85468bab395c2b145d3815a36e201dc03b09aa2aca0a9c15b02a515160578b8889db066c5ef449b963e381224cc037038101860db84e080772aac556803b167e018224bcd8f182505e649e8a8502f10b9e108865485670acc2844205955e1b1c3bd896a810b237c4b8403b955e018401d84d7155a174c10282a9010a112c22b8459092e02e417383ab14ba10cc6da8cc50ba90b9e24c84970896135c55982e7104a0baa173caad127a2aac22c84570172112c55782a90f921b4c51886770b1e36d45358cc5040e01bc48c84f70baa02344d38a0d116a13c2042c5d3155e2ab4030820505520dcc3e486d3007624f43fd84d7010a067c0cb849b18be067427589a70e3229bc27b880d05da02e41ad820700de2fc422d808d05320b9c2764085955a018410285d3010a00ea278cc610ed913b63b682db071d021626b8085055224f43fd8ab309c2130425f87d9046a151455787c90da636d4535891908d606c42784085810a0aa60cd8b4e840b174c030803b0ce2081424c8497127a135c5568ab3055217d40428657125a2a0c53f8aab08962abc36984ed13a627222fac2a90be913b622c845708962abc1b987c90da628c44be835b09da29bc1ed881b139215144ad82ef123202342fe878507791bce2fe8ac513ee1f8a378c91913410aa631c86f0840b174c3388aad00c20aac01d84d70de602042898aaf06e61f24369893d010a29ac378865709ee0e8c15488c70bba08041028bf08de7174c338803b09ae17d431c86f08beb2abc3e486d3127a021453586f10cae13dc3778437118e202445a87190eda19bc16d85f48de32abc3e486d3127a021453586570a8a13dc4638d948ce32ab415d8aaa8ba7133c559454b968e1812248c19719d50c5e485828f92120d7a030c061051e0c5a205c79117110c5e5568c0715550a3e1478aaf00c22aa401d893d09ae2ab455984cf164a0dcc20585d3062e112c24884cf1b6a152a2e9c40b051e2acc2678061155200ec26b8aad0ce2112c24884cf1b6a152a16cc4c1097e12dc3ee866905b20c7a18bc3ab155e1b4c3e487fb12ae174c2758201040e080c53784f70dd21afc18b824d06b6240c1d189cb1b6a242a338cab3155e1f2449e87fb0a8a36d448c843b155e1b4c53584f710121c644d38a0d071e242c4f582db059a08043b684e10eca317c22d86288c97240c48589ca8ba71f242c589a70de22bd426087d88877174c6d1440b851e00ec55984d7099e02121b9ca4118cd0216413837280c32aa41478625007624f4042865700c2296c6a385990a8a22e4205835e877b1b4c4d387190e3a0e3a099cd29155e345466e8ccd188630b42a8813315510dc6638864b18dd0b3626084bf0d5501861b8828f155200ec0428ad7150a24f432b8e630c4a135c5568ab31556316c59283bd03ee018422b84590932108a030c54503ee2acc5548625127a1fec5568061155a066c666846108ba33746728c2d0aa233546918d151a3a34e4379800b10ba2e0c5a086f70ab22acc76a8aa9127a1fec556895f09c23a8c26084bf046a378c355843b05990186030819f032e06745f88ca9122222dc45a85cd09ee1b243678b17086e0d7a030c60912be138426084bf0d5608d448187dd12161734459857f116e22d403046098ba6237c459454592f20baa166cab31552189449e87fb155a138426084bf0d560b321decaa9155e36d43e48a6b0da613dc404880b118e24642ee876d134e1c645bc879905b6161c5cd838e86e3133c5594241832e2ffa042caa9051e189401d893d09ae209c4128ab3099e090452d8599010a0d7c2c5876508150906555803b1566133c14784d70482112c22b845909322ab41b881f708450906666846108ba33746728c2d0aa233546918d151a3a34e43798825104e002c42e8aa90ff62ab43d38545077a2acc4128827069624f43fd85d30b9a2464485835f0d9e066c12043bd91c2144c2f38609033e065c4be8bf10ade2c4c33883bc8f4f2acc412882706962aa449e87fb0f4e2acc412882706962aa4312893d05991e9e65488b30a26174c2e6891912160d7c1ef86cf0482067c2b783bc8ecb15fc45d88bd00c11cbe14d82228d7333ec44c8daa8d330e646d4413397061bec09944179bf22acc6f784171c02378c3a78d788ce336d4485460995660d2c5548625127a1fec556895f0942130425f83f70ff623842898825104e24f455685e711be339c481890b160e36d40fb850107820a6c1114545904e0d2c7318aa90c4a24f40cd889f15663b5455487fb12be128475184c1097e378c43583f7087722847178a411e02345432f8eb50e46237c46d8d190c622d0437b8af70afe33144858be91b6a3904695862f15f50fde554858b087619621dec825104e179c28083708483257c25084c1097e1f74481858b0fbe08bc120871686e736d44858371904a2abc6da86470f921b4c53589190ce10b3652085270ff6066c634829b03fe30c4250845b09820dc455487fb0106174c2e682231232242c1af81690d9e0b3435b858b08761e6c1fb437190260ebc1e082230376056c5f88b8506df012c3f5428f955a066c62e828f15e62aaa1b3cce106b50d861af890b0d7619a215dc19b18ba2bcc14742638646) (ReplayFast.packedGroup 6 0x7fc2898a9a91cf239c4768ac4994f1fc43f44ca195721ccc53185a2993f2ac45598b1307061b9264acab3099e0c543ea4b958e4638c20a6c14d1729324617c836a95d31ce45744c8f81062a6a567c08115b605b2397c1690e5d126624c837487270aac5ea42df91162b3a0b6c79505bd021e0b6839280e3021c038438589aa0e12641ca431597222c5654afb95520aac01b86e6870f1894572838715511b7636e8c949387135c26786cf1385218636786f0890f2adc0b3848688c72bec430846283430abc1508652809b06840264c799a3a2afc69c89ec970f30b429d8ce519f2347c2ab8b87087d153e55c8a851102153a35ccea30d7131b6204854498c31cdc2a4460992a21822483c4b109451e162c587de8bc3092c48342658bc21e12045caab01160992627c44b088a1f4a625c075071931061ad88e9189d244e5558c5b14be157a2a3caa912a2151a2f1c5e30a91220e55a88831225078e0f18aac9843023408c4ac995721d0c5644c198e861f325f6cab914c230f2021c043155929a655682ab14d1161615f82090b092a6614e81f1153124fe554808105562fb21d0cc4515522aac62d8a5f0741212649f8848887f30b429d8ce519f215443188b411a2a178421f8cb3103d2ffe25f8a7297bf12dc5394bab9582349257dc77f10c6118a436c1270aee0e6c189837890d321a44364ad995f60162207c4b30562103a1c6c16715b109ae656838d04d528be55c85a117550e6e1cd8a2e8ed73064237442d885a14bc3b54bd786f6041c3ea48d780f6235a0e1c52103850dce44083729067183444d43978026005c1cb46b5881a163c2a2426787060e2413344179aee2fc21cbc45910650e4e0c981d903ad0b7e5f7835a84d734fc6a086b519da09ac1c9839684db0b7c2a5896884cf09b413340d19af2105c6ab80d119da324a5e2c875149a237465442a792f20a9a5a5c34b06662d2c32b496792ce2ac25e0c80d17d52efe55c8739148e2bb202cc66700b20dd211fc237047e08a25d5ca610d192e2e0f98c6c96e32ae43a18bbe808f011c1bd4b6195721ce45e04b5b860a357472b48599bda31047038cd710de392444c88a710b12d0e55c88791685021643a80848c2318dc5c543858326312a138c645063d06a6308857f0709068e0d481a284db09c4136837482e7080c0b94b479daa1aca436c86d15891dbe3b6876f16c22aba18bc6390c6e0c5a02cc07b00b120ee0c9883a8797080c103879486fb20341be43bf87960efc27d45f3901a17ca598c93d0c8a24ca579cd1d16b634ea2fdc4bf0bf52b7e0568af282232aac0938ade8207040c0888378965b1d0c4728dbc95f7096c57d4b138206044439e483389aa20cc24f81a383460d6a57dc1650c9d2bce0d382c516c92bc622284a895db170c5c0854e95af352437b426f8f1630841374abb95ee361a365c6cb1a19241e4838aae952325ec36889ca869f0d3c26a8ab2947f162c40a4a3195722a1465349e98542362c05d820115991a3e5b8868e93cb386444c49e3874220743a68c9293c31fec65b47cf955a12dc556829b0f9d274e5d587d8934331a4559499f92ee22b24cccd590aa125c6222895e869f21d41a7496b955a0aac5784911955e1b4c4d387e78dd21f9c3b94901815a28fa46ac215017e1612456caaf14c61b4c2ef8a9f134e1f9e12688d48f9f059c0e2472793ba184e3618d2c8b7b30a41f08c12891b2ab425b8167157510d621a8e5a88db15ec618434f955e2ab4246872714d61b4c3fc84d715720d3c3e487430b7a36d435f8ba9049a2adc25b861302ce11b2309c6ef12321684309446d955e1b4c53589a713d623541c7844b0f9e1f9a1a7cab909ae2abc556819b069e341c0638aaa869f2ab40cd8aaf14d62ea455b834f133e112c4af8ab2869f2ab40cd8ab7096e0d3455580c715722abc3698a6b02ce0a6c5ee85f7037e2b341a782c9004a15cc2ee89cb0fa602341268ab30a4e10bc2368bc5145227a243ecab31bf21d3c6c44727899e2aca341c57f0e4e1b72246caaf155a1fe455c890112d62adc4cc8aad12222abc3fc84d7157224044b588ad15722abc5568ab7096e3a94480819b1aaa3b5477f86d314d6398c3918ccd08c233746728d2908ba002c5558c5b07f6154466a8d231a6e21744f68d610ab225c44e582ef1566257c2238449170a341c3e98c490a4e345414d81671166227c566802b08da310c4178b831356331c2468d3105a2378c3588d4519da09bc1f08d3b15ee13941108c131bda105c43e8e4100fe310467d8899113638bc34148ad95522ab45578ab912020a8455b819b14d222b455b895f156526665588aad1331267e55c8733189126660cd8aab1566257c0cc8447113d25c6225895f156525ae0cd8ba904020a6c58a8aaa9223133c5594901950a1d0c5328aa30b86112c5208ab7096e338a470ca4118f1010e155804291ab272c1778969071d22ce55682a1033629a45ee434d869a111c25048ad8eea111c22481fd0b0522864de8bd6913f0a6c4de8b14905f2aac62d813288f312dc0b3852308f1147e58d800319d9131e19d8c30881f147c20743f587ea131a2f8cded0c1a3804620889b1af2335c1cc8e351c9222bc72285f083d7000c39481ea905b14dc2e947f9955a00ec55b8445096e32da3f9c919134d081655787c90e5a08123d3c5871215))) (q (q (ReplayFast.packedGroup 6 0x32a6293850f15d915f62e8857c8a2f2acc4b18aac883b020c64c4365956a145c1f383ce80830da420e8ab106ca01043728814867b0bc419e4c7394da299427f4939955e1e2c49c416b80ca02720acc15902d5315e26b8b0295eb0ccc57a47e5889a1f92608c19d093d2eee5b48760976b0ccc4c448eb910223aa522ce35092e35e2479c645125d1a5620f8bb48c0b23cc55643138042008c55983330ad20c4c267873c867f067c19f8a448a6b1dcc12686e8863b181429a876c85bb0b743ef831d0d292d8e4de8bd296bf06940704af1896a2bc23e1c571080a1f0a59bc5270a46143c55a888115d910b616084d308592cbe3ca868a9653012c5594a6f8f2a127a4f0c88b0cd10a96152881692d718d400183e491db2ab40c9896a85170b243e4828a914f23945dd47e5897e27823dcc4c109c11ed65368a650c0d1ea63dc8ab9114e1f943d887a90f6a066c31b863915562cfc2ee808d11da29bc3dc8ab918d22aca537cab715662fa44e78a6f0426085433b8795180529be40d8677180630541a5879515620f7c58889fb96b20b5a4e7caaf0bba17a453586d313d6269c1c789031012273a4f0c33314e123b64858ab718d22aca3dcc8ed0f722adc6348ab2922316845f647b992ee189447688a70f621ed43dc86370c72320c5558bd5167e05a45578c1119662c42476c8ed0f622fb2476c5751565229e3128aa890a72abc5358910909f0204476480196d220023f6c44b121628ec55b47e58fca28140cd8aab058a0c2a3f2c7b10c6e2ae431c85a117d91f86558893d13a51f661a2898c8bf717ec55647d7880a2ca234ccea31c96229c667869881df02bc07747c3818e2e2227ac20109e919a65308bc716be1f32148c29d137a0a422e7c3050b8335f472c4575889625dc4b18ab689eb13d43e644f3868a0842234c2010e7207ba21ecab9165e13f206ccc4501b2310a210c28304f2089a208c90b0de10c3e1a784a686170a6c5b1430994da29ac2e08aae85b3254452889f90f861f5a161c1a513c1094641d8aac84230eac63641d7859601440eb420f80822ac20f7c2ab08d107b610782110f2907ae0648aac839b32fc55c4145858609443b640b98c5e277455740a5955a116427a845718e6111455b8179014a0d1455940a5955a21e40528825028a116422b80b9088a2adc52084f50bce19820a2c87915660d1441380a589e613d422c8457017202942228ab708962ab433081cd0842102466080830fda290412f8aaf0e11029622c8457017213cc43c81cd08b2115c1ad83a3081a108405c8445156e1fec0528409088a2adc520841108b2115c05c84f5089600fc21087fb05322b0459b8aad08421fec150829303a60b6401f87fb037e1f9404a8169014619a43f08575109e214c25189d7007605141e1829906120e3c18581ed03d502963ec8aad13f624540188a5709ea116422b80b9155a19842228ab70842102466080830ff6290414c840d0896139c05285990b9e0bac1af41cd87fa2aac2178ab2814b2ab455b8225087a0704052809b0fc207342518903007605140f58309061e07ba4feccc918ad1a9622e8ccd08c104be5558aa9025e1a9229ccaaf14de14e225ccab7097227f238fc71f15611b7636e8ab48de71bcc55b486d90da2aca600cc01156d2e1e6a38ab084cb099421f486182ee218235ac3310d6906a60d48ab482f322040bc436186c22ada1e4c18f0791108e0f884228a9b15345c3404d80220132620c1a3188103460688ab287ef0fdc5584ca78e8636f25a5ca8515150b5e4bc8ca684db0b5c13649a5868a2d2a2fdc3330bf50ace20f82b28bdb17b455c404f8c4a013a0f9c9a5156d054e0f98152887710ec55a400994060022175c87705d530866548ab48c0f2ae430384f88a231444557460f8c1e2ae2173c3b105cd01c605480708a972abc2a58772978b0b246104b8b978a2ad23c6c449171509be3c6826e97df07d46cc4be986922fba43dc87b17d10f961f28e50978f2f1c55c4d8b803a00640f14d898046007c0f148f3807a23ca6c3c527148632bc56d439d873a2ad204ec475013a071236fc903071e20244e645e3956e059c36f45c58b8a178a11fc23f18451b7e26186de9607127c58184a8943b08042938a1d09f5253655b89771486253214fc4b50951070e14f81c28ac7158c72b8e590e4638c44184d6d893e1b4c5fd4d579aae2ad2510c977178d14d61008535144213e260ccc19157135ae1f4863499ff33fc5564d5d9582127a576caed157134c61a58cc6994b2acc0c9834b09aa127a121c2d304850bde55b8523156e0bdc24349539d923bfc4a94bb5897a2ed2600cd3118020dd2242c1670a462c2c652447988860dd424282fd08f10f9672983eb07c9315e14d8c5717c935660c98aac8fa31ce452187d0813b00ac04e4d5785e60f425f5cab3068a13545f54bdf88860d145ef4d49937a18ea6a3c38f0ce634ba69ccaad122a331a2cec7bf102a16742c585d112052a8e5518ab89a1b08043a187390cf62aba332cae50c4a199212bc257155d33de55c8a8519cf222c551cb7116fe2a8a671c73919c3290c3e9454f9482153a173c07705cd323655884b51919334e03f8224999f1e2472e4cc983e20a6c3244cc78982128265ec45708b213d42c14cb58f2a18b2659c93f15621fc416f4bd5853a144c0ff8bd491db) (ReplayFast.packedGroup 6 0x24e44d1823f1559095624f868b09ae27aa127c34b0c8a127c26b84cf152109263d98647125d08fe55c8bf10a26056c1144237815a2aaa003c007155202b4555413789ae1b8209ac7231369036655c85310c0d02c62908ba2800f2acc020828504622ac455980410a2e2adc1428a05026e001c0a9849f099e08fa003caab1566010414284e115720a0c06c86070a5614bc09b8a6d0a62145c55b89d7046e251c11f8a05069624bc3db87a3198a28044e6880d000e202c1a18279017e2e141ef835f0162144c09a423189c212fc556406b8d8a08c2003c4c1155a12f42588ab3164a0d2c1f4818b030e060c13f8a050b0e246c3b08053155602b440a8d35064e01ac215836d0cea21c400388730d461f6c354406b95660de4035839a847f127c26b8cc4846f0d1424f86c917f504de09b80c7155504de09b8517156e28141428041156625dc55c828301b2181c48583a312f614bc29584e1128e209c49787b7155a043425884bd00a608dc447895c846f08dc00b8bf0846f28144138947125e1e8c2c38041050a0a0c13f8279017a2aac21980ad170a205469a811b049233aa0a9c947150a222c37e41378162036402082850a2e2adc141827912ee2ae4303895d0a260ebc55680c919bd04d63ca8aad0193056c11f40b19bc62acc06c813500820a1427084c10c5e145c55b828304f202c45b7853b1a562aac62d845d015a030c0058c43155a217c5f08d23157e21ac0648a43153903266668ab309c212f42588d2b156e3b544f8818b030e3a8c55c8f010c0e144c298852b0a5e13ec75a8e410f3a15bc06482d11a321bdc57b815302b6308c66e8237197e08b41dd83c11ca238c4448413580820a1428b8ab70506398c1a2849f09ae133c662897712ad03665598041050a13842608517156e0a0c55a84ef0c622ac44a887fb1a2a036455b8ab515621fec7808a4112ee25b206cc0d91cc60d141fc88750d56116c556866b12da17343f640d9956630b429d8517156e010414284e109de316c5f0845d10b6348442e824f1a5631e4020828509c218c45588c5b07f62ad409a8c430a2e2adc020828509c213bc06c8be10e4638bc76a89f10316061c75182830ff614cc09b87a3155a33345518c150192378c2a18b4110d6149c22d8a410dee13fc720805715ee14c412a8eb519ba216468c843e849f2acc55a8135188603641fd8ab50e4638bc559862f0082145c1428be1190e093c009801519f9093e12a824f099e0b845374631897e2ab209bc517156e2ad43fd895110f6010414284e109de04d42608283140a09e409b85430a4e290427f823b045210844eb816901061a443d386528a8721ec020828509c2130428b8ab712da1aac485453390ea2ad2277cab514aa04dc55887690ff61a3a09bc4bf155904d60568aaa81b3010414284e10a2e2adc141827f140a31c46378aab01f604dc09a845101b2114443a8a850262127c316897709ae331206ccc81155a19d426980d888a32ae45428b4285c3336c5564255965e054c556424f90b60fec29d845d1a42217469b8d4d0dee156476a8df90316061c7518cdd19fe346437d881f163e38144378a870c1a335c44e83991b4e2e9472d8e4b1c6a26c4666861880830104555410d9856042e1af864513f503e6387870b1391010676a80411a8e345442d844b0a2e2adc141827f04f202b406380c3017e2aa46218e630cee2ef46168ab91dfe14ec5428ce711162d0c02e8bed178e11745578d2b156a38c43a585271a4218bc69b8b7310ba35345588de5156637e4435849d0e9e13545b68be110fe332c643860d0dee2bdc7028e1919ae1a6471a887d1bda207c37d80f9155e36246598c7d0c6103e65f28b0101f6316c63781ea81b314bc299408f956a02042898d568083010455c845708b22e145554041950a010202ecab90e922fb2020c44b140a01045588d8d018e2aaa020c041018e2aaa020c44b140a36346c78d471a2a216c3528d2110ba02c45f08c791bca21ac73184511daa112c28b8ab7050609e4445849d00ba2aac6a3844b0daa2acc0478a05093a222c5308517156e0a0c13c80ad018602fc5c28aa90cee03545a18bed19ce2f1c55a87a50f5e1e6c5578527146e28f455684bf16da33244fe84d717f62f94525871913a201043eb82e10b25017602e84ef1dfe2d0c6738bc7156a38c45578d2b0a4e18bc5a98c87156637e406c841b0dee1d3c43f8aa915ee183462d8e051c32335c34c8e3510fa37b440f86fb155a33fc25f8b6d13fa135c0028cc50d61017624e8a611a8e34543528d2101622f8463c8d1d1cc6114475a8ed50a2e2adc32f885b10ba112c751828304fe2aac05680c3017e310c33b8eff1686339c7188aaf1a5609541278d3300ba096c08580f9021a39045598df90ad231bc62d874f0b7633fc2a186c912d5363e55c845708b233f26c6caab015a030c05f8aa90cee251c55c8bed0c86222c6134b539566222c55b8b43178e2ad42938aad097e33245a9445188a2113c5c28aaa96a727f45f28a4a8fbb1f745a987e2925f24bc5bb892c9a8f351c39c8ab908b2115c5c28aaa91e7251c4794d7d8cee333a6a3cccf08b2115c5c28aaa999f112c5f64cbf903a18bc40f4cb384b616ba473c8e71ca52f961c1838917c9145e28b80bf1555145e28b8aab01861dd2015c167005532ae55681671955)) (q (ReplayFast.packedGroup 6 0x1c0208517156e0a141418a0504f22aac05680c7018602fc7318c2d17c2348c55f885d00fe2ae45568195196a2aca03fc1c50c0e29b4295852f00fe2ab460a8ab280ff2ac46f180c90b322ab4086858b0b0e2d645598df909c212f4258879d00fe174411682b90496318430d88cc80ff18d46218c2d199a154455686a500162f84691885d10d62ae47208f0118260e3c43f800518b62e0c16886f715ee381470c86b91af238046f68cbf1b16078c2898bf102b6199c03f410d8b321efc5588947173616cc40a85cb0c8a24bc3db810d043a0e3c18c87b9156503263038ab90a262fc40648aac838b3b5411f81c5155908fe55a894110ea1c8c7178e631e023a8c55b8ab11bc61da43fd886b1bf2321c21d86f718262bdc43f8e050c1a386466b889d0732369c5d28e5b1c8239220e2cc15156504de43a8137156905e654281c51bc61a94558823f188630b45f08d23017a2afc005885d10d62aa476a8d2b155e001c28b8ea3156e0a0c13c817900820a14502888b128e2acc37e862a82f33ad432f897714c2093c55586b1018e398c4458179156637e462d8ae9155a2ad47188cff1a2a321c324862f0df61bdc4b585bd103e2bdc720887f0be1093e40483230642120211fc0ad15550716020849d18622ab204bc09701360712118c669157108b63df857c80ff01fc11641379116223c4ae40bd956604dc55a8aab015a2aa44a0887b10ea001c0208517156e0a143e484e109820b845598041050a13842608137156a2aac0568aa9128221ec1188517156e0a0c502852716d631cc05e826d051e13842608ab1046a093c322898b132a343a05ec137156a145c55b8a5505062904020852709fe31cc5288a05047e02f45598aab015a2aa44a087c9050a11444b0887b017e21d4118800704f215fc33780830842088c11d831f0f6e1e7c57a892f15622b1c127431f863e1e540ad8aac863f18b4345849f09ae27ac55786d30bba29ac4d384dc85c32c5c1478ab112ce30bc32287fb0b161f7c36686ed13350a3e25f8aac84db2aa43cf8af5129e1e1455840bd826e2ad411f8aab015a2aa44a08875000e0104142827f04f22e8405e87b70f560d2c559849f09ae2ad434589a714d6307a11fc0c7155504de559826d026e0a0c02087b50462001c28b8ab7050a09fc5028279047e2aac05680c7017e2aa461e84e10c5a32d4260834b16461f245588947125e1edc3d1828f0b0e2e6c170428f9562251c1ef8b59017a0a3c37486d519d62ab2147cb590bde231c147423f8f9209b42678aab015a2aa405f80c3018e04dc14180410f6a08c40038517156e0a1413f8a0504f229bc18f85ef0bd2133c27086e1093e29bc2608ab106960f7c4bb8947157224bc3db8a7f15060b841af8b590fe202f411a8803155a0e3c431836d08c608fc3c787870b250db62a586d518450c7e37489770daa2ae46118aac85c32ac43558c8b0fee33a2136caab0a2e2adc1368283008204dc3da8231000e0a1450280ad018e2aa43698ab30f922df44bd89790dd214d42f7890b064e1b845588947063e13842608b77118e13dc26b86e1093e2ac4355834b05c21bf2193c4d709aa2714404891919450c7e27084c10dc2127c55886ab069623cc170c5870fee1edc3b0838f045e322a136c137050601043da823104da0b843e486d3138e231c37442e1955602b40638041050a09fc502827905c2135c55486e1093e2ac41a58947125e02f4542888f12b90b8614180410f6a09b436989ca84db2aac28b8ab7026e0a0c02087b50462001c142827f140a09e405680c704da01045598c15155909b65548ab1128e27543e485dd0da62ab455985e90f720e3c2c5826d1b6a177440588c7135e230448c80bd194a273a136c4f718060d2c49787610f46253a09bc28300821ed409b826d05c22aac0568aa90a2e2adc4458c67147a2a144bb8231000e01041428a05155602b4559831f155a3054558878102a625842cb8d6c863f222c54289770f922ab460a8ab10f02054c4ad89611ada1ef43dd8a8515ea2ac44a38643102a162c1c7856712310b860638aaa85ab0d14316426d826e010428b8ab7050a0a0c1368a851116339c6338527145a13a45558b8519b62ab2136c8090a2e2adc4ea813712ee0a0c02087b5139909561a28d6c826f0b54141804101b209543038ab90f6a001c28b8ab7050a2acc40489d503121b4c4e68137138a2ac460187f70f72251c1a586ab063e09b448542d5955202b4555426d8bde233212acaab0506010411880070a2e2adc1428a0504f202b40618ab30c0e08ec3e484e1098209543698aa90f6a251c556823f16de16643228249182a08f212acab1182a2ab2124c38f12ea17a43bb423789c22cbc26a87ff03ae06dc556413793aa202409b8c34846308dc55a8ab300820a141248a6b0461092643a87b30a2e2adc1538b79155602b40638a97155108de0208283155602b43a0874312ba255c44787b30e7e2aa45b98ab11566305455642318e862ae41a5849f0d1618b426b8abc800f2acc00380410a2e2adc1428283140a09e411b8aab018e030c05f8aa9155e08c4558894704921f241368255155e09243e4826d0f6a0b542f7824f125e2a141704255956a21ec1938aa904622ac43fd887509c2130455787b704aa0d2c3ca83df05ae1c7a193c92f14d6093a170caaf0f6a) (ReplayFast.packedGroup 6 0xccc558890b086e269461083250ff610cc4df89b704821e5402b857f171621bc619871d0dba1c5c4fb89fa82eb0d0c3ca891502ea1ee458349fb83621f82142c97708960a1455a468795661e54343835a8f971fec3e549ed8ff624f440149e1899e2aca4eacd291ae11d9655787c90dd111d625f876488e311d458e8470936b34cc56b4885910a2ad21fdc3fb19f233545848db6936323ec6728cd5135f33346db468f8d1e2ad23b4cccd0f811a3e3fd8a550d1e1da2104c85b04110c9e2678326866b23ec19a499b9c36335a4cace1b19f5226670d889889bf2c7c26f498b963e381a4c4caf709bd244657b8e068def352c37b48eb9a9634ea444cd371a9d1a963528d2090ef1a94691400b8d4a002a22ec45d1a41218622e8d228d83117400541eb83d61b0237dc1eb0df51f060f58d1e8d4f30b4353453b985a14ea1fdc3fb0d4d0cc619887c28e031c0455c45958b2a2ae2351c00d0d4516762ce8ab88a9b244455c42658a9a09920bfc17f10c1151619885448d8b288455c421b84362ac21e0c3c115710436520810c845b08b455446959afe2ac20cac40d0329198e52987c08c370ac434a45cd91d62ae22a7c9e115710306060866289eb1b1455442a388320a8a035c97b00d5123622584f4854f21dc153447b904a0c0644482d684db25dc650420990ba082204ac09515550866150861a8413173423d4095812a2ab4150803d033612fc10c8b14812b02545568aaf007a08242468ab684132acc556819b14860ccc55684bf150a1ce41368300812b1ce455682a1007a02b45598111033226240cd84bf167e0ccc2a78797012a2ad4104856908362cea4c4caad007a123455b48fd955e34ac317885e91f70fec29d48f3955e34ac31782e08fa32aac666846108ba23cc666846108ba002c47d87d1155923ee68a8d2110ba21ac63c8be107f6316a479caaf1a5623f4317886b1a9a34dc6918be1185923365578d290e9a0b8203ec12700fa03da3e8c8cd053a23cc55c8a850336298c6558ab712ee1f42479cccd08c2117447983fb18b523ce5f088fb10d623cc59f8d28920f0bec37248cd999a118422e8d550aaa23ec4668be107f62a6462c48fd9a562abc005862f10bd23ee0058d2310b923ce6918d3713d9239e5f7835a91c315dc07b48cd9a522abc005885f10ba1d3468a8d209187149c287860e918314bc12c42758a0e09d411441a192a2161c0d04895928e18944974663875a198a078caa90db6326c0784871955610bc43745f1965621c43ba45ad897e17c210fc5ad0d9e1c6410f8a0c895712dc48a84aa87a70f4c55948918102144c43ec20315b521ce36886e890e32ac417f8b4c90df2aac028808a90b30f644b5403787260aac0b083750aee00da2c8c5910b26195a41dc08115b51be65ba88f50df21ac204fc09f0c9d208e3328aac903f203c04e4817908e2f62407c11508dd1fb60108019053a199c03d81f10ebd044655580ad057e04423efcab90ade2572070c1a50ff60382348c6911571170671888470b811f763d888548fb702b452447b5956e290c4bb894d071e2da443240ef81de2aa23d7c96d0ca91e9e44a8ab8850f2b9431282868a07113428147a599b237e4411479f81022a6a2a2c40d0a891e3e6418ab68cd319a455a478b9186355a344caad05361a223c2ca6119c5148629082ad080e205a3a0c1931311153e4bb854e8cf70aac33d471f8eea257a380ca650dc3176c3e646c5949e196235cc42f018e0eac1fe41e183c207442bc46a98f16098455746a3841235ea34ccab910f22d82349c33313191a4622680d88afb12dc2be468b9bf22acc26f887f1a362bda335c4cb120d19a620d808e809b0d6c3ca8031009900de01b80f680df26f40374601956a330452086008c832ad4349880f034a238206fc12701bd18065af866a820f2acc5f58345085e014408386008c632ac401e84bf081a0cec380462b966603da30dc19b0c2917c648a84a283af06dc0eb45cd98f235822cec875111e2ad428984fc8b2b23ec2ca44cd856e0a5a264c4c9099a2b0a2bec4450585159e4a38640812f2ab40b0809704510b7655881810b160b743ef822f0e25154667f86fa89a305a42684543973e2ada284cd6b07c913164738e5085470a8c262850888ab2ad41d888fc82e711540b944df90de37e4702434186820842229ca6b09be09221e9c05109aa1f521e8c4d514dd085e6168550827734fc656821707a204ec1e94421956e1fdc4ea842084372eec22942198432086c0df45338b2e1672277cb7511ea361435844dd99ca33e2228c42f156510863ee8ab685db0ce417643f9889611344e642278102089c6b18c50878325dc5f643bb81062c621cdc19b018e341c6038aae8583341455442b5856a0b04561436d98122ada190c4d716d90c7e0f48aac86332ad443a862885c334dc6a642d191ea3542147ccff1ac90a1655c820d01b10a0e5bc853484f333bc67887250e562b1212ac255156501060208ab684db112c250423f8cee1a2a11bc6ab121507162eb865c832b106c55a87fd110224c20bcca7f05b104362938caf07a103261998b6c817b1354199883a80ff0ccc5b6404182d22c1c5bf87e2800f0a141418041017a2abc0038aab017e2acc11b84d502e229ba003c007155202b4555400782f22ae466e86a500163b5405e8d2b155e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce43968aaf13ce2ada07cc70d0f7e296c0bf81a70782251c312804d156a2acc26a8345188e31fc24f844b0842068c0bf8ab3034e13540268345093e112c55683c10c4a296c38687bf0e0e03e43dd890503ad068e5578a6b12de268c1c78a3f04222aaa0bfcab7009a2acc0d38c46809b296c4a386250f7e01341ed873716de22340d38aaf155617144538ab3156e0f040bf844b08ae1164556816d147e240c07c417f89aa138424f8a6f03da06c4556404d8e1a296c0bf872d034e29ac0d18ab7128e2acc55d821d14b6068c55b870d0f7e05fc3968ab3155a29ac54b8ab9128e189437f804d069607b4497870b0e1e13dc00388f7101228fc1cb86bd049101360268ab6843b25bc4d1821d069608dc5b487b90896125448180f8892b08bc5d94237956e251c24a838f0fee08dc2104495845e34ba10eca6b0e5a1c344d1896f14b61efc0d38ab315762ab426a89470c4a24cc63f844b08420e3c10e822f0b1619743b086450da21d6c2a5439794d61cb44a386250f7e28fc0eb824912ea1baa0bfca5b03462adc24a87350d062ab45578a9715722ad4559817f06921c3c3858397089619dc2cb89c8872f2acc1a484d5032608045578ab509c22aac0d88bf082ff2acc52d81a3156e125439a8683155a2abc54b8ab9156a0e5c499844b08ae05fc1d1835b01f2165e55582e703ad12560d18597155a2aac3128a5b128e0d2c4978ab7152e2ae45598aaf069213540d38ab50ffe2abc55b8a9715722acc0f6834909aa069c55a849503622fc23ffc4a7089635f417381d701f1165e0d18ab71566013455741d794fe2a0c4a386250a6506c60b881d70ffd013652d81a709aa2ab424f844b152e2ae44a3862500a61c2c3878599009a27240bf8a8314fe083400388f70362165a55dc0bd1559068e55a8ab3114e080439c860315720ec41d784450346257c55648a79566069c453895f15592a7639c8ab88b2f165c27a4a978e722a146414a5b95662ac426a80c91559021e043837490e32aac3c8887106b5292e1a2893286cf35e44ca41c5928e189455b81c50ff6295443a8a5b0afe219452581f2809b251c31287bf112a2a5c00386830696115c22c83db0b9601341b34a97985e2252548c49b13351c5e6f68716950f35cc6d049b59a3a26d2128c4d504a1294e1f4886c8e2f262c38b47938b421e4a519c74f157507e62228a32838b08740fc81c4949f2d541164a3f843a28fa525c44b0f710e161c28ab28f6b060c0c3818b0f6928b60038d5494431ff42048934941b2ab41ad891514d116363b7858c93f721e451a49ef955e34a439989ee93c30eac202843890432abc695862f1041266e6c18a77133526fe3178af2937718bc62a45c19a2a0f2a182c5c1060926de2258bec9153020445449b18026003c0cb871e914f111466746db914e2ae207acaa90db603d4078803f13a524de3b78d730b1a2dd40f143ef86961ff41f7892c919b233468a8c78926713545814911868a0e5a034c00700d124266f68910838b1efc0e2459580a616520bfc35f16b2202c484417b82f605dc485817e920f24b41a5898d15650c961928ab48daf37bc36b4817896e32da2f5ca630bd5170640b85c08a0714a4283850291f31bec6b88b751a59095e5578d1104ad23764a88cc090df304c558874f156521b66148ab290571c4444c4803999a1a9a12ec25d19a51f864618c4a8edf33744d8471793361c466fc8e008dd32aac2178af880572ab414d802a8dc32ac425a8c8d06c61ff45cc467f95620e0c483429383360a6c14944238336108a14fc443099e0ccc14f40c5955603145c9458d999a1f0214ac6ed0cfd00a60ec837500520702107c58d041d091e12382950edd1a9e3538cf919aa2c2410b458590563912298ca630dc10f2e6d08c5511d60e7631789d4864b102447c41c799f226b41fd41b3927624da06cc52317f9015e559805701b22abc3748531156a16141a58333064a2ac449e8aad02de1fec1a180d9155e133c555805712ee2ae44df897b136e21d40d9844b03361ee20d9c7e110061aac0d981c703622aa45988d75086622e4610839d0cde149c041887d07960aec1558b33153603d443687c90b291ba62f7890a8b2b014438845858896133c5818aac8a6314c44bb844b0c0e120c02b80d9155e17bc48583a317e21244556453192ee07fc55c40d988960c944bb805715562ab455c85310d262634558834b06920d0c0f6859501b213fc4478ab50a4e24f461088b9134a24cc57285848d07191444a458391ba1c743414325864a0d14559432588960c942678ab2864b2c0c556405793c2112c5568b0312ee25e44bd8ab300ae2ab4192819b06920d0c44f8aaa864b2ae41a4833315620d141a58aaf137e26ec2258b11064a160c1998ab1127a0d141a5892e8b072ad43e488951b2e2aa444887de864b1eac3d986e8850b001c14941759ac21a2a02bc057050a25dc559897b12f20c9443a8349068604c45728b11155616145564057850a25dc55c853115662df4225820d09fe149c0ba897715722acc2c18a7f150625dc55c820d00ad160e4c68aac82eb0c941a1833315621fec5568c69033605d43dc801307b6160c48586ab15510c9655c8ab3131a2ab202bcab312ee2ae4298844b09fe149c43a84f90c0e25e4556805707b609043ca4057923225e44bd8b110696) (q (ReplayFast.packedGroup 6 0x5aa22fc91512bd0f2e1e58aac865737b46fc8e0112a50b765558ab7155a12dc55a8ab315520b74221832b03360a6c5398b1506920d0c4de432b9102110c25b8a850c4a04c453942dd956e2ab45598c6913da1b4c5318aad156e2acc4d884b7156a2aa44b1857503360a6c4f08447170a341c145868d150a250445585a314f6227c0fe8a3906920664048862117f60d3c17787e712d2069422f82dd065612e44f9854113fd27b65568ab715662abc4f0c9b112c6111c21149dd83e20afc31d49ab818e2782272cd151a2e178400d886d19da139223eccdd08f9266e6c1899b0bc2006c6768c5492a734546218aa91af203440c585510d622dd452944e596ea1392099c1331555187e4f2882b0e9e286a309c1f10c3d11f668b85e10036062c6a28ced08fa31c46378b7516aa125a05ccd1518b62ab46948cdd1886333410b89531556200c68e8d33155e2aa45f180b913ba130c30948b19a020e3a374ceb50dd102e668a8ccd155a337410b88b1100634746998be30d8602e22c1c5830631254e66688b08797345462188031a3a34a46998cdd07962aa2482cd151886200c68e8d330a76117463c8aa915ae1bdc16885508c3f0a6c5b3439d95ae0e7437b42d994fa0b62066c1ad019a17da1e5c3cb0abe3154168c4c305a10fce5d28ea5113a14542a983f28bcb187c2f248f9956e2ab44d585e29163310c55488b11ae112ce766895284cb25dc56440b99a2a310c4018d1d1a662aa41328187031202e425942659a2a200c68e8d3319ba085c69688f904c912ce35884b284cb09941688be289b725dc26d48b193661bec47c81890d61184e68a8cdd17c6184c132485990b21452264cea9120a1d5c4f688b088f319d426484a6812f066c14d8523096e025c0cd829b02ce00ac0328478944f23d4261850893db197c766446f88de33340f547578cbe23f2359c6b10df5115622a857a88cf0a6c233446f93760f2a013cab70a462ab425b816705ee066c14d8c3f005606fc013877518ca26f4237875700ca2c121f9cea5156e3aa44828a270d6621341f980dc93572ab425a8523135630fc3ba46a1914638c44db89231c6a26746bc801b0a1118ce350863293cf23d467649b79c82228c72288dd12450f2e6948d33155e315439383ca93472ae453289a2930725dc4c149ad9572299462449a390f2170a4a9c8fd12a5260e523873314c627ea4a2c84d01b9243e45f890f10963b1476380dd091e2514426470794ca1c1a489ce450a4a17542a9891292eb115c22c80b70a7d16d605685b490bf39441f5885e8dd3325c32f86e88c9b39144378d5a847f08fc555864d15590cb6196896f87ba0f8c56146e9915e25d234ccab9150a1a62057caab015e1ba211fc23f156e25bc3e08445153925164b5894492df2ab411f8ab71566064c4af48ef9daa25ba19ac3fb135a0cd242fc7171bda228c7008399115e22a406e88710d663b3464b8ba5133a217c7298e4511de2912128c89b133a0e64128497591523b344b7c96f01b9243e45f890e9163212c458496f8d6621c24b6c84d01b90fce1f988bf11fa122475a49458a2a1acc7548a2692673aa447b492387322e94489c8af192e243e4258ecd11630374359884c90af215c765455b8ab622c2482c55b1d7d23f659388b091ef2c9c75f48dd9c963972451ce491145217e7248e5c8d831b0442f485b90b6217a42ec6c110b9002e005885c9197216c42e484b9dfe212a428ceff10a1213677f884c91533c0442548a79e022142438cf01109915260418548905b2a1455c402980522ab220bc41715711e4e3c98ab88b0723642c145318a622ae240bc21d15691ffe40b8ab68f8311144db47bb91522ad23c2c8dd15691a8e05f86a28b3b222c2ce45578e6a155a238c471156d07ae39a81ea8a4312f4290475b833a248a3a0ca9115651cd635387c083af2abc53581d6866b0cd467c41b392b606ca388c96d121d1c36306889c8e17060c6bc46b588b21ad234ccab914ca1a620d1caaf0e5a068a11fc23f1555174e1c18c90847f2ab411f8a97167e2ae211fcaab155a2acc5578cf717d220b42e98343047d1c1e2f788ca8dff060c28446eb8326257a27acaa90b1613d228ec4c10fc512ce37d8be28093012419f42a58966147420f82a48da3002c47e469d988a244a180ca7f06010ace25e82b28ca7194c6c146639bda19763888994898731c434e8c6e866f0cdc01e84c305ea344a27ac69d09e9194e56b8c7a8c3b35043548d3e8bc3008c010886c830706040c1886e831706240c5886e8037006400d886c8b2f2ae44bb8784892b35c46668216872f127c63f8617089610821a0c9ed156108fe10a823e83af075c5e28400860325143314251974a3c044c142378666094210ec93d063106c625381b114dd071643a8da4809b1894026415395722984624404d956601345568d5914b607143a0897102a62ae20f6caaf0e5a1df42f0822c838f064c556417f8f4a38d207ccce5038d013607c817f043a013455a80f903da2aaa10ecab91486298444989770c1d07b6559861d0b960f6c52d87bf1222069c5f5834107a2251c0718653041e31020bfcab3009a05fc55b41d7955e29ac4d141a38efe152a0bfc1a7188d03e652d80f90e6a19140bf830118ea2ab41d1804d0e722ae43968aaf15662444525845710e105fe0268ab501f2) (ReplayFast.packedGroup 6 0x128c1ff811d11822aac22c84570f22112c1a28aab085e29b4580834509aa2f04558847b155e064c63f87c90da6093c6da89cd09ee24640dd8aaf0f920d1441386470de2092c14d819b02d21b8c266866b04ea0b8a0ddc9d70e1e2e1c6158282823b2aa411280791882083c0dd8c1a81832aac034811912ae116422b87910bda2ab429083ab0a2610145588aa915660d142178625128e2e241ff836f018214ac2978bb7122a012c335811d0fd6230469a820f17a208921b7c06915660d14555811912ae116422b879107562e241ff8ab11552251c2028625089617b45368aad0a42144c011847b02e6135c14d819b0dc6133433584a3058e2b0c0a8822515ce01e40dd836f176d0b8e1638ac282e736d448c8aaf0da61f2455489cf1aa62de42f482470b0e17fc3b64119955a01a408c8d03155504660348aab15662ac4202802312ee2ab423d82e3180e0eac22c834508ae102c1ff879114c2148455786af02321d0c046829b03361ab437184cd09ae1afc3358677058e2b0c251817304e90b8e558802308f610140348aab15660d144bb8aad18ae301c08c424192ee2abc08c85eb0fe20b8c3f44173809606ec3f541199b6a24640b74069955610745568ab3131a0d0c0348173079101a6554802309062ad420e8aad15621014559898d10ea26944ad83430c4a251c48387fb08761c8c72081791c5e12e455580690482108a034c0230cbe378c29d8d15029e117466686a718f221ac5418df915663b547318ab1155e01a405c87c90da626246f687170c1a3804451899d174a159408c8c691565046675188fd115223bc76688f71d5214547228e35023235e463b860b10de18fc2a54483883a2ab42028aa91562251c31284b9089a144c303843d075e0ec45598915196a120c24844b9950a222c48344ab9bc62ac438b885f04a11076556819b080a2ac420e8429155510760cd800706160b24255819b000e0c2c1648513083a0b1455544ab89560b1455544ab80462ad43fd8aa9128e21d421d8ab3155e21ec0bc8b8b14d611ec312841d0da6246429388171022236425c8aaf0da62a0c3d9847d077a12ac2a544b9912a15ac32388b90ec912ae500863e883b2abc011847b155236d448c84ab09722abc5358aa9128e008c3d187b3127201ac112841d021512e644a86830c8e01aa255c02308f636d448c8aaf0da62acc5358aa90c4a251c23e88950d06191c4bd86b70a6a093c397838f0106162c5c8865888fb11ec6da8919155e1b4c535819b155218944a387a30f6614d423e8903071e0c9c3fb824f154e0b34485447d9552162c5c8881488530a6c0038796880b2ab415d8aaa87e718b455943cb89ae33121d3c5fd13990e962238ba686f32e1452443698ae210141fe42dd8e96224c3e642d188521502045cc5b1556310c29d8d1508ba2aa463c82e101160cd430e8d4284972abc1af8b790d9a152a0c7c01b0dfd04d609a870b0d4103466fc88eb14220342013c4d5034e009a05fc8631635022e29d8d1508ba31e417089e7066901a668a8c5b07f634746948d33155e310c29d845d18f22aac5548ad70dee0b4437d40299a2a316c1fd8d1d1a662aac621802918aa23ac0028ced11ea1bea02dc24b0b5100a61fd8d1d18862aa46998c5511d61874359402380462ae45598ab718d22ab2011c02300522adc55981a7176900a60118aad03262ab455b84b71566008c0c78a8515622aac05f8aaf155218940be878d1566135455582cb00a2145c0458069179a016c5eb8028831f008c0d380bf155e2acc0118aab156e1e340c7408b955601441a18795170a022a0c7c4d51492185c1a18b84817f2ab401180bf0e862acc55b87c10dd504260848378817f008c556818f15560b142fb8ab31556030c05f8023031e1c7c55b422f8d2a07c44fe416f955e1d0c55787c91159053e22e885c82932ac425a833305f60e0c1b4414798e231bc358869f0c65050671a84b88267014c38d41199bf202e46948ccd155a316c5558ab31a2a310c417832b08fa38da051caaf18b62aac69489051bf231ec01280a2818b05dc0b786230e09028e195866280472acc16e8023156e110c2678523155a025c61f82f7095607ec3ca4023804605ac55c402b9582009e3ca8616804b0f2c55740238a76345422e880318f221740128aaf1a522aac62d89050ab203143698a630046398c75a8ab705ba148c5598aa9155a23e40b58027017230fc0cd829b0aea378c68384df1bda0a2c2ef898b105625a422487950c4217ac3f381831bf238046bc802b117619746aa8e411ca6228c4ce8ed50266161405140c585ba23e455840a381460fac1f9402585ba0092051cea5174a325c1cc8ab71246243c0c38c0a8057251c445862510aa1f02012cab70a462ab40138c3f05ee184c555402385ba2adc0118ab903fe2bf2011cab71252111c22480cb1656112c4a98aaf0da6298c559834505ba148c55688f902ce30fc0cd829b1a0e1dd4310802b0f9e06fc14585df0a6a1f9c0128269139633d404682390e262aac117842f0b760464062814f0146050451481471802052401183a7074924a64b48ab28bcb24a431185e492d32adc4b18aac92a72ab46038aaa8a830ffc1fe44b99c8a0fca09ac65d1146248c4db813513390b7616e8ab902d72adc2228aad0ffe2a2408a84b702ce143c0ff819b0536))) (q (q (ReplayFast.packedGroup 6 0x3a8c437838f000a07b455b8b511556166455681c7009a09d4116801308b206c20f6ccdd042e24dc128880915622adc3fb806903e62aa44a3803b16a22a0c53f81ed0f7e112c1fc8421050e172c446824118c2211445e8818850f2ac455b806903e62aa44a3845708b22aac2cc868f0f7e042c1d18c990ade0d6c04186a284a32ac455480690d1e00ec0f98a850c0e39046f1853b16a23334353886110ba2ce44358809155a251c5418a7f03da197c75a8ed51cc60a1c6f1853b199a1a9c430885d167221ac55887f71552197c76a8e63052e2dbc6958df91a6621fc306862f0ca6094214bc349068616645548ab1155a1a3c08582cd09c2065c20b428798ae30d43698d2b1a6637e443f860d04a218bc329424b88f62aa44a387bf0ba2326463a8b590b8a042a11ecaa91562251c2c5824b047908b623d834b0f2a0f6c08585871291074655b8a8314fe2aa45588947155e1cb45358b6f0b321afc0e886450216118c5b485870ec1083e559806915622adc554868f007607cc542844d0c0e29b43488aaf0e5a048c5568a8314fe2d444a387bf131a0d2c11e838f0fee07465578b6f0e5a2ac42cc810b0d7e118c635405b83e600ec5428ab300b6111455684b7039a317c270405b83e600ec5428ab303a22ac455b8aa900d21a3c1d5822d156e01a40f981d100762ac4554868f075611cc2cc8aad068a2aac4a386250f7e112c22c845708161e444928917123e11ec11e805b071e093c53684fd078a35ec33b891507462ca43f5820f06bd08b62898500841f083c120405b845a0ae402d4275838e13541cb41ed8a662aa20e8cab303e601a45578ab700762ac413a81d1155a1f2423e41d1868a2ac45548625155610bc4a387bf038e13544888051093e0e5c22b879103a22494164823d03da0e3a13ac7d91559092e120864483e72ab415d8aaa836313540d841a18cbe3ad46f18ded131620ac6fc84aa807700ec5594123955e17a43be8510815729ac36987c9049100ee5568c69015601a401d8a97156d02ae5568c69156209d4034803b15521efc4a885d7156e29543fd80ab156209d455b87fb00d2295401d8aa90f7e25442eb868f0c4a2a8443a8baf0afe21942258956815718942d98aa1112a21d441f88350c1207cc33c403b955a31a4034803b01562aa45588ab702462aac15f819b050e0b8a091cd9b155500ee055827500d22ac40918aa915560afc43a8d9d11aa030c56a8c690cee0d2c55b8b030d1e0efc01d41238156366c55540ab955a2abc03480ab04ea260c6348ab6815702ac55b8c691559032e6218803155216346b98c7118de2dd434b8d2c815701a413a8aa9156225442eb8875175e1fec5578b6f015609d443a8ab10ff62aa40348a550c122abc5b7868f12a2175c1d58afd02462bf41d5834515621fec52a8951124e2aac35c842f078e032c27d823508961c42091caad033611ec1258aab0ada2c5406581a106c102ae55580ab0c4a0aec55640ab925e2a340918131104a191445b88b9116a1cc4200890b0156270c2bf819d18fe0fda065caad03360d143dc8c7f08b2115c1a780cb07860ff213ac2b505b20a5c5548ab104ea01a4556819b0b920b8a15ac2b5156d0b8e4a386431486222c062873b15950b6616c8ab7088a258c55642d985b22ab415d8aaa85b32ad414b8ab104ea01a42cc8aa90c4a1efc5568947112a1a0c1a587370b9622341208c610b8a2a8441c8781106a232446388b91206066c40c83f9071e181c60186c918690b4632f8ab6856b2684556423d956208f4554429795560a5c15d8aac852f2abc0348aa904ea18943df8ab106b21bb45b78682850705cc5d2427584ea2aac15a82d900d22a5c5568aab04ea0d1455a83ab052e10b400386b903360b44203828285b32adc6348aac856b321455642838cd60a0a14bc5050a5613f2141c2b5052e2b0a13ac06904ea2abc3998aad18d21e3a11ec58b047a253c4004275955a2ad457e8ab700d22ac45548aab0576092e55787bf0c4a16646da83590dde042a120caa90b9617620ebccf113ea1bd43f341d195562abc396847f03ae293c27a838e8377211c2e741738f122372060ce41114501a60608069155a1f64559411d8536066c3cb41198d522822060c06901820d1455940c1955a01a45558d0300d22aac5568c07018204642028aad1c82047422584451d462ac40118aaf14d62ad43918e2f1bc614ec68a814f08ba200c63c886b18b62aac69489051312183444d8db51bf22aa44a887fb1daa189423d8875123205cc21d80b909ae37b438b819b1c02267463f85530d561ba45bc810b0baa01ac326411d95622ab420280691556030408c8aaf0da61f2455a80231b6a29ac559842f155225443fd8b0318ae134c27b880d101624642ca846b134e0dfc08e83b7076a0ecc21d8d390c96161c0e889d2823b101455787c9155a315c6da802314d61b4c27b880b123211ac5598aa915622ad44a887fb0c4a073427d84f902e6141c29c890b0a7a0744631830d07220c1c1a74119804603045548ab1156a21e43c2808312a21fec5208629080a0b645558069155a23646038a6112ee2abc35782410e861b4c45d8a0318ae1afc4e385fd09ce1e1c11240c195662ab40608193155601a408c895708b2115c3c885ed0a420eac28984051562008c55483450c4a13544a38b890cd6) (ReplayFast.packedGroup 6 0x3e216ececf10a10b667678b46859b3b3c36c42b99d9a214215acecd114d0a5e7668b46850f3aac75c42759d52234a136ced5115109ae76a884a84cb279445142519132228a120c60d114508f644c889c846b1e944ca422d9af238da0e9c44b094104ce16481d30265086e4b18ab2836306c423740ab8e5a02aa107c1f10851016e0d8805a83e7193c60d414982922cd20e8c4cf0795071616e8ab88377298418441b9866e2ac20d8c8030ed1068651b8a591469053e26784a48297083c5d241418df2157a08ec8b11569028e22680a281f72ae451b8a590f59034617c832c81972ae43998ce081872ae452387331345025e04b8aac818335144f140a386662ffa024c0c3009100ae2fb80c3113d00160028ab2804f02342ee4005955a00ac00280a3041a009c10080c100560014051820d04022ea2060cab712c6112c0a940a3800a07fc557802b004e001410089ad01a2112c4b18ab6805700ac0ff8004805700ac0f8800480572ab46668e3115622ae401380a3155e06c454080c114f6001410085750b4e29940dd802b09ae09a40a08de31bf22a146aa853b09aa200c43088cd1ac231ec6c18d290e9a1b042aa887f0c1a048c68c8cdd1c823ad40348ea51daa316c5558e63042e07cc0658ec516ba1b2c08e402b818200144d88963088e07f401540e3957225dc31340d1804e01a455740c19572009c55b8a43000a08044bb8a610b45028e0518ab7018200141008ccf12c62ab2060c00503e22ab40138aaf01462adc5548ab11556031c55c8a651116251c1a280050402066c5ef84b712c6185c2b98c4f09ae1b4c2f285f705921dcc3a98027000a08043b981a10fcd028e55c802714860014100897714c2168a045c4d709aa267a02dc5c103ba2ab2026caaf14d614d426b84d5134e27ac4818326807739047298d3c804f00140ff80270046001467b81f1155d009e559800503fe2ae4100802303e22abc5328de303fa07ec55580d11cc6009c0028201004607fc55c81f1155e299401d8de3000a008c0fe81ff157207c40fd8aab01a2355468a805b1a52398c520804d03362ab2026cdf910063474699853b08ba31e46b08c7b1c62266c0a78555131218340608cdd099e1e5476a85f91526127c7518bbd0732012c59e804d155a06e46778494807725dc2d1402792ee2ea42d1802703362ab2013ce3118b62abc3698ab9004625dc32f8eb51bf21e5476a8d290a7634540a78d550aaa028c7188c5b1bf21e5476a8c430a7634540a78d550aaa292426a8027165e0de404584a31d46038c6b083d30e7a262421880fb029618347208c6f00760cd45568d1d097a34cc1358c548147028c4828025131231ec195861f1c6a26dc7518621132e27220d4cab9038a1f32068caab000a080401181ff157207c45578a6511162aa455889471a5214ec68a814f1bc635542aa845d018e10bc5e7880318f235844c481a9040207fc0fe81f1155e2ae4532888b03f61e54267822d156207fc55c81fb03fa10bc10084cf03a2031c3ca894703e22abc5868a3d146e2dfc3e68a81122e24940688ac1137a1a1c14583a300962cf44ac880d0e0e23441bd821b06be19cc43486cd0f062b32116c5a308962c0c55641a992ee2ea426d85a318b6028c7188a7b15022494012860d065638d40d4819b155906a60f88aaf0da607fc55c897714ca2c34100828b159a06a426b8bfb0fce26444c98234835307c455786d303fe2ae453282010a6a2ac44bb824f0cbe3ad40fd81fd0f2a3b5430b8c7f093e3a8c0d48b87198a1e0c50084c51c8208f20d4c37b0e7a012c07189bc81a3133c2278b031559016e597844f06f1013675180d11c6a3904026805b1c8a187442c40058352001455c822d00461ce455b8ccf1566258c556422d956200140d48241155218944a3822c848306a40028cf70481092e1328ab884832ab45558c07155d074600081d1112d08f644d8912845b2ae444588550781083e284899c809b37e47208c9301a238d402641f398861a9c10b8d731a6639044518aa90076248c5f1899d144e20720f6cab914c225dc52088790c1d07464068686838f031438041c596fe170a026ce451d46013402d8d17031e14520ddc44312c5016e0b9805a83632ae42ba854e83532ab4555819b05362c520d0c7591541050655786d3030635bc3e38bda826b1cd4699411d9bc638c438b8ded1d4a2ac4700803b1d8a3b1c247896b0b7a26746bc8140807731ec7188ded0e2e00ea034cab9148609b202dcba5099101367518ab71c6e05cc7228ba5099214545ca81ba8077380409a4005800a2ab46348ab2800b001430e8aa900d207cc01d8de31562310c29d8ab71d461af43478a851daa2ab44d98205199a1a44353886113ae2acc42e8aab18b60134303852f0a56390402d83ab07620ebc73189150f7213840d884b1097a33743ce87350aae2ce456b886b131206842ab8c55145a04720d0c1a11c6229543e5405b83e601a45588ab715521a3c01d8a85009a144c27d404d800a07cc034820508ae11645558423155900165598ab100d207cc01d8b51000a01345428603075e0ec4222845f1559013655489470f7e2ad42eb887515422ab42be81a8800b07cc01d8b5100d22ac455b859904962acc5548ab100d2016c55b81f30f7e00ec5a8820f0b3208f40e28e310c6a310c6668c5b03a2)) (q (ReplayFast.packedGroup 6 0x68e55681a300d22ae40618aaf0e5a2ad411f8611042a028c5594215955e1f243698a6b15660ccc60a8321089613dc2ae885283472ae455b844500d23054559407780ee109c07f80f6824717a43b6404582520112061cab90186115c22c80b718ba2ab2061c069155a3054559404580720e2402240ab8cbe0a5a034cab100d2048c55a81a3015622040618ab711061fec556819b042a209c32286db11ca150c0528d30842b085455880ab01862adc0918ab51106068c0348295169218e45964215955e048c05580c3155a2ac455b8883156a22040d18069169618e45558b3f0db5030e0d180ab02462ad4440806901862aac5df8b3f1559030e0918ab500d22abc0618ab318d22ab2055cab901562ab459f8aaa81572ac410a81a300d202aa10acab3157211144b18aac8347048c55a80690346030c5558a99155d068e55580ad078e2ab209acdb7066d048e09181350e72068c6678aad152e2adc4b18ab2840b2adc25b8167103e276a0d1c13502462a5c55b8ab318d22ab209acaab15322acc034813515562abc0568123155a153c4bb819b14c2222c39985c317d22abc39982f70eba314c1484135826a2ab459f8aaa826b048c0348aaf0e66320c55b844504362ab2091c12315722ab459f8aaa8247048c55c8069156202ac10a8aac81572abc535872d0d7e1b4c0048db50f92081455b847b0602166448c864502162c441ac892f086e1d4c3a8893b0156068c3fb89f706d904ce1a583f282472aac0568ab9078e2ab2042cc5b199a04d2034c085150a01a45568219015a2aaa042c069155a2ae459f8aaa80d32abc55682871562066c0348ab514aa021443a8123156a2ac449e87fb14aa0c6446c8875010a04cc10984c113ee27e4559819b155e0a84270845708b202dc3698a6b05160484555877317d21dfc541897482472ae434c80cb0e6629942258981024609c43dc8ab2842b111410d421395622ad43fd8a5504e2268435d836c827b3ad432f82e2824308043d9866080d32abc0908069050d04860908ab282472abc36382b918390486556819b02422a1450f8a23050e2a0453d82a11562048c4c68349068614dc58a8aaa82472abc399823f0246066c65e87b912e20a84369894d155602b458a8be912020a2c566853f042608545e5877908c60d0c5378c5717f617ac11c890d0bfa231c45d880682432ab40908133840a0f1c0568aaa82432acc124844d155a0acc0cd82a1131a13841a48343096214dc3038a6d0a5a14a41408a7f0f561edc5418007027a2aac15b812b08f20fc421581210daa04ca140cb151555092655786d305020a1c558832916a21eac3d987b70b3211ec5358db506be2e5c1248645086d0ca655682bb15550a0655983c915061edc3d58a7f08962ab4159819b09c2001c2588329131a133c1a48343050204f43038a6d0a5a14a455584cd025611e41f8842b02421b54099432987922a0c3db87b30f5629fc5a88aaf050e2ac4369897b14d636d42a58123121619142318437071e114c40484811402238c0d1413389221f7a090caab09c6068c04681210b2a0ca409943c9955a066c15081ff162a2aaa1e3c1ff0cc10f162678a6e84e32ac455a8883184224f43fd827085030854109828114dd021652a893d0ff60212195ca9915550b762c98c1e85731dec14e8acc850f2acc55b82dd156e0a1c54282b915590b7655c8c6915590ae6150819b12c626c430a8447016d0a1e559828715722adc6348aac850f2acc1438ab718d22ab2143cab3155e29943998a85156e1b4c55580ad155a0a840cd8963159a1d7414342af974a0e6415c428788963282071c0e31571060e1b789331d6a122416e414b9b5e159c38240e39486038a065cab914ca032a00dcc7b0e82284412082830732006c0c1814b057107e66c18df918f5054e0fc8ab515562ab41c88153050e2aba0fcc00515562acc1998aad03fe2ad443a8aa91282175c002819b06420aec0fc82af0c4a2a820fccaa9156a175c002819b186207e454a844b06550e460f8819b041e0cd2142c29b03360a1431d428384a20e646ad82830571054e002819b02a60ccc5594153800a2e9c1c88152855f0abc3df8b1486570cac55b4153957200144788bc902a50efe55c8a6107360efa1e1c445174d05663ba891502b10cd614d819b16290ae664b88fd05710a1e0348ab684eb24cc13a82868283310c5548c55066a0f640a04391872211245c243a59ab60e5e1968c9287230e9400242d1848239144ce83990a2a175449982d085bb156c15cc29705722512168c39707223ad424482d0859b1efc5dc4287850e22fc16e82cd07e90dbe6c088bf04d60dbc1fa43918ab60e421dfc005067612fc55c819b10f2074c3e943979b0222fc13580dd06df213416cc29705b20dbc505439184d60a5c4b642cd909a0b34764836f10ad06fe0b481be86f7112c4bb895c86f3325c14b41bf853606fa1b7c65f1d49002e352800a86c3200c43b4337950e0cd64dd89d511d50cb62f0801b19d908b6720822c861326740b98723061108b611681731c8a158a004c96100110cae55a8a55198a160213aceb504ea1224259430d8dae05fa11ec72304790c267188d5a85c72e942b288af04da0b8c06e42519c820942183cad70e4e0e72171cc97052e21c2156cd1503622ab2058c419055a02c207cc76f11f6) (ReplayFast.packedGroup 6 0x63454f85df15c631546b0878b049a0f9c26f8de3092e37e404a4255950a2abc532819b0542105408685a304022c5455541cd8336349455541879566005c00880c3155506162238a3a82cb003400a88a082a32ab4459844712c504f61b38eb50cbe0a0a083cab51c5e1c8c09e40e387aa283c0338a78818f098408c8aae80e72aac556807302a2041c559407380e60aec5564073830e2ab40c2815101c6008c0b282a703fe001419d80c7180e0a4c0398321155e36d416487f2830f340c556418582a200144d58ab282cb05440028ab513562aca0aac145155e21d42f484f082a305441a28ab282a32ab422881ff018e0a4c163819b099a05540c3806903fe0554556819b018e133414982c70552059455b8c07155e11441fe840314ba2ad41b9818508b2115c28384fd02a22e34559807502d9061e5fb866b1565061625084fb0a0e19d20b2c155030e05540ff8445039a06140b2418795621514559418580d207fc14e8aad02d6059c61b4165955a055403481ff088a073414e81ef096e277c55a82c310f22c3a0aac3b3076a2b040aa415f956a125c43688df0532204c2938c8e81332adc04c816508e105560aa82d5156505560aa8345156505565598155055e01a46928aaf018e2d941628b4f1b6a055416483ab156a0ed41db83b3156224f40af8a6b0da6116460189a7123205ac17282d682bf057c0c3816b15622abc5358db50da60eac55a83b507661fec481845904ca300c6ae82550c9625e437786710099057e5578a6b0da62ad403481ff053a15fc0af8ab70ff619bc3148083048e149c111838f0cf2240c03682e9180627120afc00f155e01a40ff829d0a1e057c138864f010606144b28119024505562c78ab3068e2ab2071caab01c62ab41a58ab302aa18b40638023000a31746038321155e36d45358abd042901ce55980c7000a31740518c0700e506060c0811c82ab066c55640a1814205440aa8ac285b72ae45328c18859b2ae46c386c485732ac419984bf045d0926557862f1a56345447d845d11e60922159c1ab03f60acc14e8b1515550ad655c874314ca220454281a8856707b455a42af955a12fc30242958402149c2d14291866623c2145cbbd07890a1e034802a85032ac46f2874f0fa221fa138c9bd15de0d6a132cbad0f7109464a380f081bf02b406f424987f626d2076c92b144203b211fc06903f620ea04dcaad02c2066c29187cf0136088211ac12d082a03da10dca850fb506f60fd8c3883472adc55887fb0f5d0646302857a83132ab425f803d037905fe55684b70085027e55987170666378a04cc099013d008e0158022822b2a2408a87fe820f001419d817f020d01ce55a8aa912822abc3e486d314d636d40158ab3000a0cec011811d12062ab425f8073089625e44908c571606013427b8719064e287416d834f063a069445d831880e700ac0118903085e001419d807313960ddc103821b18ad047655a8875155225040158023030e062408e40738056008c481800506761b7c4e683e9198a07444068c570e7a115c2b480730b59041e0028c5f1985038e002833b1566041c21785fb1ab22c04556845708b206446bb879106b6163c21c807303b20d5a015cab30056038c55682bb1555054e6c18d5b0345038e0028aad097e2aa431287bf01c600ac199869302a62ab41c88aaa82a72abc5338db50da629ac1ac872d0f920b343b98c170eb6202c3b140e3955a00ac55582bb15562ab4002802b017a1a4c19987b30f6e1eac61883210722112c429402b955608d40158201066a2ab2015c0e3046a2ae40a98a61047e168c3ae8249155a066c17b802a84930b2415f8a9e847f2ae42ba8aac846b08d40028ab911162a142cb82310896178c556423595721ce45308a311569082e55682ab007a24720d1c25102e6068a0cfc95f033e082a108cd690421084e6fc874084230d9c68d8234841b26745d28c97052e21c406e82b5115e0e641288a7704c9082e4d8850c82bb1c5c508899d1ab62e94722851502b9062e6fc8d5e82ff116434040c19a522abc6ad817f0bc2062c0604009950600220aec5651b02156c0ae41a387322e944578c9702bb09b414b887101b90386029815c819735a41868d1b1ab501a610686d300d22acc1a280bb14d6032c1f4877b155a0a840cd89e90e5a1afc057811115560dd453a8b3f0f2e18c455c820b0e3e1ed2065c20d14d61b4c0348ab3068a02ec0658ab91556084455a8875155a0a840cd87d918d22cfc1458ab709c6295407085e903460d1453a86b5098d068e558893d0c5222ec27b84d718fe084a065c06915660d14106873315562ab453a8575019631a44d889ad0471032e106819b047e01a405d82a105162acc2ba888b0e661b4c1a28ab701961f6459f82110b62152c55a8249042a068a124cab1014a24f43dc85c70eaa180211cc0c3156908361068aaf155a2cfc555420d841a2acc5568ab90aea1ce45f6420d80d22abc05d82191559030e2b88c6c812b31ec5088e4106ce0c2412882ae80d301a406180948347066c65e8c14818701a40618ab31572028c55640c39556030c0d180691566012c55c82e70cee08345d5801717e1012e0258866818701a4559823f01862abc6da872d04720854556423995722adc6348aac8347068c55c8aad167e2aaa10dc04b0ced04f641984350279)))) (q (q (q (ReplayFast.packedGroup 6 0x19a2053c07f155a066c05380d1156600b455540a7955a066c03f84bf0c0a018c05980a7016d034606883331565034603180d10f562a1455c87b7155a01fc09081dd18622db454a844b09ae214c59f8aaa81a32ab40cd807f097e1814031816517ba029e0c88024812b086c55c407f955a0014559833300fe112c618407f80fe0e44555407f955e018c6788cef1566029c03f802314322894633810c80ff29ac369800506660c840f481e5004601fc54a84d3012a0bbc55a8d45016204f2053ca6b0da600145598333064227d40cd8023157207fc3f28285168a034408e406393ea2ab403180a7155200140118ab316860ccc05181ff0642044c142894115560b241c882bb155e329c3698a6b01a205545a241458ebe088429382010b85029e0538ab281db02b46928d07155d029e5568063014e07fc0e381ff0aea2ae2053c16300d2018c55689b313ea3624677816f01da05ac14282c903062aac59f82bb155e029c039819b014611345588265127a1fec48381330319029e3698145155a2cfc55786d3057601cc034816b00c60a6c4d989f51b1624f43fd8b0f014e2abc36987b10f5218dc31c85351842242c13140a7925a191c35f85350eca09bc696838f011a358c09387f5014d051655884bf007a0ccc0898321168a0f840a282471b3e1d9a0c6c7a90ca9060e076806902d605bc0b18aad00c633c467787250e5626cc4fa8aab149a294459f82dd155d03b60b78aad033601a414d818d01da018c0b1869a81db2adc0b38a690306149c625806501d9060e0318aad03360a6c55b8cab156224f44d98d890b7a378c1388e2f1d4a398c55c8163161201a468a86a5001627d432d8d8b0b861eb43ee82d31aaa15540c1893d104a209c121858083072a2c1228aab18b6297c54c80f9155e34a463c89ef1aa2358462a898903f21c341cc81831926154462280c50c7a22120c1ce63061a14945d281830a2a211c6fc8d1683073a940c18ab6831b2ab40b7819b17a606345578d251555063655c857505b505be43a806282c729845568ab915562cfc5358aae81db1dd410240a1831a2ae2031cab5155a018c0028ab302c6018c0768aad014103b655680ed04022abc3a1819b05362c545554163957207fc14280d114da25f40cc8aaa81a32ab4002802306662ae4089832101460a8c0f28cf119de0c7c4d989f51b121b7c1f081e30ad203443698aaf07222aaa068c4f7139220344ec80d102c6134c1c0413d89ee2fec40689d901a1044e2258c30821b0aec55540ed80462acc0028aad014225dc5308333027a2ab455786d31556222c0d480a305760c840eb816e81430e44555406380c6028455c80ed111608aa076c2711569018e0508ab900c62ad40408069155a0a6c6788cef0e4a1cac0f78ab7021a149c0768ab90812106c558888b04d20a52076cc0501da0932086cab911161b12076cc0502260432050c063156a01a4556829b19e233bc392831f0e5607fc5ea8255035e106c20f84150ffa2ac403481ff03de2adc14d8d6304d201cc23d837b0a2607fc62e830b0f520284497859d09fa209c3ee89310bce068451e859280c701a455a8aad111e09c411580630a260ebc1d88ab3159e2aaa031cab519de33c43958725155a0a6c0408271111e08ac1458ab912ee01a46c486c5059a298407d8527147a30dc05b8c0d036a06dc031839b1555018e14a8593156203b420d834b01ee018c3b34295957208ac3628a3d12ee03ec2c987810f52119a145cab90336223c07e80e70d8a30dc0db84a0845707fc1158ab884e302040348aad05362adc17b8523037a30fc5064269815a2aaa12acab50a2602043dd83d50226093603381e2845708040f8818d0351087608987ba839b28dc55c41c7957208040f8868d031b2994557418791162ae20c2c88b0d8904f60ee8aac82770f842f989a8826b0a742da40d595722aa44bb847b1116071a045caad004b004400a801b157219dc00b819b0fbe0a6c0ff8ab5004a01a40c28c311606331c0458ab307a20a1406a8a7f15061edc1648ab515622adc3fd84d70022005455c867710ea2e2c3fc80d309d6116c1b6821d151e0a640b488d911b608ac1de8233155d035655c819b189a2aaa012c017002a11b4002401b802e00545428185156e00940cd801b1a4a2aaa012c00508da115c04a8005156a02c47188b6d09ae005c00a846d01fa035422b802b1a2a310c29d845d14c2061455b8977152a2aa4751819b1aaa00446628aab07220cd45578d29040209a42d18ab31bf21ac462d85270cd61f0c26984d50e9e009440189050276398c2a8849b04121a2c6498d6902790256542829b14c2066c5bd8a2b04022c54555408b802e005449e8c2515620354236401b955e2aac5428a65030a2adc00d8ab516f602b415d81211455006e04a8b0309ae2a1400b801508da378c0c38e6300d234540c28ea3156e066c6aa8b7b00222aac62d8ab3015a0aec2d587db120223ec3b7828b02422abc66e82c908ba31e41048eb51c8206340458a650da6358432f89771bf238c44c481d70036333409a4095830e398c542861b00d2020468a81851d462adc0cd8d5516f6004400a844b08ae035407e8bbd15a63ad432f8ab30cd607345578d2914ca09545558c5b015a0cd43ed890113820b1c47d876f02420a541648ac3195a117463c820912e6) (ReplayFast.packedGroup 6 0x21340328870820f019408341e594ca2ae20f1c06504190576032815c82a701940a941dd80ca09b20ebc06509f9074e3208ab8838f0eec55c404180822ae20dcc88b157106560ca8ab8836f123455c41b580ca10f20d8cd0d157106be16f8ab88347341c55c41a199122ae20ceccb1157106466578ab8831b30dc55c4185984e2ae20c1c06517e105fe25d8ab882fb01945db416f82fa2ae20b1ca8b1571055e5a48ab882ab225c55c413d82ae2ae2096c643157104ae2ed8ab8824b2e0455c411d92fe2ae208ac9851571044e3a28ab8821f1d1c55c410d8e962ae2079c881157103be4bb8ab881db28f455c40e980ca13ea071c987157103863a48ab88183356c05740bb95721d2c4438aec816f07b401140b59a2a06c45088ccd018102be72087231a79029e59988e080cb2aac55680651566029c05e8004814f2b7c032408f843a0f52045cbe9166605b46bb842680cb0194011806902d5019655680a703fe023c55681ff014e2abc05a8aad155601cc44580810536029442781ff1ac6144c448819b014e02b419a84cd01da0a4c45587a900ca0b1c558878115662fa42b780b7089a022c28180af02662f0a057c0af0cea29c437e83ef01c62b4205bc96112b6222c5578a6512ee1abc35f825f118e1e1c51e83a6816b2ad41b983351555023e0028ab3011e0cd455540af825a03ca053caab057e07fc1428aac814b01a4015408b9566022c1a5898d1559022e045806902d601cc0528ab101162aac0538b4b0c7218dc5968aaf167e2ab2053caab03fe0cd455640a59566028c556408b800a2acc0518aac80cb2acc55582bf058a022c55a851304ee09fc0ff808f00d2106c0328aad083600f403b8ace811f2abc3a180231b6a2ab4051821481172acc199827d150a0f0c55b808b155e0afc555408b948229943a1829113f50196274808e80c72ae42d08bc680631894195401b80c601940cd8bd303f607f40458aab014a018c032819b17a607ec0fe88e900e62ae42768aaf14ca02ec68381e7035228ac00d8ab516c602040188a56814b2adc25b834d02da2aca045c07311162ae2018c031053a10245ce81011555018e555806300e62ae2031c073015e018c55b82b5180e2aba031c4b700e6038404580a515662984057807303da038425b808b00c502965578a8514ca029460c4063816a02dc0538062815f019455a80af09e62aca057cab5150a0384045806501d20ea41d680ef078208045598be9015d03be045891500ca2adc25b84690f821282074cab500ca022c6368ab281c3222c0398ab8815f2d0c166823880c7019439c82ab04022adc0318ad9015d02de0328ab9016a1ce4155874b0e9208045f48a6111162a14045819701862ad434d8ab700c602bc56c8527118626142d08b1100ca233c55a819d055632741ba808300ea0fa448a81b9127a2fcc2c040b5957229842ba8c3c814b066c0e9408b868a2aca036c2ab032619f424c405995722a14010c1851571007e00c801f00420162032c065004601cc55c83c107362aaa032cab3000a0cec011829b033601cc55c888b15562c5465d822b011626f2031c06d00ca018c011406d804618c455b84b702ce13b42078115024a01fc55c85270a4614645428ab5166e21d43a4874b0c8a2acc1a2806d014a11dc245810f178e2aac2d08985085e1cf431c837f09a62464029812b1292246c01f817f01de24541f6833c814f074c46140a59566008c276811515722a1455b807f0a462ad443a852705e212dc0368915178e0d140e9407f956e12dc0b3880f13b501b60118069156e008c276806300ca045455c888b14c202d403a81f507b62a1425b83450cfe059c20780d918962ad46548519118624f43a485a1130a191431c8aab0ada1c245f783ed0b1212a44a484cb01c1019601184ed156e112c2228775157207d45428a61111608c43f04063956e06b45344061955a01fc030800d001e0044559816d155501860318061150a2ae40ff807f00d21eac3d98aad00ca01d40368225014e2ab40318061150a2ae403f80a5167e2aaa052c06300c22a1455c81ff00fe01a40328075155a01b411287b3014a2aba053cd2d181e09cc55786d30a950296535877080db01fc0318061150a2ae4034816b150629fc6788cef0e4a029c55885270a262ad449e87fb00d901960318061150a2ae40ff807f00d205ac556819b150629fc3d98cf119de1c940538ab1053a2acc33b84e1050a06dc5ea8ab5127a1fec032852700d90196114806509fe169453682330ee101b62c18ab480c3018455c8aad05762aaa030c07f155a066c08680b701d22acc08980b7089601fc0528ab504e20a740fd806d186e0182089c16d155503a6556806301d2009205bcab300fe029455a827112ee33bc556819b09c206dc03f80a5156a02045568063033604344fa829d00d2362c0308527142e284c11f8bfd04421e54557801b0da609bc05b8acc80c3029455a806100fe044c0568aaa80c301fc556819b00d233bc65e8ab300c22f52052caad00c6066c5bd80a7156201fc0348cef127a0294556819b021a01fc534871f1565029655b811d14821fec55980a5143e288c2708265036e2f540d18cb10c5204cc1918d18823b2adc4bb8ab7148201fc08980ad1555044e0318aad00fe08640908aaf14ca168a086c07f00260592068cab50ade)) (q (ReplayFast.packedGroup 6 0x1b3c5fd821f13a2265c3e286dc817f2aac01b80b8811b2acc01380bd02d6015c5578db516f20852045c26900df01cc7318ea30732067c1398ba480d7250c49e814880af2cfc555403783ee0afc1424027955600140138b3f1559009e55680370f561ecc002805710ea2ad4013806a80af36d4003819b006e0c2c16381ff099a2abc0528d15000a2b7c352800b0f6e1eac3d98de3156205ac23d86d30bba316c046876f18f221ac0358ab5127a2acc6fc824d17d201344c48c7b00ae01cc55a8ab318d23a8c0b58e630a4e141c2858c21072a22e472082a7020d015e02b808300ea19bc33b88b9134a127a02bc073006e2ac400287ab0f661774046806b156a2acc6348ea31bf2378c557816b049a31ec0528d1515be002c3528c5b0ede31e4435898917161b4c2a58a6b08f61edc14e81ff150629fc5a88e630422088c54d89390f0e05a42de817b1c820d7c3228107086e164402b89f7022d01ae0ff80a50a26020440d8ab3052a0a2a01bc005156205ac0528aad00d62ad4289889103fe001c3d4819b06160b2407a8aaf155600dc5558aad00e602940358ab5000a020407a8aaf000e066c18587a911220aac558888d026e115c3698ab3017e022c39f864701fe1a0c078892e806f2acc5f4856f02fa29ac1ed806f006e02345fc847b104e09aa07ac005167e2aaa05fc0a511222fa42b78513011635dc04681d714da1d92035c06b155a01cc0028ab115562acc5f480a5112215bc289893d10ea07fc59f87a901fa08640be8aaf151a24bc0b4844b07b61b4c41286470de101ae0028aab155a2cfc0398e6300d62e947178c5b05220014555824d04e637e46f18c7b199a00146c18213065a02fc0528d151a5225cc4cc8108817f2b7c66e406b80d638bc0528d1518b623ec22e885d1bc60a4463c886b0e46001412689891c8220ca035c0731cc60c0c0358aad156631a40cf406b800a2aac55680f5000a2aac5568b3f055238bc5568d29017e2ac414b816b0f9218dc31c82ad08f61b4c535810b16f214d403540f5967e2aba05fc073014a34543128c45000a2ac45558a5f18b62acc2a8829112e628142268e2f1bf224f443a8de302d61e840cd80bf089a2ac40b587fb127a21d400280a5055607fc0cd815f0266099403d812701e902fe6ad813304ca28444b38935068221245f1896112b602fc4aa42af9556297c62d8ccd08810ab631b863902d61bb408542a980e62ac449e8875120e2ab213fcd15061a09fc6ad418f8612063c4ce40dd9b0222fc16c80dc848320cc12083e50e2e0f6462a42a7934a263214bc0731bf22acc0028de302d6029468a8e630cbe2ab46668c5b049a11841fd8c7b08ba217463c8d8310d605cc43f8ba504d20c0c057855b01ba0a5c4998c691d450a8e14a845e8543066c10742999bf21d02137cd1512e6042419b8d3f1a82362c4fa826e852b0d0c01241d995623794519406d955a0764036424d814a3454666846108ba2ab45558c5b052231e456f8b3f19ba34a46db829483cf345419b8a1103ce0e5c126429592e60922148cccd07f502ae4998757015603720aece2f02b9016e68a855100b628441d280ca851721f40b64283956212d433f427f865a186213ec5130f3d09de559856915c109ce3918cb884e31c5c386426d82ce0aac585838c84d72abc1af8b7910e509a6391870c818338bc06042499a2a0c1c124426384362ad2035c06b10dd097e7518ba50aa6067e75a8ab71d46197c0cf425581ba27c414b424d86ce0c22123c01b1cc509167188e410481090e5578d2b137d08fe5578d2b00c235c43178be2847325cc08441bd853a06f2023cab30712011a118c5bd12d62d6a0f7c43315f1046655a88910ade00dc1ad4117844a088c2688118814307bc04082ab0402121405081a882132f8c0308d708207040c1e78117021107765558c5b14be10fa0adcaad0556056c59040a9807a0aac55a80d10102106c448862a811f009423a4071955a066c6554037840e01c405480790a26023c01b419f915e0de406e41539b06054c14140b383e207e44fe4065888a01940cf406f8166005403740d581aa008a068c011002e03420b2c01302c9037606e81dd04d501de0548076845f07e411741e980d20ae20a5c14b157101b60368aac813701a404d40998132008a06fc29d01bd016e02d81e8812f01a404b422980562412110c50f166e2ae210ec29d1739086e1388022837b01a40de4029805600a205cc02b01710176071805c843301944ae421180d22e3a106c3b100ca23fa0f3c2111565032e0658ab282d701a40b5419d80d21fb20bac069199103f60348bd481cf01a468a86a481b731e4104817481a72acc1d980e7105a039c06d83b301a608345b88527090e2ab2073c0db00462adc5f3815081b72aac1d48ab507662ec407e8aab01b62fac07340fd877e2ab2073c3a901ce0ecc0f28ab5041a00040958a2a81cf039c07e83b319ed03f60f38aac81cf03f407380d307522ad4555821904362ac40ce82c9155a2c0c26b846a84331bbc6088a99069d067655583b303ca0ea455a80db01ce0834029859b156610bc10c893d0faa067426b80ef0da62d1210dc0fd098e2ab210cc053192907a666e855f055903760f480dc841b0edc3d3420595822f4a034c069005507e6034802a83eb00ac68a853b08b907b632f802283d3) (ReplayFast.packedGroup 6 0x28445598281014a345466e86a518b61dbc63c8db700c22a1c1ce890915621d3c1b3804300960a740ff806f0052009c6f280731cc611140268e4102b9010e11e8244805f159406e40298152316c66683fb014a2aac5568027156212fc68a8aaf1a5225cc0148c5b199a0fec0528d151a5225cc5558aad057600bc7178ab511f6117442e80271bca31e44358ab1097e022c0cd8cdd017236dc01e824913122acc01a8042805309bc62a80291b6e1b0c01e8cdd00da064c0e081cf15622acc1998c9e805f316c66683fb004e2ac455684bf03fe2aac0528d1500f233746db808f015234a405c826f04720aac01e841b112209f401786c30d121d9c14980770af502a65558aad05420aea047cd15155e34ac3178238811707fc5568aab005e0b141494079955a009c55880bd1565019634e8aa880af009c5588ab5083602b405280d103fe0a4c054811902020cfa026c0a5010230e40c14035956637e40ec402f800e3552013caad004e07fc19a8aaa804f2ab4017802715660ccc618402f811601cc0138057156a199425f816b00ca11ec0048eb51c62112c222845708b23a8c02680790cee15ec2d6803509ae331405880bf0d9e272455985d3005e020c0408aa9128e2254421808e805f0294013816b0cbe144c112872f02f61cfc557825b12d6199c03980a51c8215ec48a8d151cc62acc6fc802f100628b43528c7901b6090c6b080c6817f05ac03c86770746042c6da8391155502c603980790cee0e8c0b5802708b215ec22b85ad122a11ec02680a500ae2ad405884450896022c33280090a26106c3fe8413155224bc4208843107a2acc33584d30192009c045807300ae2ad433287fd125e210c20d8aa902d6019422c80790af6115c2d684d70896002436789c9017e020c04740bf80e605ac013845900f215ec22b85ad0116015c55a8ab309a6245433580a50cca1ff4497841308f601340588513044a1cbc12c80be8193042c5ac8db50f0209644ad822503e6020c0b485b30f7a1f8a047c5b319e6196203cc16b08f6015c55a80a5041a115c22c804d0a2601e4112808f0e5e05ec39f8aaf04660a12063c49b0e82078a047c02700ae2ad403983db01161a0c49f8aaa8117015c013808b08b2023c1a8835308a9023e01380c90642015c55a80a5041a05ac045844b00ca009c23d8ab3017a144c03c845708b201341128cc5018e05dc07487c916f208ec04740e9955e08cc14240c99566022c22b89150cee0e8c01380350b5a135c26a80c9155e083c55540c7814a05ac032802708f60f6c02b8ab5041a29b4045845708b201342898079044a112c12789190cca042c3228437071e031c07487c90da608ec09140e980ae2ad4052820d02d6022c23d851300f2115c22c804d044a2abc1198284819301940b5847b0116115c22c804d0896009c02b8ab50cca12fc28987c90da629ac5bc808f019206fc37840c9814a2d5c2f780830eee0984112408f9b6a2464429404d804e12fc0b5820103ee081c5578db5122a15ec3e486d31232128c0268ab28117009c0458207040615ec047408b804e015c55a851301d20ebc1d8847506662aca032c1ff00ae2ad428981b50762015c55a802715660cbc2678333089a357202bcaad00e62aac052808b0a26009c559833302d624fc0328895052a11ec0788aaf1b6a1f24369891900ae0f3403c834f0b59015e07a816b1566009c045805715561a4c23d80f11b6a24645578a6b0da61f24058843301922acc199816b09ae134c2ca84f704ce2b72064c0c9156503d61128201040e01342d640f1806e2aaa032caab006e2acc013808b017a2aac49f816b155e191c43d80a30429015e0458073127a21d4013805714fe208c498405780e621d449e8657004e210c420808b156605ac02b8aa90c4a15ac11b8aad054e03c407e80731566022c43a893d0cae009c420884300ae2aa4312856b155a002441380650f4603d207ecdb5042903d6554862502d61fec49e85470582205448588a51a1503c6554862502d61fec3238799155e151c16080650c8a22941674057955a07fc0458073014a21d449e86570a260e4c0b48057017f2094413816b155e36d43698647082102363948aad05560622045c08b004e2ab40518ab2811703c40468cef014a34545598027155a02f466e86a5100631e40058e2f18b602fc6668db7150e09242ac868b053231a404540f1811a009c556803d0d1102360398009011a05ac5c5893d10ea009c39087290e4a1cac2bf8c210cde29442c98591106e19e41298650811b029468a8ccd08c21174559808d18b60a4463c895b12c233c40138aad097e05ac5c58e2f06661fec05e8cdd1b6e2a1c1ce80f1053202fc02b81dd187630c4634823f1a5231140b4844b021205e438a86f281e3029468a8ccd08c2117442e8ab318b60a4463c8027155a02f466e8db719e22a1c1ce85590d1638bc0788aad18d22aca078c0a30115010e01383330086053c045408d80e6029468a8ccd08c2117442e8cf1155a38bc559893d10ea009c0b58657017a210c4128cdd09ba31e40788aad00e621d449e8657104a209c55982a7011903c655481810c4a05e42b58217054e2a1c1ce85590d1617d405f82990116111415183db155a01cc43a893d004e2acc199844518ae06ec57882a70012195c41380bd02d62e2c3fd8b311216))) (q (q (ReplayFast.packedGroup 6 0x2a6401080e1014a04f40c28ab50a4e04ac17c8006803300140d6802c800700ac0028ab3153200ec55b833309aa2c4c38181a5004203840ca813d030a060455a852705e607c40248003000a0b2c00c89b904ae0ee40b888e680070114158800515322adc0f8802101c206140958527027a2ad402e81b9017a2acc26a833300a20a1c0928227003e2a6c333802f04ee2f9400180390276240c1b184c1008101160028a99156e07c407081850a4e04f455a805d037202f455984d50666014414383750ad200bc13b8003008a00e402381df0276240c1b1842b0862119428e4049800a0b2c12d85af01fe36ca003c005053a001c0f8801f1a4d00ee0ed8004805f2acc26a833300a215a4580837d062e043a015c00515660ccc54c82cb00a2008455681db11da12fc01e894b02c22adc1b58189070615a41c385770112043c08d4021800a02a454c4005955a006c556802115660164555800503360664011c295113d0086011813d1c6200840158d1503ea01646aa8803041231e46b0804d09be0014559874f01763ad473180bd037207b4017880b08f627346f28df9132e2424508803a805f2aa4017862315d6008c02c80e1045602f4555818f155e0afc146829b155900ee7518152805f37e40248de5005e008c09e8e31156a00840158d1503ea01646aa8c431006082463c8d61009a137c0028ab30e9e0ccc05d8eb501c2398c62d8aab017a06e40f68aa90e82126c1228a111ab6054c0b98ea3174a12d44cb8565139a0684404803b0fae01e434a8aaf1a52147c277828e807722d401d4049805e008c01080b9017a038407d804919ba01640308d550176316c0158d150372310c55480d50f02093c41089610376157a017c023027a38c4010802b1a2a07d402c8d551006082463c8d61009a137c0028ab30e9e02ec75a80e11cc602f40dc8213048a37e4065802f02e6342412f8ba50f02265c2b289cd034222d401d402f9c62032c6b48173060a08b4017404d8092337402c80611aaa316c5558057005634540264049955a016455582c5000a01240398d4906720092039c0591556008c070822b066901660708023017a06e40158005155202dc0bc86250152048c02c8193156a2abc24e82011566149c03984d5155a07a40ba825d04ee1f5a039c073037202ec01180bd028e2734404880d02461e6c621880319ba064c6f28df9005607d40bc88f300ae2abc3178ad718f60014559874f1a2a232c435887f04022aa4312849d016e38c455a8eb51cc6316c55581ed037e008c0bc8aaf016e2ad402c852703260014559838301662ab20dfc73d03a2134c26586b10abe023c50881531d46323437084130832359a0ddc6b106e2280466241478012310c4018cdd032637946fc802b03ea008c0bc88f300ae2abc3178ad718f60014559874f1a2a232c435887f00b202e455480b71c6202ec75a8e6318b607b44eb8147132e157c751808f1422054a0c9c0e1004602f40dc8aa90152064c091808b16e502ee0028ab306662a5455640b3800a0ccc25f80b2804f009c05d4187804e061a096c027025906e6013859e816f009c05b41b7804e0b42071c02701c5028601380a080b3009c02c40d5804e03520dac02705690086013802080c7009c03141b1804e0aca0d7c0270599051601381448353009c0f24095804e02520d1c02704e90686013836e8297009c0a540fb804e03ea0cfc02703510656013824a818b009c0628ab88327009c0e24191804e1e4a0c7c0270a61063601381d28313009c0e34041804e01020c2c0270d89060e01381b88303009c1e0405d804e01720bfc0270a9905f6013819482f7009c0db4179804e33da0bbc02712ee2ae20b7c0270b9905ae01382da82d3009c5514163804e06c20afc0270c1d05760138bc682af009c0d74155804e2fb20a7c027145d05060138bbe827b009c5a14137804e068a099c027034104ae0138190824b009c0c64123804e30f208ec02703090466013898e822f009c0bf4115804e20a2089c02710aa2ae2087c02702dd043601381628213009c0ab4107804e055207fc027027903f60138a2a81eb009c2df40f3804e1a32078c027025503be013812481db009c08e40e9804e0452070c027030d03460138112819f009c2db40c9804e043a063c0270219030601380f2817f009c0e640bd804e03ba05cc02701d902c60138bb08153009c41640a3804e170a045c02701c1021e0138a9c80f300141998523096a08bc556407385362ab202bcc5b005634540028073155a015c55580791566009c1658aa90986008c6388c6f16aa240c47a8b7501de167c002833309aa0144043838306fa0c4c4e64079804e2aac011802b1a2a1dbc4b98d2b19ee2772039cd2912e61dbc55680bd1565015e0138aab005634540118c4303d6200c66589731a5634a467b89dc809b315430e8140806f284463d8e4103ce01b2014c0cf061d009e5558029004e2ac455980bd155900a601480271bca2ac403980a51a2a398c00586a5009a2acc401874f066631e44358c5b00ae01e401b8aaf1a5208a46fc8989121228441b3804300da2e942b283c3033d00de01b8aac80f3015c0138ab115660ccc3164077956a38bc38b827280df030455a406d9c82063a02bc19b15590136666802715622acc5568057014605ac32f8eb50e4600a40138de51bf2) (ReplayFast.packedGroup 6 0x2ad420d829d010202b403e84af002e000414681fb03fa26f42bd85f7000a2ad420d8ab30ad2174c18884930e79005e00c8ab280270014009801703f60812003c00515622ad4003833b083602040568001003e0014003800115620cec55a841b015a0be41cf8021035a06ac22883688043001455a82f90386106c04080ad053a2f4c00a85f703f60adc4b783d7079e15c428d8033046a2b0a00fc577043a00cc00f8ab503560cc4559401f97a607ec2288368802b001405682c70bed001e0028e631a5201a468a801f12e6001c55a8ab108360a7404080ad095e005400e8de50fa200046aa86a5111235844c48e311c820f9412080350626267412f4015800a2ad4558841b02922aca003c005156237943e880011aaa34a40348d15003e25cc35288891ac2262455a841b1c6202b41f586c3024e315438b8271000e00540028ab1156a106c05681271cc6008475182ff154a009c02f827b023e2aca010c39907d638c4720899d174a02ac28a8a151c89005655b82ff154a009c02f827b023e2aca003c005156237943e880011aaa34a40348d15003e25cc35288891ac2262471883eb0d8631541388717156a106c06f8033015a398c01582b7058e001c1f58e31004200b40028ab106722ad41798015083602041528c8d0be212d45528365027e2b0c0a184a6805b3a8c1cc8e41133a2e940558515142a3912003c9bd004e001c55b402b800217da013c005156a106c034829d0a460bfc0338aa4800f398c751839907d638c47318e41133a28540034021800a2ac419c8ab505e6005420d8081156e0a9464685f1096a2a941b2814d08ed007e0028001003e1f6c66e401f81f2316a007cea30155001e5d28e45000d000e41880388003000c0008181156d001e28a80aa80072ab400d808b018e000455b80a9000e2ac43228003018202c449e8935023a03b408388c502bd00267518ab71c8201b45d280ab192e08c445f82548007000455b80071562022c06380030c72042a001c0050006337406786d1010e345435288f3155e18bc6958c5b01f225cc56b8559000e378c4c482ab00022adc558818902c638c45598df918f6007c12280bd156a031c04586451556006c12382010152043c0078021000a021c0678aaf1a2a34ac0018cdd18b603e44b982ab00022adc0038ab10312058c7188ab31bf2378c31786a511e62b5c63d801f017a031c04586451556297c00d80a902e60384004815d0d0603ec0d980b9188a09e4666803a8043097c0c184cf0372057434182d7044e149c3738afb007e199c4a480530205007e0028d83022221b2007c0a9000e2ac4063808b0c8a006c3fe892e800f00140678087155e2aac1558201000e02a4000813d156d001e55a841b0c920082000c00503f22ab40b382ab096e00c406080a9003e2ab400d80310182001c0078001004e24f408e8154804f003c223800701522ab40b384b70062030455882f50266057200fcaaf0352033c0b581b50d7e088422588d700fe066c04e400f800a07e401880a9000e2ab40168ab3001e007c035868500560f7c0ad8027156218dc588864505d500ae002803103f203040548007155a003c342835b1896149c0ae4027800a2ab40b382ab096e006c01880c10152056c224819709222ac4049802f025a0474668807e801f0014006800e800f00140038075001e001400380e301d22c4422581f901522ab4016816701b22acc25b8045156200f40208005155a07e40b380d90896038c0748007008a2ac401e8083015200c40608ab3162204c405e84b700060fa400f802b05ea2fd42938c2515fe1b940728425004e1604031831b0716237c46c808d0b36072440281e10b7213643e2812e808319b402080d703de05f2007c00f00222832022c08316222ab425b801b00620304054893d0f0204240c6811d11721522020c005015200c40608ab301c603a45888131017a112c556801b00d60dd4141807f02260882003c005015200c40608ab301c603a4588813101de07e4556802d02ce0aac00d826d028a149c12d802702122ac42b48007155500ee0028c5b03ba284413f4007800a00c455884b5000e1b9201cc561034500c60188005156a2ab4291808103f209b2018c0e101522abc0b48262805f02a40b7893d0225000e0028003155e2aac14e81a7015a0af2001c0030c6e18e4067817e80072ab400d80cf0352000c55880a9005e06d4079810d156e112c1a58384805f05e410d8ab48007000c557802f02f22ada017c49d00062abc06787c1096a2acc26a84a880072aac002802f156a106c001402f800a02a40ed813d156d00ae55b876b01320bd43424007866612d40038eb50886133c2544007800a37e4003835d050237942068e6305ea00643a780a905fe38bc17d8e41027a1c8c01588330a2e00e400280a90182050452f862f006218e431b8c45055e0644017403982fa07bc0ce8374805f200c1b08d1518f234ac047808514222b5c0378077174a159406e40219566001c556800506662a6401084bf007a0aac4a5801b06d60e0c2b48577009e01ec0758069128e00b455b8181030e044a016c00500f6233c13682010441001e0028ab30032001c55b82ff05f60bd40158aad02b6082c01e82ab014e01545f7402b800a2a640108ab50182050455b8aad003f0014342867b00ea05641ad4007800a)) (q (ReplayFast.packedGroup 5 0x1c55b822b03fa07ec55980151559001e0028003053a2ad4040809a8007000c0058ab3000e2adc004800d1559003e00280ad034e0b142fb400d955e003c0bb81148017001414e80708007000c00d8aac8007001400380ad14be038455781a9001a337455680030242004407e8ab68007333455680011aaa2ac47318de301c22abc0d480f51bf22adc752821b1c5e000c08b80c50026053a001ce4100d2345400585550d4a018423084dd119a35844c4872310662abc6948c5b1b6e09bc6b880370aa62e9462283a1016a139405780028027034406480f10fde055a008c00500022ab4459819b096e00942238028801f00040cd8022801b001400087da80132acc002834914ea2ab2003c005015a0a7455a8081000e004c2bb82510012001400080ad0022003400b8aad02da2aca004c001003a001400480ad001e2ab200ec9bd066a2ab200bc005053a07ec0d58288801f2ad40708aaf0352066c17b8137004a067a004c263000a001c00b801d069639046f18e31156a02b407080691a2a0a7455781a9003e05a4115819f1aaa0a3407382c9058a00241a28ab28013398c401892f126a23345598df901b625844ad8d611422027c484806d00862e942b282d701e207540e580091d6a04642bc80bf01721c741188097001d00260028a1100da2e942b280e100d200240508aac803f2ab4002800103360cd40b281fb002a2aca00ec00500d23454030801d000202546aa8cdd10060cdc62d89ae803b001405680e1053a2abc0b4822b051a0b1466e8aaf01c205a46aa80691a2a0184401833718b633346db4015800a0a540b64013800a2ad404080e1003e004c0fd81bd156e06bc55640138026066c5564013800a001c00b801d07ca007c00980011aaa398c72085e11bc601a47188a5f01c2345455781a91a5200ac00a801f00420d6c0138aac80572adc751822b033e039c09a80d10192232c66e86450aaa200c4b988cd1ac2262412083991bf231ec6c1899d174a0b5c0a58c5b188a0194055805b1a79009e0028ab501c201a405082f68043001455a80690a4607f46258aac802b00145598be91559004e0028ab501c22abc0d48409002607ec0fe822b02f62adc15282fd154a0c941ee83e30272034c2b88477158212b4000801480270014056829d0002004c14481ad00422aca00ac0cd002a281a00fc01f00020cd45564021800a2ad41a280c2803f007c556800517d22aca00fc1fd03f6007c3ca8ab2803f26f40128aac80333ad40c580dc802f001400b803d1559005e0028019053a2ad420d8081015a03dc0808105025201f400b83391b59005e00b8001137a0cd45564019800a) (ReplayFast.packedGroup 3 0xc002800115322aaa001caab155a001400080ad0cc22acc0fe8aaf0352038400185270402028c0fd80151559000e0028003156e2acc00080ad02a1000e00280070e46390455980011aaa34a40348d1500060f6442d8061155e003c66e86a505c235842ac868b0016020403a81891c5e06c45588de5006a20cc3ca804b001a1d3c139835b1996118426e897318aa285472285d50aca00440028ab300962abc00484cf177a0a7c18a8ea30e7a06dc1aa8e6301a60bb2008c0191cc6034c2a2400b800a001c00180e100d20a7455781a91536080407e4009899e024422784a8800f0014001829d00d22ad40408a9b01c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008804000000090004000000004000800004000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008804000000090004000000004000800004000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008804000000090004000000004000800004000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 107, 122, 158, 172, 175, 206, 215, 219, 231, 234] 0x48008804000000090004000000004000800004000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
