import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6985b)) (.fork (leaf 0xd618c2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc59833) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a626c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdbdb035e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43b859) (leaf 0x13b846))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x5602c)) (.fork (leaf 0x1c629c51883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf4de2258)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe6dc6250)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcd593242)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150870))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x101dfc260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da394568a5)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12781e)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11f88e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x18620c21803)) (.fork (leaf 0x1161a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfbdf03de)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb5563234)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xed5d3254)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd4da2246)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456831) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x107607262)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f636c6985b)) (.fork (leaf 0xe21b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e2644b893) (leaf 0x143856))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12689c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de39c718a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11e88c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe95cb252)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd159b244)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da394668c5)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe3dc037e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x120890)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfedf63ea)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f891) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf0dda256)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63dc79873)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd85a9248)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x20230440841)) (.fork (leaf 0x1762d4598a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10a60d418)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6985b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec59893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdcdb2362)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12d8aa)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x1378be))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c728e3)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe7dc8250)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19626c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10c145) (leaf 0xcf597242)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf616c1d81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10c15f) (leaf 0x102dfe3fa)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1722dc5a8b3)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x18622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758730c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f82e)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11b806)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xeedd63aa)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd65a5348)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10960b414)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdfdb824c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce38c53867)) (.fork (leaf 0x102a03) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc3d802fe)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b452825) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfadee25c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb355f2bc)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x13e25c4781f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeb5cf252)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x104147) (leaf 0xd2d9e33a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x105e04262)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x1458da))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1288a0)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xffdf83ee)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbc5712e0)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12c828)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e638c69873)) (.fork (leaf 0x13625449883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12581a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1338b6)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63746d85b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc59893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2644a893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xda17426845) (leaf 0xdc5b1360)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf5de4258)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe75c7250)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x103145) (leaf 0xce595242)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe25bd24e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x12622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf225c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb6565234)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee5d5254)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd5da4246)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10a163) (leaf 0x108e0a264)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1b43584d) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdf5b724c)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12e82c)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd1d9c336)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1318b2)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe45c1380)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xca58d240)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xff5f73ec)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xba56d236)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x104159) (leaf 0xf1ddc256)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10ae0e41a)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x134838))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1722d452895) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdd5b3364)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c63867)) (.fork (leaf 0xf61cc3585b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf7de825a)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x129822)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce12423843) (leaf 0x122894)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63cc5d8b3)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe35bf37c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc8589310)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xba1340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfe5f525e)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf21dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb8569236)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f899) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12b8a6)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124898)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17e2ec4f89b)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe05b9370)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43a86d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc4d82302)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x12620c09803)) (.fork (leaf 0x10f1a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfb5ef3dc)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb4561234)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa212422809) (leaf 0x123896)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b454831) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x106605262)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22844c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe65c5250)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11e23445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x121812)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x104177) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbd5732e4)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x4e01c)) (.fork (leaf 0x15629451883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf3de0258)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdb5af24a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc59893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10ce12266)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdc5b124a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43b839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x5702e)) (.fork (leaf 0x1c62ac51883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf55e3258)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe6dc638a)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x102145) (leaf 0xcdd94242)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3945a8a5)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x146685508))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12789e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc658523e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12222408809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfc5f13e0)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb5d64234)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeddd4254)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x12223c46889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd55a3246)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1328b4)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xe21b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2944a835) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x144681286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdedb624c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c71867)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf95eb25a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x202384688a1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe9dcc252)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2344580d) (leaf 0x140850))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd1d9c244)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde19c17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x131832)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc9d8c240)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xff5f725e)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf15db256)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd8daa248)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xba15426845)) (.fork (leaf 0x1762d459893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6585b)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdd5b324a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x7506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf75e725a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe7dc838e)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45288d) (leaf 0x151872))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1035ff260)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x110197) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe35bf24e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14624c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc7d8830e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12f8ae)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfa1d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb7d68236)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12b826)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63d479873)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124818)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x109e0c264)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee35c5b897)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe05b924c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x104a07) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4581300)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce39471863)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11a804)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a824)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x114a27)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x123816)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x105e04406)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 24 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c668cb)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe5dc4250)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1922a444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xcbd9031e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1005f93f0)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xbcd722e2)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x87)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12c8a8)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e634c59873)) (.fork (leaf 0x16625449883) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12589a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x10c611266)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2644a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdcdb224a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x5d03a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12d82a)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe618c29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc6d8d3)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe75c738c)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x109145) (leaf 0xced96242)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x10aa13) (leaf 0x102dfe260)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe24e)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc758723e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfcdf23e2)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ea1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6d66234)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xee5d53a8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4346)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e22c456831) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10960b264)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdf5b736c)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc357f2fc)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12e8ac)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101147) (leaf 0xd259d338)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x620bc1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x105603262)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc31853) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c678c7)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615429843) (leaf 0x128820)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x15226444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcad8e240)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xffdf825e)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbbd702de)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x85)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf25dd256)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63cc69873)) (.fork (leaf 0x12e25449883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459833) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x133836)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e440879)) (.fork (leaf 0x1722d452835) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x115195) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12681c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c53867)) (.fork (leaf 0xf61cc3583b) (leaf 0x13c848))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf85e925a)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023846c8d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1298a2)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2444688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x103e00260)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x108a0f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba354668c5)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe3dc024e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x18628c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x120810)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xda1341680d)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf625e)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8d6a236)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf05d9256)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd7da8248)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10a60d264)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f636c5d89b)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba24c)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c63867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11f80e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14620c11803)) (.fork (leaf 0x1131a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfbdf025c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb4d62234)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd45a1246)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822c456891) (leaf 0x153876))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x106e06262)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe65c5388)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13623445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x121892)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1308b0)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x10c177) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x4f01e)) (.fork (leaf 0x15629c51883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xf45e1258)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16626c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdbdb024a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10ce12422)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc46304860702f50bc63cf82f0861f1a0c5168688861b1814301817a8617261c0f3826685e31e740bd42eb8ec61d944cc42018dc6080204bc09702fd0b4e1698984823304640bf42e98eaa28ec3a942e38d96245443942e184d6261a07bc0f713110b7e14b81f684cf099c4c342dd930a17fc16dc9310c490b562ff898c8107020c293898485a717fc15e42cd88a62632163c17f051a1b4c3ad42bf9306050421181a484bb0bbc12e40f18fa203c43eb42bd930a24cc3124137930a04dc11c42b98b5205ea15bc5d90bbe097a138c1cd04e10ad636e87d085671f6451c87d6855f07ac4c242ad925e1e1c3e841a98352260a155c009129a235c496896885531d5c51b875a854b26344828a4712010a5e431886502f50a363b3876102fd0a2626a87670e5d0a0e1e9827f88ea113a13dc477127e261212fc7e104bd09961d3839104c30d0c1a2817881ef03dc3df825f8fca05fa12ec2eb02f1042e1f0892704b90426084810b02f9097636488b310e9096e3c2878902f503de4c487bb01ee1efa12cce091c3106f60de8c6e84ab06f46364253837a31aa128c1bd18d103ce0798b84849f03cc5c1424d81e62e02125c0f316fd09260798b7c836306c45bb424783622dd2122c1b116e508de0d88b70846306c45b741b383662d62115c1b316ad08a60d98b54844f06cc5a9422583662d42111c1cb15e908860e58af2843f072c578421b83962bba10cc1b915a5070e0e18ac2842f070c560400380062ad20f9c003156506d655281f3036a2a5a10ac1f3152508264bb859a840f25ec294420592ee1432101c97905a908064bc82d283ff25d415f41fd92ea0af2097c975025d07de49786df114107c62b885731331071636388b310ed06fe36388b30ded06f6631800118c906de31986350c6e18e40bf87790efa26620d2c1a5130506ce5a68185169d06c65b58b6d0287260c0a185ab130906be5ad89cf16b9067e5c38b8902df05bc4c140f396f2062c5bd40e79642039c591400b80162ccc5908b23033e002c0e381cb166603cc5728af5160e002c59a8b111635067e57c89c715f503ce5918b2115b626f456e400b83ee03cc0e58af7038e2ba40e28ad903862b240d881af036606dc0de819f0016385c70a8a588017002c533419f833e29d20dec1bd14fd06de0db8a8c836706cc54e41af835e2ab20d8c1bf157503ce0e581c70372070c0018b0b161a2be457d8af515ca2b9c56d8add15aa2b0c55a80f3036a06c454a8a9715222a1402c8a8281e72a9454f8aa101e607c20fbcb11163d07ce0f98a8103022a0a0f9c1b1150907c62aa897e83972bac0c38aec838f06e40e28ad68373071c0e581b9036a06c45538aa915422a5454b8a91150a015c54141cb80062ada0e3c1c3158907160e28003037e2ae20e2c1c3158d000e55780031561070e55e8183157d06fe0d781b9155506be0d981af153506ce0db81b3151506de0de81b714f906f60de81bf1c2a384c52b41bf801629920dec19f14e506e60d781b5153106be0d981af151106ce0db81b314f506de0db81b91c26384452a41b98016298a0dbc19f14e106d60d781b1150d06be0d981af14f106ce0d981b51c22383c52941b5801629820d9c19f14dd06c60d78a77036206cc7068e0b149d06ce0058a5c8363067c53541af835e06c47078e0d14a106c60058a5e835f29b40cfc97914d1002e4ba8a5a80130024509800a833b0024508800a83370024507800a832f0024506800a832b0024502800a800f00244f8800a800b00144d48006831700144d38006830f00144d28006800700144d18006800300044d08002830b00044cf8002830700044ce8002830300044cd800282ff25ec4bb899482fb25e44ba899282f725dc4bd899082f325d44bc898e82ab002c4b9800882a7002c4b8800882a3002c4b78008829f002c4b68008829b002c4b5800882972594005414992be002a0a3c95d001505164ad800a8273256400541359282002a099c8e1001504ae46f800a824f2374005412390a2002a08fc84d0015046637a800682271bcc00341078de2001a07bc6ed000d03d6375800681e31ba400340ef8d6a000a076c6b3000503ae357800a81d316fc00340e58b7a001a06ec5bb000d03662dc800681ab16dc00340cd8b6a001a064c5b1000d03162d78006818716b4003409f8b06000a04ec5810005026e2bf8002813315ec00140978a7a001a04ac53b000d024e29c8006812314dc003408f8a6a001a046c533000d022e2978006811314b4003408789fe000a042c4fd000501fe27d800280fb13e4001407b89ee000a03bc4f5000d01d6279800680e713bc003407189da001a037c4eb000d01b6274800680d3139c003406789ca001a032c4e3000d0186264800280bf1314001405d8986000a02dc4c10005016625f800280af12f40014055800e12ec0024053800e12e40024051800e12dc002404f800e12d4002404d800e12cc002404b800e12c40024049800612bc0004047800612b4000403b800612a400040398006129c0004037800612940004031893a0022017c2dd000900b616d8004804f0abc0004023855a0002010c2a90001007e0a68004803b048c000401b80be000200cc05d0001005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1ac2278c5d7130113be00086b889db066c4a344eb800a1bda24fc19d093d036e06d897c89d31a144c344e78d02261a0c3c1870a8113963de8988855720e415542078106081a158c0010561138e3df898887a306140924195832a0f42270c18b0b81135e0c1806281bf037c4be40d781ae25f2012c181004906ae0d58982834f069c4c1418d831a2602205c40b13151016202898a881310244c54407880e262a269c1850b0908ce1198984846b08d44c242a7800e0a9a206c40d1315132e2e98980899317344c044c78baa2602262c5cf1301130e0ce8960898324044c644bf920a263225ec00912d112ee47e898c8973241c4c644b79206263225ac8ff131903fe07f897e81fb03f44bf445188a22632259c26d130d09be13789868963158c4bf44af8306140a256c55d12fd12ae2b2897e8947157c4bf447f8ac225fa114c67f130d087e00484a28387232c1e58872806b00d426b8980815308a40548b4116862ce459b8b1112fa04445908b27162a070c57c80b715f502a610f8b2108fe25f45888b1503862be40548afa895307341488272831f063c4c042f385e60be40bc44a7817e02ec0bc44a58756207c1c944a18dbe0ab224ec98302d204ec0d2449392aa254c1c7448b92fe0a6c01e80fc890f20ec37d875a8207040c4bf44839316102c4fd8408886310c4551421f843e2caa1ffc3ff1bb912061ff8dda88ff087c596419f833e2b3a1fcc3f915bd11f64c486cb10561eea23dc989075611e636587c2864b334c1928cd488d7303431d8c0e88d334943f38d2688cf30343208c0e88cb020441b897e88c31ccc39888cb130200d44be445d989207b46234455983630746068c0f180227b45fc443d99a61da466a44358c4a2612201c38f13860e62022c04509c225fa1fac42305790efe14683f502fd0cc6060849104e506b60d68982857b102c4fa840285431f8c3ef899885331e1c3c5827f84fe2632149c97d01be26b406d4221930a148c15e42198852057420741ef89a21caa0f6c1ed03de0a844c141ef8d5225fa0f6c98705260a644c286ab12fd072e4c3827904d1071e0f781ed02f106e61de83bf12fe06ce291855c83630cc44c641af81e60832037c06f00ea1ca2096c181099503ce09685991301039e4c285a70c6a18a2071c7910f1a05ea005c1af086a03cc0d881b516d206cc1108219001606e40e381cb16922cdc5a58af91622038c57c8b371596031c4be40e395a62b9c0738afb15f22ce459b8adb15ba038c2a9897e81cf2bd45718af316122c6c0738b2e843308645818b1116310886588822116362cc40058b4a886b05945c941af974e2e9421a8b95035e2e5a21ac1b516ca091c127822b82ca2e420dac22b086a087c59881b504422c7221acb47043e2cac5908b23168a2ce44e58b36843f06d45888b188387000c57f41b5800608645824003843e10d421e81c3000610c40da443d833e2b4221ac3f915c110c6218897f153e13845504431953e0114550442f98aa001c62b442b991e00146484425993a1bfc64f441d883a25fc6aa83c31aad10766aa88471aad106e6d788cd1b590ffe6ec83cb1bad0ff66fc819d1bf5088e70080091c05088610c8b0904460fe40e38ae4843308841fe819f04310ff61fc8ae2833f2b2c4be8079159905965c38165170e067c4c385c7171105964c08b8902ca262a1fdcc810dc2320a117c22f13090fe656d808315b90fde6668ce119c6334c66a8cc713fa32fa1fac6c50e650fb6414882713310fae31b8635051903d63ae875701ea13740bf43e98ed61dbc0bf43e78286020c311822e812b26144bf85170abe025431543e590ee28cc43c43e38f7226221f0c98d11fa29044824239847226121e7c45513190f362e8898082df05bc2e3898687972464233898c8793073c0e88178878f245442a8906878b104420a899687671b7c3ed43b183a2018a057c0a712fd01160228982815702ac0578178875f0f7c1ee8178875b104c20b8996874b211c4bf43a393121b2c40f878f122a0e721d0c9890f7e28cc3e0408b92fe1584045855c873b1eec4c4434b8fb60d2c3e8423f847e05f2108cd93116e3652091c7f90ff605fa075c0eb02462662106c20d136a08421c6c86106a50e164c2844d088208ba1c0c5e30bbe26621bbc5e10bce26621bac5fd0bf60dce380817a86e3164c43e436f93a206aa1b6c64713310dae5e18bd886d330341218c0e85b726142d382da86cf1f6c50c87d4820b04144bf436593160f4c210835286c71f0c4c4436193160f4c1afc42306a50d763ed8a1b0fb109a6134898686b7261449885a70c4a18b428e80e912620a5c1acc8a5146e22a216fc5a905bd0d5e2e183558b1a16121a9c4031315065e6e081971b850d464a78968869f27a4134434d8b1a05ea1a5c08d02310c2e4c3828f06150c9e36f892f064d0d260bf86c50f850d0641b82b2820325fc4dd8100867f240451689068107020c292897e867b33dc686433b9ac206546b143379bc60cda19cc62f13090c5618a8dec866f0c546f54335916222bc4cc4333925a24a44cc433188b2279c227426b930e09ac4f28266865f253c49686a712d10cb64c085d1019a173a195c8a3149a229a190c92f06410ca62c9817e864f0bc43e84323930610a40d443218dbe1f4218ec72b14761ca218bc7f313310c566f3819b1bd1)) (q (ReplayFast.packedGroup 6 0x1a062628071098d19fe46582888cfb148421a467b9afe19e66c58d988ccf0ef420146658aba107418a850104560cdc127466380da01d42514659806a0c7232ac63702fd19461ca89f7072119365f58c008b5f16bc4c546478e5a28bc39746418a1212ba314c98b084618a21d8c08d0a360ec44c2409792fe148c3eb80f1012e12c231dc50b0f8918c631b851b09e918be12f817f0da61f6a316c87301b221ea315c6cb06931cac039873281ef262407b825f0a160d22313c627131518a64c5816d06a5189e0b6842906a518963658597038518861e185b88a2f145c4c2461f9312249c23e461b815a02c40bc461991b2101a11ac8d908521d4a119c23313a208d2308c1eb03d215e2307c5a709f1079e0f3851086bf05741af4573851a190c2b94605922a26341e581d3079d17e61148a2709d117de0f081df0af117be0af81788bcf266419a88c510ed178e35086a70669177e045847f00ea0f0a2ebc28f04e517562e285c302f5174e268812c8ba304a42e7c13d07a117364be80ad0b09171e094815707a117064c48509124e16f22dfc9270d9621d21aac5c306a916f64c486cb0acd16ee0bf828d0daa1d722dcc87b10f21b1c2dbc59502fd16d642b885902f516ce35f84ee8a2f145c31b85838672289427a445790ae115a288c0b30b050f260bc83c902490f0e45988b502fd0dbe28883c28353260c1b781a88b630bb4058802a88af1b0422b45af880a2774206429d85160a744cb45ad8d421a3c18745ab805202c40ad80248b3f1a8c4c2459b89f616660f581e902f116164be828100d6035a1ecc3db07b205e20c6c18d13ae063a2c1c28f04f20564139458180d60f1a2bfc981050204a40c7402b805605c4012457d8a8612ba2bdc82b131115e617d82fd02f115de42e885f02f515ce175863d051915c642e85698db213ba2b3c989103e0e72128cd711a9a09422b2cd291a75158e6808d1a8ac3340468a455f99b233ba11bccaf1985085e10b82368a57304c613450f982630b224dc3fd17f912665f38bfc88632f9c601424984922f620b2c165176910be5cd8bb4885705945d7442597362eba20dc3ff086230521ffc3fd085e2ffa1fec3fd08562fa21fec249084a2f6a124c23104922f12118c16504622ec20b2c22502ca2e721abc18510be181c1ab419d8d32067441488d1124a258216cc84b0a1d0a8e4ab852a82630a8c09842c389360b620f9c4990585000e0018b2703e6106c59f4225800608941fe8b28832f065c1ff445d88ba0ffa281c1970a05157622e85028ab736446cf45599b1e367a2abcd911b3915566c78d9c8aa735dc6c245519aee360a2a0cd4504a914fe6918d368a7b348469b453b9a4634d229ccd211a6914de67b8d0e8a6b33e46864533999e3392298ccd119c914be6678ce68a5b33446734529849a32ea0decc330379149e61a81bc8a4b302c60f451d9812307a289cc0b184114365f08bf28017002c5e8450780162f3a001c50700062c02283cafd162d088e6f88222849f37bc11142479be237d2115cdef1be902a60548bb8842b02a45db400b8152002c5dd41b5842a2e7a054c5070456093c12380a9036a2d9a283c2151745141610a8ba0844737cc11143159bca0c521ffcdd507fd140e6e983fe8903374424045019b9e12020cbcdab032d11766d4819687f7369c1fd441d9b4a0fea1fccda307f109566a9825484a73544129433b9a9e0cec20e8d5a86770cec6b3424d98fe0932125cc7d0495091663d8244846f31dc11b41bd988a06f2113cc43044d086e620821a842f30f410b443197f610be5f2842b97ae10965e08249975a08c60b28b98844b2cf40f9416588360594124823116be2cec112416582ca2e2a20dcb2507fb2bf4589419f9522067a12cca8f033d088e12c822307fa37fa111c2231c0d096612c841b07fa37f220dc2231c09065e0cb8dbf083636d20cbc1971b910fee1fd8dbd083636ca1fdc1971b8d0fe61fc8dbb083636c21fcc1971b89095612a841d1abd095619d8d6a84a7094c20e8d5c84a70cec6b4425184a210746ac425186763592126c24d04a20fec64642518856326a126c4251951092e125824d07f6322a126c42b1931092e2128ca6848b091412583fb1911092e2158c96848b10946524237846e09141fd8c86848b10ac64a4237884a328a0dec1bd046e11746294237885e3182113c255044e11746284227885e317a10dc25304361174627421b885e317210bc251042e11746264217885e316a10ac215049a02a45b18244842b05945c741f383e6092c11b822716c107ce0b28b8c833f086c1fc819f042e07cc10a843089ff00d44be44779b6e23646dc43b188ee0eca040c18301020ec2092c18502d204ec092445780021c1436d86b88397261c0b081ca889f262448a847a8787060c283850280c7060c0358062874b113c1e183a4889f1ff41ca40a183060284040806286ab06141aa43c783060ec21a8c3c713190cbe41a8843108202bc1cb400980120d4215ec009065d0abe497898d127624e4157844e84e3261c13b8270837f00140df428385062632136c2bd1315064e4c3826913b609b20c8c981032227340c94453931a115c501845282030404082430f861e261a27ec457131913ee227898c88b311644c644f98c5a261227bc629130913d6315898489e7189c4c24007800e) (q (ReplayFast.packedGroup 6 0xd7c4c545718f3a15c22bec5f30a1215f20abc1570ba10bbe2d6898680570bbc015415b807a056a2e7c3d70b9d138e27189888be317e44c3458b8be2162c2e184d288af1e3422b420580f208120fec6cf03f90aee3678975057510be20d842e820b17b408244b9925e12e246fc84112fd237648d84b691b724cc25b48d387aa0f5c0bc48c5931a0ebc22848c1875e0ac245fc915131922f64c68787125e1c8245dcd4104a522e63c4851f05650f660208024859f0f6416748ad8f0e24cc3eb488b8786165443a464b8b1e134a082c5090c9502f61de839a817302e405e8178816f02dc4be410392fe040c4d88104910b1414148415b8146056c3b5487f846209241b586f3175107fe36781fe867734b4138c2711a7a0cea1bbcbbd06ee2efa119c233130921ae2fe85fb02f51f06072817e8ef735e46bd8d8d0ab6154c18a877b066e14043e0841c8d331a6412947518ea232fa2b2ccd313fa3352128c56504a10dce3818372907725fc41d84ac90d326145fb846b0cf7300460b422592fa2c44112423f82ee19ea11ec23d047d219e2c9887290c3263423a81d308a521764c285b90192025a429c7950f3205ea325c7990a4212ba233cc0d181e119c325899888ab307422a8bf718010d4649783508e231c44324817e8ca730343298c0e90a334c46cc8d411b16094c427c1771afd21362a7854d02f5212e03c856681ff03f44df80fe908f020c3e845cf82d2173a41ec0f310e120e641a87d0905f24cc484482d8d4610d2411c91510aa202203cc07912f9063e4c08419031d20762fa891b1211202643a8a2110f5200e2ff89311211063e019818e8dbb1b7427741ad922e24220d5c983035626c40d6480182521ffe140820a8ff71c042d947f9850e082a1d9c83507651fde36b87d48feb215449789088f0310f466e41078e660d24083817e8e7b261c24a80b30e79007e105801f041d1dfe086810f132d1ace4c08597119e1312112c003044a1ddc59046658a8e171426f85d288ef11dc6c6855b0f8219920dac77f1756260c4c08b970de606d45d98bc68a8311dc332445d88ee1172282c6b30a8109463c086b304a10fe623b83f886771acc19d441b8efe141210bc6b5042d091635a8244833f1dfc0cf841b1859092e35a824a8a531ad429442158efe08523f9c77f036905960cf877f02c902a63bf80a889371dfc0cf849a87ff1dfc0cf83fe8857067c3bf842a8abb067c3bf841b184d09263bf819f049108c63bf819f046108963bf819f0449000e3bf819f00050ff63bf819f07fa300a286c00b0a19154e23b855c832f11dc0cb450388ee140a1fdc47707f5107623b841c8aa31e042a942918f021542129c6b304a509563598d4704a909c63c08d7282ef1e046ba413f827e0f420b5c987052209c20b3c16702d605e20bac17502ee05e232bc3691835194e32b865302fd1fc646c83528dc71b6c37144e389ca28bc27147ef884604f40d24721922a1c823f6c97f014e040a278c98109e228841e647e9931610a40b8835284af303412b8c0e8f9726342ff893309751f2628d87d48327261c13b81928f8f0f0c42a83588f8b03cc2cb8212822f045c08a83c48f8721541e188788da305fc368834a84df261c0b6828f04dd1f061088d988f7f1b240bf44b3930e0a4405284b28f7b067c3bf8bab04911eee20c81610f73101450384068f6b1c1c3d7c83510351e9e03c839c89b31364266812c864b0c946638cab19651e9618a8501066e1dea3d1c843074a0e6405685788ef31be437e817a8a0f02cc13b84910325002e3bf85070f462ea43cf877900151e8e10a800a8f3f1bcc5ca47819ada216c6b7477f96b603cc5ae419f833e25f23bdcdf704451de60da80a88657261c052829506551dde59c8111166d01f603e805902f51dbe4bf85498a8a15240bd46d9903e1b62318c631130900fe01f876b805200923afc05900ae12b22dcc4b100ce12b2089c17f0b721b1c08987328eaf108c207474b8dbe22b23a4c98702da1d1614a826a859f0b3c158456d8ada15ac4cc473d930e09e40b082e08e4f13744c1829512fd1a0e146868302fd1c8642a84c08d5f1abc399471b925e1bc235bc7670d6d099e4c3828f04cd1a263e886890fb602340bf47178a461f420e4cbbd03922efa388cc0d0c8a303a12ccbab0849000e5888002833f096401a819e8e170a3432346f79966331a37acbbd0bba2efa379cbbd03762efa378c25f06ce0acc36b851902fd1bbe28f817a8ddb1f9428c87d68d9b35ec6c442c193121b344ba82c08dd708ac12746e997c62faa324cc0d0c92303a091cd250246349a373c11b02f9032627a80c908691b961b1809307391b8e35e84ee8db31b341a441e585a21f420f1c1e303ca05e2361c1d703b205e235dc6cb119a0d2235cc757146a1d6235bc4d511a6191a195c98704f2056417040e9819203a419546b598e21b3c63946b39a9215ec6a546b18fb602343e8469d8d9621f22c3c58709a518ce319869c8d5f285439846ad8b2a22d4438460f930a18d430746ab89a605ea354c16f13011a7631c89988d37347469846999a623502313c98b05ea189a34bc18302f11a4e4c3829504cf05b4133442188421032345c0410b550b4616882b08d131b4c3ed81070eb91a1e317825f0fad1a16146817f0da61d72317ca1b0a3618ba341c6c70e5d) (ReplayFast.packedGroup 6 0x21ca2dbc5b707c917ae1268d8a8a571204295403d8bd600f24afccd319aa1dc44af49c3972e26044c18bab0de6270a3c0c7811325274666389c6939f1b0c13949cd92ce0da460b49cb985e089a4e4cbc7131d271e66e89928243048425849c583e20f0a4e1c42506d527060ef81e102f126fe61585958e42086c11f416b930e02940b544e18b4e22d42ca863509c114fe29f8d31110a22ec33c49bd83b6308a4adc36b17d9156e12a82710ab51266617895a89030dac24c433789020cda4cfccdd1326341234cc915133d094668e869904a1259e5f689669377086c5f68c2b12cf2fdc4348c0112cd26e668c833a8e8b30ac10d46798aaa213c33c8540866309d40ed83308dcf261c06087448c97097c342817f051a28d436284ea893f1b2c48a86e48147364c45b8d94807b16a4325402b807a028c0154115854e045437343b582b60982142c285076a127a254c0a504ee12a24dbc17b0afb147c2be49b588de117c27e455f846e157a35ec6bd0db926ce025825f0a320d024d8c7e509c503fe07f897e935f0f2c22c49ad810621824d5c6d706cd26a64c380c10d25269e36583e28f931f943e4456983aa17fc1348275130d0cc614a833083431b042b44191834206424d2c51f10c123e60ef899a908b1e1c47c44bd908a12f24d1c23b0471268602680511339267e365839c8bdf1b242f744ef8d821b6c27743d782520f5a4cec3c311560d6436a85a702fd266e09483d0932b169c1ac497992f205fa4b0c759142e1d724afc76d02fd24de36f884110ff148c49c88608a03140419b423f92be258411f455b92c2156a128c96112be094232bc657126e21fa3bdc9610ef511de4b084768f7b195c49b87bc8a8325842a0455f92be157a0cfc9370cae067a29bc95f0a6d0cf64af833c82cb24dc0b2449b926e195c24d43ff926e195c1ff442b926e10aa2aec9370cae1572124c9370cae0922118c9370461000e49b800286d7195c1b543fd8cae24dc1fe450d8cae1432005c65700162f845fa431592c20c5219bc961066d264e4af8cf29323195c5ef498f8cae2f724bdc95f19e925e636a85bb142e1d624bbc84109be1d4a4bac18504c125ce36f88aa88b3263422c89eb08a125c649d886092df0e444e283988cab18d432a496d894e0e3a3d2c9610a061e92288c1e30a2125ae1b48bf692d3098c0e9859f0451259e60c8be30931259648a89888a1f143c10d496387961b2c43d492b8d9624aa2b2c565197d25866ef893b1bc1257e4c48ce90f1633aa4aecc0708a9195e5e981d517a918064c584190b5d07764c28bf9180a195a0eac1dd130e18040ea898492870e9c4a1495b844e1c824acc84f1b15255e382870702f517be459887a82c7058c2f749558a56085a4a6c8b3101119ee5f1836917d619ea4a3c39713f60e52137c987092a09ba4a2c3bd014e0e4a4a1c3bd014e0e5a4a0c93712fe2c8c3bb82308fa71f5452187d2927f2334203493d868e0e3a112c225126f2be405b8afa92072fb46008902925b1c84665492b9312207c1b149298832101a492c07909c9124624887ba9153229c51c88a8924703cc439491f82d205c4130491b876e0e7c1c949198436305c61548e78c7a138210dc8e70435085e4738216844f239c113452791ce149a0dec8e70379244e1c084c88ab7361c1268d8b0ab615041088d98817f02fc01e802486eb1c0c1ba482f8f2e20ba29ac841094108fe6598ccd07ee14b467a85351a1214e468e88851a62155445d823f0a81243e4c689530f2e12ea374cc1b08aa11ac374490d81261ecc3d68106921709ec23a88a2920f24e4290886091fb262c20c8161080909be4c3826f1382099a3dbc7b7149223f2482cbbd0bca2efa369c6d30fc20d723b8ccd30ee23352481c369182d240646688708f831a043e084c691ff1f9404487d8893f118c24f47b78f6e1ecc43848fd8f6e1ecc43948fb9142292445146eb802e0044130425191ce361c2188c171856086c6598cc719ba33cc6828d191a5a09c41268d8b0ab612642958217046e157c2b082511afa36246cd841d032e0c54375833709020fe41088d9691f324543fa4421931610844ec836491e71a3c34a8998800b00140bf48ed92a6200a474c2410476265a473cc39050e30da054c0a917562eca355c5770d5523962cb88e38d9615d64388a4910e515be2b7857502fd0f5e0e783d7027d10861e98420807f058c01f48e190ea28c443c488b8a86151c0bd48618fa228f43e9434f972e10bc4c08bc717921bcc5d4842485c3261c0598279130e0d3c17047ef8d7a038c27747eb88d234b218bc7eb062d1f0e2c984c68f7f097c0bf86d70fb51eee4c38277016609a23c7c91507861f0c41185930f7d189e4c380c10e9114964c584950c4d144e2928513181a303c6028bf913da2fda3c6c81f0f1e206a35ac2770bc7076c139455187962454430450580ea01b4255429192fe178c2ef41778a0a05da12ac25502ed091612a82908437086c1224215842a2f2a054c0a9179905de0bb8550849b05dc6c0424b84961ad41268cbc8edf092c65c4721849632da129cd4304a50a1e143897c816b21344c380b505c20a543b746e3809a222a167c015059d175e24a8277016605b42eb46b388321aca01fc0a3007d17e637c86e28be71eec4c545d182d21fba2d6c7211319079e24881e686bf)))) (q (q (ReplayFast.packedGroup 6 0x23ca1bac5f106ea206a536c335101128fe33d8b9504b1165612c8bef03ba19ec2ca40e3947e1e44071837303dd271645788b1138904be50887bc803f007c097820a925305744944a6b924e28ba534c98508ea0504117459f8f56097c247c59310e110560ea81d30b3e17c210cc41904310a1620a828484b310bc12c898e83671a8c0d94307891e0294183402f805a00bc18d4a67919e1032417c5ff0aee20ba532c5a50b0d298e0b7835294c310a43f486bd06a503c6078897c92db0ef44b64a2580a201542c987c110e11af60b481788d6f01042d846638b9e09822a1c043077a1da418d430782da0a5435a40f181e212343c388cb0a86216c013844907be0b8c30d858d122a254c367843f0fea0c1c1398609106a25fc1b9854b0f19150e07882f5091a1e1c3678429081a0c2421fc8cb122a207c4a987f50c12181c1b9872b0d7a134410d40f185ea123421480f10892247c1a940f1891a0bd43c386cf0806210c1de897f01e2123417a8403077a25fc42187870d9e074c21f88f511e2253c4a488eb0dda150c01383df0872186c404865111860f0c45888cb060e20ac23d861309aa07c417187a70e520a8407981af0ff201dc4314543887e23ac4a4894f11e223d424682f50806175c214848d05ea10341de88cd05c616343c3897f10861bb4367835302de230c1b885430d6d03c64c289330bfe148c35180c90dda03c442e817f016e13543318651060e20ac465872890c71a8412180068a8722e42a182ef054110fe17a848d080610fc1de878712fe210c49786ed0d9e245442a88451196182430386b706e11dc630d82648d6f123417a8429081a0c243bc86b686e31efc1e18370887f074c24682f508060ef44bf88430f0e1b3c42d802707be10e421f861b0c0a208c49787f51196194440e86ed05c61e3c183882b08f603cc26a87a70fbe1ca43fc820b00da01dc2618281052219bc278471190c617e2297ccbf0a6614bc6698cd50ee2332c3b687210e22283660b82269157125c4c548a79156289445349f5930a24e44fa46ab8e4228322d1c5a30b121aaa52fc84310c1160e2c1898492831a7c27c430d92fa2c444a0422199c214da04dc30d0136088210bc217093611ac4aa497b81de25ea52ec6cb0e5528d63658734831f2604140818e8e771bec39d87328abf32fc21e855e84a332fc21e85331996338429b8539110a094247ec3a712dd0e7e1cf83b90729091e4c5825d11f9088e123822290cb1f5c51a87d490a3071c0ac40b590c6219405a45418aaa34142a08d1f10a109464c882508c3f00ac1324613924e187c23d86130f6d28e60e982fd147215e252dc76714b5268649c89a1133a0a3452dc6b900ca1cc252cc28d0d91295e37c86fd145d26c649389b094ab058c2024923882623344748923042526c628589b094a71b9408383628323260401481910ed52946696825282b302940ac48c3918622bc43d4a4f85da180205ec0a7017929364c3816105c1290e421878c94831dbc6654a3b83a60f7c1d78a3984c227ca51bc1eb014118ee3f2863a9437060c1d7465388c6194a19cca1b06711fee2da87fb02f528ce25380bc9463233420c887b10e6036408346bd90ae1af21ebc15f07ad279619e899113c928be0bd85b50b1e21ca514c1eb050528862a7854d109a16d450cc6c10db919562f486550c29134e2c484d292e70f2c48a8450849f24bc4b9422b8456093a50bc9530e0e1c1410d482f92a624544174a1581ca21c2509c8690e89284659c856f166d282651a87c884f32824228427385ca02f20acc27902b209ca507c003084928366658a0799c226422b0cd110ac1264e130827e8e970f0c3a543b5814e0ed41c8477f80660e9c06b465388be1dfa11bc9c713261dc411b865312a928161298254940324e436f88fa939b2f8c5f58431139927fe68f8d3093fb1ae40328646842f2f8c1ff895512d6085a3ecc7e50fb125ee02f886a92d3364c45b8d948fdf02dc0ea89688a4f1c0402487ee8923261c0ed84908497149c12541bd837a092a294c5270a510c560de8528848f0c54123422b862a08aa29bc97b0a6d27e64bd8d0a932325ec6844215842a2642054c0a91321089e6188226931f2f244c748df903e210c415839512fa029c46f46998d322622277c85709dd127e24f898883431e140d049b5936a26324b1c8cd12c527de20c88cd0d960c72371c0510dc50b3e00882ce8baf07342eb403d90b200f2332c6fd0cc917462e889828bf717ec42c85a906a904be079812e84071b84101420981e608224eac9d512cd240e48189668f5f207c3d747ed92fe1dfc3f64595985e30ac113859493eb16a441649f380d602824f8c3cb08f920b64c285231059190613d88608abb148432042178aba085a4a1c2e5074e250c501894493df308c3a249ad84f626b24eac9d5120527b66888d188d93097c1e186c902fd086e1888844833f067c10d49eb878622aa4f4c5a704bd279e28d87dc8fef24e432a825f0fed228e07288a293cb14e468e88851a6222ec33ccd871af2084433c49e385a221824d9c36b08611b5e02889b28ab7341468f85631a6234b445d855a8d931b5c36484ea836b06d44c7434f869e263a4c9ccdf13252776084810293ab275460b49db9646000a139c29504e51b1636287610e6127562358bf88a5714ac10b49d381e6) (ReplayFast.packedGroup 6 0x232c2c6885f05c508f64c685ff11b5047611e811d11d1007e181801f058507060e0817c8607007c4c68a2d1179049e1b388a51142049c150428b8516268a15fc829057d0b262a5883705910c063ef825f09aa177a164c3730f190b064c685f511b907ce0f982c0858b19943888310858726343c38350857f252448884c283df1c0c0f742b5856a222a15dca67124e165c2ba42018bea21120fec29b057d04162a68104834b1a0426387bf01ca03742ed82a109da266203fc8cd081900be12d89b6804f05c435e40238286069200fc2f5091a009c011842900fe25fc02182bb005e07f416282c3003e0d1448f8201004e247c1b2420184020c6c1818301017e0ebc20742bb80fe0ef44bf401f891a007a098c985053629a200fc97d004e008c15d82c50586232c03f897f00861b3c214801f103e04c44be801f06f6009a098c02f0a0a08041e9834514c1007e013802305760b2409888cb00fe25fc4a28345014e298448f8345068e0f7c2238437075e184c00f423b83be055a013c48d004d07fe3cf89c88213368420e40f18bf615341b98108804f0bd403f897f01e2009c1ef81ff07a6010c214823a85ff09ec302423b877a28cc01782ff03fa08ec18d4543874e28ca0ffc97d01e20f4c03f897f05ae207c01388cb00861b3c21483bd005e07fc16282c30402150c37d87328bbf0e041e640f181e225f2279c4f309ee28ac4c2450586361bec3b4873286eb11bc1e2418b83c2018a084c7830bf62882078c07f12fe0b5c18380f10362010c367842905ea0ef405e8a67005e20941d3873b0d9e09ec282883501f9040e2a7854d0ff503f63c1897f014e1f6c43087e5010603f408181ed053604244c2818b06ea205408345058f0625fc0538817101e1b643ed886104be020c0c589dc85af0bd433342b38482097c0c082b3117214641e186c907ca16340bd87370db909062c988b510ed08ee10081f383e60b5a03fc07f12f90836332825a80ff24dc03f40d18a4616e449c86ed012e0f0c2c98871079625cc22c81d510b9017e02f872a80ff35e403f82f5091a11a46888d3901e237344c28bf906d2074c2eb8c230bce32ac3be885b004e0f4c1ef8d870c36084467d82bb059204c40688437123e098402085ab172a1fcc054800b0a3a0c54106892717c6007c5f78945180a2c8460d800313960964390867b0e8a368411f420d85ea33ec48d8211119632ac2eb8c231af211a469c86cf08522394439801f035e25141c9824116420eec001818881a3179c3be802700fe12341ef861b19f60bd448d83d30422361c42d8cab130a175c61181d317f235e42348d111a7203c46e686cf0852100c4b6865110860eec59083ab000608ec50e86a10d4e034404783cb124e1814237818881a32c840018cfb07a608446c3885b119632ac2eb8c2303a635e42348d11091a0bd46e684290c2603441d588cb10ce11ec410825f0f9e083211dc07f05ea12343be83df004e25b459080030c3619441d584030776210c2f38cfb12360f4c1088d8710b632ac4c285d71846074c5fc8d7908d2344469c80f11b9a1b3c214823b01a60f2c493860508de062211dc07f05ea12343be83df004e25b459080030c3619441d584030776179c67d891b07a608446c3885b119632ac4c285d71846074c5fc8d7908d2344469c80f11b9a10a430980d111961b3c4a688670dca05fc26a831c811f28f4465887310120f8c2c6807904b6060426881790e561ca426b805f010612ac282808f0785083626a85050e51034e3c288cb10e620242c6825b11161344395872900be177a068c3cb0c0a11bc0c4401f808216ac01280d101a6007a0c4c369083602a45f18bef180a306c4e587210016147418a8da1047e1d1433d8259172a057420383ad031208ec106477d891a0bd43be834506862982410c8c3101222c41f688cb10ce1bc426a831c8efb0844078898503a601fc2468cfb0bce232c65585d718460da45fc8d7905ea11a46888d391b9a10a4201828312e60ef46c388e516422f8c001850d08361474054831517de301460d89cb0e421dc66d08353047e057451f87448bcf01fc17a848d0d6e1dc421485e68ee31234013874d87be1dc22f3c30908190d0633d89be80ff01fc01383df0c360d0440f85e70e9a01fc3c186d7106e0d04465885b091a1b3c3be88150db20f0c40483e50c0a164c13d86f08efb1e0c41b881f0a961bec40d474d926e26122f3c8cb05ea1b3c48f82610082009427f831c868301fc1ef80270c36216c24682f50d9e0e9c35b83af04c2078403584d70736020c421827312721b7c430427385ea12341d3839b03c201ac26b80830f060d043ef87e10fc61b5c13988430306152c4c2874d0d421a9c2f3858d0b2605fc3be882110361b7433488c88e9b16e41e188090c0a09ec3a648c989b205ea410c58d12ad1df641087ab14d9179e2f388c90bce2484439474d8dbe218203fc83700fe148c24682f501e21b3c214877d0a9620dc03f8523091a0bd40788429074e0d4c48f81b1017a09ec0d9874d10c11df640f88cb06a6247c0d8827b0e76218203fc8370f06123417a854b01e21b3c21489850bae01fc17a848d08520c24206407f903e0d4c206891f02de23340d8845904f60f2c376839d06c61f8c3ef87b70b1a164c08387bf102a0dcc26a807f0e5217c4273877d0d4e)) (q (ReplayFast.packedGroup 6 0x247c0b4815d081a045c5318811100a203440a8a1f12a2252c4a9801f012e11641e586d701d604541bf861b00020b44090891f05ea007c0b4861b05620b2c1688411074e116401883cb050e1a3c0d881d304f611cc1b3814b0fbe1f9c18f8195066a031c08e87c50d962402090c12109b21a042c6817b0362147c3204121833209ec0d84115885201fc40a8805102222ac17a8a63022e0d4c0ae8953123e203404b8459003e10344bf86d701d60e9c1e58a1f07360edc1dd8127034a10a4455840d08221164018897f06a6007c143865b0362074c22f88e904f6265c14e811514c2062c035808302420a4a0d2c1a508221164018814a834b29840c182af0b6a136437886cb1449049e45582f500fe10a41a9891f102a20144088a63022e05744a9880d012e116400f840d12fe1b5c07583a707360eec1db841100620f2c50f8951129624dc11684d9034a10a4455840d08b200c400f8353059e25fc347865b0b7206c40e9845f11d2020c13d829d031608e4530814305a2049a0d2c6810b1a06c40e9845f11d209ec4cb827d0f8a01ac3d38a610d820b4409b419986ce1bc43ef8593098e17640d2414b88b206c40e9845f11d209ec4cb829d04fa045616882b1059621840418523022a08e209bc9a502f503ae1e586cb06920f0c2478a52812f25fc0ae8a1f12a2252c4a988ab130a1a8c29184b10b7206c413d87d710ba025c3f1865f0b26131c2ed80ea80ff01fc4bf83bd05ea22ac09b83dd07be129c4b68393123e098446580bf029625f209bc2f5115604dc1a1834514c1052e27f897f12860eac365831c827324e43e4413780fe25fc45582d712f9045e466840c80ff25f403f88eb11ee23c447a894f12920bd4455813707ba0f7c22484390896186c201817d0ca2210c1d5847b0dda232c1b286cb05c6045c3f187df011e2024461806f035e0e0419a88f310c504de09c807f11d623dc47888f5129e252417a88ab003e10a45318525081a0d4c1778137115601fc09c88eb11ee23c447a801f0cb60bd42148353123e100c42186ed02960c4c158414b85ea10a41a9891f0806210c16b8169081a23343f48a610c36270403180830b72052a09bc2f5123e100c42186ed02d2057446681370c360b441b387e30fbe06942c98300826f04dc328414b8d960dc209cc07f11d623dc47a894f129222ac05b86770cc204e422484390896194423d83ab0fca232c17183650d9604dc07987a70ffd04e645580b70cc219dc03f88eb11ee23c447a894f12920bd4214840d06a623340ae891f0926194442186ed026f11ec36587e30fc20c042c987c110f901fe03f897c811f0f0c11683e50c0a164c13d825f135605fa03fc07f07be0f74455861b02fa22ac03f83dd07be186c67d84691a220f4c1088d791b0e216c6e68d3905ea10a465588cb0d9636840cc8347123e098402080250b5613fc5ca87f30152002c49b898517f20da42eb851d18460c5404780d307ca21cc2648139035217842f282b3029604da0ccc07f1b42216c46583d30d96090465588ab07ba0f7c30d8cfb05ea246c2348d11042235e46c38dcd1a7210a411282d70806194420d884307760eac054800b022e0da42eb8c2300be184c49b8be317f22fbc28e811b180a0c5423d87a71836097c4e584d500de1c84394823f00da1d1418d867b010609641e38b950d160eba0c4c92706c905f617a86b704c904de419833481a71fcc054800b0a3a0c5469c859717c62fbc6028c1b13961c8411f87450cf6089412c408f97f226143f980a90d222f8c112859480bf074c3658cab19f608446bc805f17f2046c0698a1d011d046e0e984691a220f2c493860508de062202fc7850d96232c35185fb0a46096c445875f00be06ca08bc937130901fe03f897c81a32614435882c80ff0bd4455807f06860d14530407f80fe22ac00f809d836209ec1d382f5072202b420183bb076e0a1435b8429081a0d4c530841102d20ac4165820d0106148c4c281d3136a23a41e2829d047204dc13e8199054e046c08b817c80ff25f421482f5115601fc48f835280ff1b2c6bc84691a2210a417a88ab00fe32ac04e8dcd1a72089416b84030362106c421827b0152002c19486cb11561a8c29185fb056a0342194c98517f20da42eb84750a3a308c6c38cfb062a0aec1088be317de301460d89cb0e421dc2167c2cf1452009a116c3c310f217bc194409d92fa22ac1a38937130a116423181b108e6074c4da809d04f60bd400f8429074e1adc2018391076e02b4206835314c210441e28169056223a414e827d041a0b2c041828b022b04dc0cc8114841b100c132884313c6186a04ec347115606c42348d111af2089420d80a90016373469c82f5085232ac10688ab086e0d1c0d8897d0a461a8c17a88ab08520d4c0b486cb04f61e145338347003e100c421886105a2009c30d818b0ca208b41d5809d10d619c426881b912f61caa106c6cb130a2fe4292835306d211d428e8c2302ba361c18a8b9519f6084415d82590ee22fc40ee8498813b20b404e820c886f0d1c45581b108520bd46e684370bf6083221bc98517f2116423a86251b0e33ec4be82d719560da45f1850d0a3a2c84001841b01522fbc6028c1b0a5208442348d11115635e469c85d71846272c390877086cb232c4724351903e232c0f787fa863712ac50e84a28607) (q (ReplayFast.packedGroup 6 0x2fc428988cd083221cc43d85ef19562c4411289c317da301c22a85290a660ad406c86df0f0e210400387f111f60ba404c84dd09be222c038817a856b25fc5918777050a0ff43908cfb1a22332c19e853919c222144c885551a3a34c445d884f1b16366420e819704560cdc1fc8d971b1235ec1388d2d1a3234144e38cc71966067c4ea87450662308a097c5af0c3211241ee83df08960474201861b08fa210c03c82e9008a16ac1d7812f09410ace42d82d7089224bc260407186de05fa003c0d901e61e1c365844907ba0f7c2258439023a20ac22789f7093e0e7412f82a1138a01e403886a1000e18343ff42af8ef20682156c5090ef10a9e439887b01b20efa14fc98b07aa0d7a14ec6ff0e610a1e0618874850b272c1138c230952259a13ec8410a321f7205fc1790af202fa139c97f16461ddc21542418c7e15ca11fccab0abd08e628187a50a0222ac115423393121e442e0422d875625f20e4c6db0b6507065de8bbf130607240e0420d8bfe12ea0f7c98d125e243a0f2c1d5032506be36f89708353261c13b81cd0965067e112841b17662724212836b139a2f8c1ff819f12d6143a0d2c6330eea06da0ccc8cb14b9007e17a801e832b1bec3d7417d8cca05ea0a5c48d05ad049e2c88654804707b401140258d0208b200fc01f004a0b0a090c97d05021dfa08dc33d0a71042e2ff8844803f007c4be4101906a2182067c4850509017e2c6885910e5007e00f897f00be123401580cb019d03c645788f28197004c00b80ca817b0e9c05e40cf874e02f613080bc813b0a7c10f407f926a12f200fc05f0d6e1b2c00f885b07ba0f7c1d7861b04c2033c49b8272803f017c35b848d004a007c04e8183006e011c28f821b00fe298400b8343041a09ec0d8409d891a009404e807f06060b2204ec48d00be046c02f8429004a123453180f102021b2c15d88cb050a007c1a182d10806210c1db83bb10fe2614206809d0822215415688e910e6020c08581ae8237033c0098a60821710cc1194101891a25cc48f826c81e312340ef87ef02f9033e246861b02f9032e1ef8a6080bf25f402f80250585017e24688cb00be207c36581ef004a1e0c065885b019e032c42d805f1196207c36581ef01e21b7c2938101147605c405f84ff06390406465881f0d9607bc4c285fb02f620d448340f180be1e0c40f802512fe152c41b86fb1035033e4c68915060612d4304831106e615c2065c025058610a4531805f0f06207c46586cb004a10fc03f897f00860ef405386df060e0d4c48f80bd036209ec078898503a6040414d845912e6032c06780ff13e20d8c10e87c50f6d03c63c1881f11961b2c07885fb06a2241c2fe8521095e202c27387d30f6e172c52e407f8f06207c46586cb004a007c214854b106e206c2928353082a247c4b984fb0ace0d8c13d87b700fe16341b9405f804a017c16140d38d2a0afa02fc8cb0d9604841ee83df0c36017c1de82d7094a247c13080bf09fe0c7202fc12107be33ec1e98d8710b608442348d111a72232c3658cab1af22c84001841b0152002c6d08127130a2fe42eb83691846147418a805f089209846e6868b172a09640698bf103ba21cc4e589270681017e0908127130a175c61181d317f22c844bf83dd07be186c48d83d31b0e1b2c465885b0482084469c80250852100c328884307760ea41d5810b1642000c4bf87871b9a017a085c6130216373448a82e310462114227849f08721e9c11680f30fbe082c3fc84d505020afc394807700da0f343378290821732ac1b48003083602a45f18bef180a306c4e587210016147418a81d31b4233ec1e98d8710b611a468886cb1af2046c11f87a70e8a042c5ca815d0502248c2034127926e25fa090c42902420b5c48f8352824310a4090891f06a504863658cab024226142eb8c2308520aec590800317f2074c4bf821108d234446bc8025024e32ac1b486cb05762f8c20d80a917de301460d89cb0e421434289831503a608442348d111a7235e43c382991b9a361c67d8770824f049c1628844825f020c26b412786d22f8c20d80a917de301460d89cb0e42143428983151a7237341418cfb1b0e1dc2090c93712fd047630d8390822f23fc3f283a0822b164c45a83e482172c4400182590cf6240c2cb810b025d041e49c825f13ce1b22071c0e314a503f634f82a081d71e0c48e87e31255025e14d849c811f215c50c407f8306147c0f28a6080831eac3d886ae804b00944c68a2d117900c6365891514ba041c268857710cd009617a807f102a201401883df011e247c1c382611196010401284ff14ba1adc4be408f92fa232c01883df07ba216c03f8811100a203440a82f51156023c2a186df0c561b2c120825f14a60d743ed82ff1309023e03f8815102200c442d8a19100a22ac4bf86d7126e2614047862b012e1adc50d85d4812f00c403f8815100a18ac35b83af030610a417a88ab125225fc1ef83dd0c36216c4068a1f09b2062c13980830d8216e40bd865b0b1a1a02018c97d00fe0bd44558953143e20544068805102210a408b852506a600c404b8a61123e02f41d380a70d961cec0d889ad0315025e17a891f017a0e9c1de8043003e0bd415882cb05a21b2c1a486cb03de06c413d886101fa1bc428f8096818f1f8c18040978b6a0902018c97f00fe0bd4455842906a6) (ReplayFast.packedGroup 6 0xbe403c84a1010601ec26b817b02f20c0c4c0815b1305028605c878707be0f7430d89150896112442d848d0dfe15e40c181a102f60c0c4c081cb014223b40f589848143123422583df07ba186c05c857903060bd437f885b05fa06840bd83031302072c1e9821b1292253c4978d39197e0bb46558da108021b2c48a88c30422361c6bc82b501320a3436480f5014102e63c383df07ba186c48a83d3089611242468181075e064426b808304d228dc4c280b9006e00e43bc40b98032100417682f5059e1fd4250883511be20fc4c180b912920a12134c97f0892112c1ef83dd0c3606041d7819109ae020c42084a08323060403583ae82eb0a34154401982ea0f7c1ee861b0d9610e4225844910b6123413489810396006415384931086112422583df07ba186c0ba848d10b610e41348981039606442bd869900f2135c04184a0854f1b7410d40198892112c1ef83dd0c3605d4246885b087209a44c081cb032215ec34c807909ae245400c895311da153c4c284651035006600c88430892112c1ef83dd0c36135c04184a0832306441c842698d9624540c488cb10ce21cc143806b01e60e441058277130e064622c854f08c505d61ef83dd0c36112c224848d02f206043c3817507be0f740bc83a70af6186c365848d032215ec36589150dca117c2bd86cb122a1b941ef83dd10b626041538982832306643958981119a058c2038191130505d6231898702ea09dc13444638722254c0e4821a88bf232c26a878e854f058c0bc861b0ed6011401a83a70af61b2c05f82f712fe2104153871f055111661c8839b12a6290a15ac9150569085610a8bbd01521fcc5cb8b9513c22efa153c349054d0a1e1d38286804b00944c040e381c62622063c0c7130102f617280bc88ab1ea42cf44518f06288215fc3bd10861b7c17441678022059a05fc027017d092612482be887f28944c0443794c2262a219c6fb0dfe0f641c7436b906a0daa120c153048107f60fe89828393215c0e4441f85ea262a168c85705a1032e065898a812f025c4c1428b851626120cac783032906ce0d9897e883b24a44c5421985ce086220ac7890ab910364d8898887ff293c4c543fd925626221fbc98d097e291425a433f867e263219cc985067213e2069c8d101a503ae075898886370c6c4bf42f785ee1a2a17cc7930e2107460e889f2807f0be401f43e18f1215f21d2c22d07490f66246898a87ab00cc2bf422f83da1a8c1174267806a035a0f1c98703c6099a1e6c7830f5d0f1e4c5835313b210320c6c18d13010f160ea83cb11de11421d5c58911c10ea642a84b8873b009c1b0420d841a26321c0c9390e2d0dfe49787da86eb1bfc16e4371930e1254526436b90862104057894686cf05744c043658bea245c25f41a78046275c0d343519272146c43043418d72015c323423d931a254c3cb823d14961f2a198c5f5122e1302194c47306e902e64c381c701721a4a18fc98b02d20f7c1364313918205e208cc867023221ea180c9850c6617a42c142ff82ba101a16ec8cd080909ee13d893309f50b4635f86dc859f17fc24842bf857e1d120d6c5f503590b2e0228752859318ac0bf42c5922e1e5c3fa42ab8d4a0aaa0dbc6fb0f1906960d28773036d059e0b383d880372fac0ee8c070dd1006600c801b071d0b0e01c85a2857f089420d8bb313922fb41fe89d5033d0aee24b848d07c107ae0f589f281b322ac4c189811292253c4a98a2d1316368469c815d122a35e4365897d000e1bfc17a82ed05fa0bec65f8cab057e001c37f898b05ea24544c0898302ba28b415a82bb01b222f215fcd8710aa084445e88c301ea0a163658855118624bc45e8787056a02641b1828d0142097a07ac4691a2210f44c0898302ba2e5c3f980a900161bcc5d58bb313922fc42898827162208944e18bed180e1154294853301ea2e5c3f980a9001626044c186f317562ecc4e48bf10a2608944e18bed180e1154294853308d2344449b846712fe2c8c3bb8851050a0ff46118721182e332c3a28ce1196614dc6638539138e22144fc85551a3a34c445d884f1b16366420e819704560cdc1fc8d971b1235ec1388d2d1a32341467d40f5930a2fe428889031846089c3a2872119660fdc6638537138e14e44fc88851a3a155469888bb109e362c6cc841d032e08ac19b83f91b2e36246bd82711a5a34646828cfa81431b2c2b8878713161cc452d86bb00ca133c46c8483055211241ef844b075e210c420861b030625fc4a3817b089e0e743e682a100f202844c285a90d3e0b7206cc97f10821b2c47a812f119a21cc43d80d9051a220c07a42bb915628b44c5891512fa001c15a878705ea0bf417686ff0d9626044c1815d014e215445e86df025e2334439887b01e6036444183c305760a34143875d074a296a15dc261089a173a15ac7e50f0e24bc36f87d501190ace4448d86811b022404684e2850f20ac529412f9316108c1e984828133013445a82870f8d01c620f8406800f25f448a8953145a253c4a488ab00e2262c4c0898302ba1e1c2148353056625fc42d86cb080e233443d8873117a230c00340718f0e25f448a89811306262c0ae89531b4228b44a78949115622f447a88f106c21b7c09787870bf21b2c46182111b0e10f465f84691af226044c1815d1a722e5c3f980a900161bcc5d58bb31392))))) (q (q (q (ReplayFast.packedGroup 6 0x4864be806b024109664ed8258866308b43d1897c84eb02ec42384d6838b0f3443d40ed925e0cc204bc6ff05ea0bb414684eb1306141c27f82a905f60bf44fd80ed012e1bfc17a828d0a0e13fc07688e104ea1bfc17a828d0a0e13fc07688e1079627ec4c48915131a078413c40978af2234c013850f0a2201142e881ed1306108c0c289fb113a0f340e2887702fe1afc26e872702f625fc4c38097130a17f429084348a231b7c3ae446f88de132a287c28d0552136c02b85bb079a1a0a275c89b113e1d7213ac345117e2622076c6df09d603cc37f82f51306108c146850709fe0aa402282fb0eba227444d852509b6019426e897f01da260c0c1850f130205740fe89850176260c17d82fd13f6057413a898302ba0bb437f89870a222622076c579004e06142e780970ba203b40ea898503da19f40bd4525851a1b244c4450f8b1a143a13ac29504e903b616880ed0ae221ec097898c8a230684323886b025e22f2287c8090d7e05ea275c6ff05ea0bb414684ff055221bc436872f0e6601940bf86d509d61eac4c44507912e224c3ae4505931605740f844ff911a220c3ae41318c2204c2120c9850482250417543ab916a0eaa23bcd791af61dec455847689f32454461440f85da123420744ed931612341ff44c387be266a202c4950f750bce2c785be854f232c08a403b930200ec01b88cb09a20a9a160c98b05da130a121c645048626120bcc98d0f0e0b020b3cda1131626340e98dcd050619e203fc8d70d4e254403f40ab931612340e9815d061628ec20284a3147100a60ec81d7015605e4179802902cd1006200898685cb0e9c172894489b3261c24a8626879f006c4e5427d8fca09f218cc22d0ca1052614d829502910b361e78a0b05990b2e022831905d103fe4bf84d9059603fa13fc59904fd03f64c283390d4a03f2273c4cf0e59109602b803887b71b7c41c41ad90aa06b211dc3db04750d3e29685310aca332a09ac225069e270c09a436d844a1092120c7650ec609041b6857289b3010c1de80fe89a71b1c459849883f315e4201418d83f207d40c644cd97662722263c9cb03b6308a0a4c86913dd04d60ed81d3184626ea08fc149023e04d44cc44c591b2120a0f7c85503dd039606280e506b1130e4c584950be513066028c1a897f32fc21e89d0892732ac3908492897b12f44c5419f9756260c4c08b97033d124e6bc8cbf087a332c2998492897b10a4173841c89730f0c453415582aa15ac4e242cf816625f2045c4dd059d013e4bf804f09ba022c3aa44b580da1d72259c837070112c64c286a30a460322256c9770b6912a64c9898c894704ec2e3449d8b4a134a195c17b06e60caa24cc87b144621da249cce113c9067e379819e89232364205448f818622a201cc0370072255c41a8752890b24ec497859b1319120e1e386a906a5022e045847f00ea05fa23dc597054d080e66389c704063352237ca27099104ae3a9812b0eb5119e4bf884103650f561ea898088cb27041ee81b088c71b0c3dd445f8b5e18044678024833313440cc44598f0e26220c3c50b030d10e628d87e50fb910864bf8523106e1a8c2a584b08803076c28342ff90f6202446682ff1301063e4c0815d031d0f3646688d908150e36318828c8657214c1684317852e07ba185c2fd02b50be637f8360825f2334097427584ea273a167c76705510af60f8840b11b22282147c3df04c109ae40f8a5c846f262c17a8420825b133426d812c8433007c10c89808407271c11b876d19a507ce28d83170fb9078e2b08d2e80bb07cc4c3805d016625f202ec2cf057a07cc41a898b03c62064101805d130e12544c3898302da0a3c4c28523095a07b4135428f930e260c0b6828f04d50b3e0f9898b130e260c24a80c10e910af60f9898b130e260c24a897f01821d22101c9871306125438388350406137c4bf80c10e91080e4c38495025a174c4be898106e21cf4195898503da25fc291875e83c707cc4c38797106a078c4c584950e0e00ec01c881b016e15244bf87491305078e4c581f30302080c17d8983130e25f4059849503c626144be89870166125436f88350f2e0e043a4897e8407260c0f98987092a25f405988050e0e1b7c41a892f0f2e05b40f28203130e12544be80b30e91080e4bf84df046a0e3425d830b070226120f9c70712a6153c1e68988835317142e9416b930e06a44ef816a804300840f98202856b146c3f289330f0e28244564279931a09e41e742a7930217542624285923a22c4470426984ea178a0f8c98b08460f4c20541eb9316107400f89808323247c1b040f591ae03d20b1c2ed083903d642482bc817305743ab40a19312012c028825f0f0e139200cc3690c922612003c3df08960f74224861b014225fc003857900d6026426b40078f0e006437d80068133020c29a40078f0e0f7c1ee861b122a112c224848d023a0e3c23e884300f2001c26b80830941001e497878707be0f743658915091a112408e857b0dca0e9c07a885b122a1b2c1e9878707be0f7430d848d089204742bd86e501320be40bc838f108611ec05080b91186112c4c081cb02c60c443b58909008a25244a7897f0fc6097c15081f1000e1a84330847e81eb232c22f831c814302e43c383df07ba186c48a844b0892123405080f50f0e028437d801881eb04741c7847d1086) (ReplayFast.packedGroup 6 0x216c4c18629130e21342da80d51302299c2418897113222544498a49003e1e0c2128039106a255c26d875d03620ecc02d847508aa164c19680bb0f6a081c34a865f026603f206ac98b10aa26340c889828183262c42a898d091a216c060898508ea260c0c881b08183010406a80410a4625fc060898281ab14842da40c18302262c42a898d091a0104041885b03220d7c1b085af12de26040b488cd045a06c41f780c105620c4c25389c100c625f2060c6cf060a134418e40bb8b2603742654041808225fc44b8895108211fa048c84110c101064c481010082262c42a898d091a02441a18897112a2184421840312f902464c58855131a0404246833310b601041a98897112a260c52f848d004e247c05d838e8083262c42a898d091a0ccc42d82fb05fa0cc420588cd008211d42cc813f095101064c58855131a123442d83330662102c46682ed05fa0bd417d86ff0182261c44b8899112a224c524898509e6260c4c486cb13822184275883f0122190c31e80d50a0e09841a3823b0faa26044388921008102464c486cb05ea1bfc246864b04be024409c834712e6237c1f1404185d60102283c98d1382135e4b988708663262444b889510c2260c14ac98b05da0bec37f8855131a12340ae802702d2247c4c08183066206642da40c1931621544c6848d0182135c14a898289af135c0b6898289af1ad44be413f827e114c4c480f30796238a261c4d105b5040644b889502022622260c6cb103e1cca251c8cb0b2e1354034820689031e641ed43339316108c4c142af97ee12020d6c98b083229520a9c8b50bb2239a0a8cc011419053e157817a829b253c0a8814f029a054c19981ac8007000c4c78bab141d127620a895b0a0e2e5216cc50d05b106f620f842f0a2609440de447f90c22622044c08913110596151816488f7338c4c8446f99c627e2232cce30a6d0d3e3b7834e88bf1dbc66644498e420d3a113cc19044d110e60c8744842b08545f74431842a2fc2005c215001502a60548bee885f02a45f8441f8152002a20dc7bd086110563de8bec844b08942174405844a106a001c003085d0cd6465833486631ff419843e78c6a1fda13fc27f1319013e026804e862f0c5c4c64191940606421ebc46513190b0e30182c2879f14444c443ab90b20eaa1d4c405130d057e0af84c2872f0ea44c641ef83de26321b2c3651319058e0b1898a8597236416540f9808a07b407c847e859b0b344c641cf90b21272016c1cf09450086016802083931be40e4408f8f0a023a1bfc5ed08290d9e04183da866b165c1e186cb124e21f2168c7010f2a0b42172c2ed091a187a16dc9810d2211ea16cc51305b106f64e581bc85b30f3c0de42a38006106a05cc3d301710a264c28bf906d21302128c98517ee11ac260420992fe2c8c3bb8164837306e41c9420788de2602102c6df06fd069e00f8366821732fc663878081ff25fc14d80fe815715ec06d405980b225f2050c2eb133223543ae4085930607b40a181a680fb0e9c176839280c30ba42d78065119a0c7202dc4b50d110166050805913120c0c19a40598142262c055810b0dbe24bc05088f700fa1f4404286b10156254c330867711d621544c5848d05b602dc4c48059074e0e4422186eb08a2016c360862d10f61b440308073130601dc30084f080c301843aa84371305016607786cb0ef205ec31680590e150186034806509e20ffc4c1405b911605ec4bf806100b60b943a9407d815602844a988f711d6262c05b88431312042c1cb822d074e03bc365847d00fa0c72085c8eb10aa26242f786df125e1bfc17686cb0c5a0224144833481570284330898911960362050c989014208143c388cd10aa17e4422860702162614445897f0156260a102c8cb130102866d088551af21b7c4c5848d05b6344449780b7131211a43c3881d0216211448a8be3130a2fe40ea86090ce6181c32e866f0bde14341b48c230a3a112469c80a1122a1e1c42a811507ce1b2c3bc82890f1e097c26b40a193022e5c36587f30c5a15d4054820917de33ec2ce85a1180a0a8c16c8c1b1396092c044804b0bf2222c10d897f1646081c0c08b11061a08143bb84a10cae05944c7869910862fb44e6882b074a0e5c3a2826105da107c3b783d719560942044c78702fe097c05080890fa90f9e48a878710aa1b7c24683a705da110c1c983911086110437588610d6211444c183e701e6117a1f3c2ed1306009c0c883c904da23ec2d881a307cd11463f880271305112650b8450888b077c4004397872e11141c94443888611241c842db8a4e0d1429282db0dfe100c42180b713121284041818a85b7149c4c48525016e14d44c582ed0a4a0d14296854712fe1b7c4c480590f0e0054006892f016e01ac4e0818b010209d40418985074a1f242a189850bfe0b6c335810a8a870a3436587308a6b0d1420188430942020c0c5452d93121e1c0c1808f0a5a05ec18183348a630bb4132452d8f0e023c10d452793121e1c49780b707b6020c1a2818a8a4b12344c544278d3e0c0210fc427043d145e2b187ea866b198406c415582aa0cd2288c927134d078e67e856303c502964c380a50e9103be42b81a101de17e225ac4b50ea5143e4c285e90d46145a283c6f3130513fe3168a5289d71d9c4fe44d7811a219222dc7a1131910d624683d308b5)) (q (ReplayFast.packedGroup 6 0x26240428b11080a25f40778bab176633ec2a1897f164609cc3bb813302520fec036806900ca2efc08588350945042e08583d906460a3c0a5410b890210f45888405130a2eac5d98133085e257420f8bf708d614744be8331049632fc299833d0eee11a41088d8702b2308c5098a41140e14ec69c8bf7130a2c446bc8189110a2e5c2aa8217196a042c6828d1f1a6222ec4278d8b1b32065c6cb8d891af609c46968d111a310fee588897d010a26145d5898901de150c1398b2312fe249c27a81bb07f633ec21e8cbf162210144c28bab176604cc217897d0eee04a44ae841f17ee11ac28e8331049614cc19e84690de605646118a131482281c29d8547000e373425c454788d233ec21e8cbf162210144c28bab176604cc217897d0eee04a44ae841f17ee11ac28e8331049614cc19e81591846284c5208a070a76057437980d51b9a12e21fdc9810d22165c2fd803b07d605ea0cbc3fb032e0cdc11544b99a7225f43bb8cfb130a2eac2348bf7162235e40c48885172e085c65a810b1a0a347c69888bb1b4219e206ac6df0d96249c3c3885501aa10340e284b88a8726142f489f5005d06ee00f81bb130113d64c289390dbe17a43658927103e1e0c082883501aa03dc12480e70b4e13d41ac87410b6a015c251c6df0d96207c37d87350e62149c4658163130106ee0ae8985127217a402284290e8606ec01186c8853b01b4032829d097a1ca2191c01f0a4a260214ec4bd053a24fa0ddc985049213840f681bb064512062518980804726142f4851b0c6e008a212c9390a42120214cc8cd03e102164c4808513021a44465859708be0a6404289891302165c46586910076117c49383eb0072053c2e1803c853326144c583d30532103401c833484f72c44112897d0eee10545098307184502164c486cb13160f4c2118505078e058c46686ff084a151c2f489890d96262c21181630a0a23341e983c70dfe109411b815d124e25f4022803910e618b40d080f30b1e097c017854309c625fc13d814f00ae191c0fe87410109151e4c2892707a60a6420680390c411096036842487d7142427187e10ca902162758927008a097c271817b00ae0d0434183eb0a360212271c5090f12138a2a1c1270cc5044e49386cb0c5a207c3c1862b0c76044a197c15d065d049e17e85aa80ab013402a812685e7216417945379b4214941ff84928a6b2ecc0994249930a24e430742399b0e084468882a3083e10bc28983150a660cf429c88850aaa10544ae89cb125a281c68e8d311176213c6c58d9904720fec6cb8d891af609c46968d191a0a271c6638cb317560922296c633067114ae06288a28a4f2364214875c825310543cf895a824b04a409241eb83d6262a162c5f512a60b12254c98d07a6123425442bd919a03bc238409f813e16a415e452585ea129a28bc9c708dd11c63658a6a813b11c41e0809c864b2904192431399660c4a017c4df005d09fe13f82648a23256c4d945078d6227aa264cbeb02a1117e0348065099107ae21481ea8627117c18944f58c3a185c47d431f996622ec22f831e87eb262c1e983f487f309743004365931a21541b24337866e36841fc44098c32282c204435590b20d52191c15d06450f4637c83d081bb215406e44f38f0e2422273cd1108d234646988d2d140911ee4c28bf906d214aa192ca07064a11ea272c3691231132e5f181aa898711c42368996852725f414980df015600d452e44ad84a22f8c00d44a7931610a41e3448393160bd406543638fb6237c1b1447f845a0e4a007c00f0b3204921c0c8410701115602380490ef20f42044c92f01111096032872e87e30bb41d3811c83c7145c0f143ef851a28d208ec48d02390f6600f82f713010f4635f857082e705cc4c1408589ea021427b433385da23f2198c77702ca04cc4e58a0d098e308c6008159172a1052182c48d06090cbe20c840e863f34c468e8313940e11ec2b28cc6804713d401184f2860b262c2bc836085b70a3427383be844b08944c78bab06d90a56421832f14060e4a13fc2ed131509e641a805a81ab22d41e1825f0a1603520e3c85507b226320d5c9b31232110c09fc369055d04ce4e4879f000504c628c87d88203232c34e40dd922a1e1c40140d59312249c27240bb8b5e0d7c31488cd05b6261a020c98b08460c7a01cc0411316225c44980390dfe0bd406a803910aa262c05d8987131a0bec17e81c7091a26a44c140d592fe147c25640bb931600e442a898d0bee02ea060c9811196130a05dc98901aa01044c180c1130a146c4c5803905f60bf442a898d091a292442d86cb0176057414a8981012e232c2c985068177262c01c86cb10aa263424682790796216c27d83f100820bd444b86ff112602ec2da897712fe020c524812f12fa20f405383d100c615e206ac041130603044c2851b131600e417a88970dfe224c42a898d017616d44bb897f08460bb417e8a4904c2247c4c4813d0b9e04bc0d580f3025213ac4c0864b09a2177410340c1931600e417d82fd10aa2634246885b08ea184413f84530952173c48f8989079603cc09788e28177020c290851f130a04c44bf4039931621544c680390322260a01cc0410072262c42a898d091a216c290898508ea06c201cc98b10aa2634246885b0072108c4c14039878e262442b88590182262c42a898d091a) (q (ReplayFast.packedGroup 6 0x34142b181e31a3e34cc129827102ee09346d08476824f04ac0b989850bd224e4318824902561b2436586ff024e1ae441f883111aa22740b788c710520d220b9c153108606442014153920e0aa41748779098a00f20a4c883038904ae4c2893904920e32093c98512720924318809681130bb40c84065892e20344a888051022252c40a806505ea10a44c4840d034e02240734065930a08f400e89390bd21b7c0b9806505520ba4095876302a605240ba885b06b2169c0a8851b024e07ca0bac985047a007436f823502c6057408789890dbe24e416889270d96041421c84710d5a0b6a032c98513021a442cb803b00c9052615489850dbe04ac0a4823507a602741af850506fa104c20b86df130a24e42f482a905d2069444e8241067213dc0cd81ed01061fb20b9c4b312fd05be4c285e90a5905660228138826b284c09a81591845054e45888810481054641a86fb02e905363b3845f0eb5052e41b8138829324e42f486a30a46143c25883e9060104960f48124827325fc2a581b2824f109c4c2411d930a2fdc2358150821f2334205410b899e1cba083c6d50ec206fa007c3df001d03de6558cbf087a1aaa076c7150e321262073c6cb124e24fc02986ad0591037e49385ef078616da06ac5a702a5001637a89050009021665f8a41010902ee65a8cc70f01013660782431819012e025804d12bd027e00e898d08b200744c6885501d9021621e8a06805f26344988364803b00bc0e9801d131224dc4c2405583fe0892029c353127e216c2694005800a070200ec01d03a600ba00ec97f131600bc4be8053003a10a40a582f5088e037a00ec02f130a039c4c4897d00a6262c0ae8055042200bc4bf8985003a2c442028b23041204cc2178251083e144c263824b1956112469c877708d22eac1398129010a02ec07789390dbe262c0ae844b00b20dfc06a84db02f60af404f803c8177373405d8cfa81cf26043488597119617ec01d845f131226140ea80e701de05ea06fc91f06a502ee21e8cbf195632cc66389c71b0e36846bc810a80ab261402a802f13160f4c2fb835e80ab26043488597119600ec22f8989027200e42fd814e803b029c4c582e505da00744c48601020d014e02a8053131101564c086910b2e00ec032898480a701544c5815d0852014c0dd405580aa2622042c1491426308c131826880cb20d42fd86df1272214c3e885210ff501560938691130a25fc4c5802f12fa249c3c1810500aa26140828783106a049c348898b010a25f4017897f130a049c0a6898b005604143c18927106a165c34883f500820f4c21181730da6019432a81e11382142c12e800102fe02ec5338725087d02162fd845702f6175402b84db0d66021442d82ed0b5d015646586fb103e1b2c1a48a5d014e066431d83bf006a20bc02a807903be07840fa80df017e043c0008011068613d408e85d5087d0196034806501ed05364c5802b1316077c0f083af07f1049e4c48cbf005e2c8c588897d080a0824099842f04a2131c09a8a41083e144c125834f087a08844c086f3172e26142358bf712fe1ddc6d08469029a0b145d58dcd024e32d466389c708de14ec0b78981131600cc20c818c82df08fc6838d1f1a6234442738d191a5a094c33c414d931605742fb83608273249c2cb869107d5049e24d89bd12a901b603680650e510476211809d12fa029c0fd81f50bee0f5c14980b908da04341d6410b867a0c4c29d88850a81041e4c085970d22041c4c582ed008a16c41d380a706660a541a28343068e0644147891f0dbe24e422882dd06ba23ec22f89e8820f24dc4bf40ff8a320242073c9390dbe1e2429089070272039c39f86c881ef260434884f102de0fd2044c98b05ce07aa042c6df127210e41e1899d06b21d042d3810680cf108c1e9832e805f262c042897d008a2624017806700da01a40328b39177e022426d84dd09022c44202841f12fa08245918133085e144c5d58273025225744bf8cbf02b2308c4e5824b01ee20d425140f799f611a44be81271a720134025895f162235e40c48b9701ee062436f86cb124e1e1c1008855125e13e40a680d912921a3415084e306c625d40a740f79b9a08e407b8cab051e0cca07bcd111a7214da017c989023a02144be8989021603dc07f81e7184600ba08ec18913010226032806d0d9610a400f81a71302014c1ec852505ea0f741ef828f0c360fc418c893f0e51014e365881f0539014637183c3051a18840e2837512f100be67d86f3197e34e43658927080a107c6bc8189172e0894217851300a203bc36f86cb124e137c1f0802f0b6a28bc2c783ab05e6230c463828504be0f0c285851907c61c3438c896111ae15b408e83ec80a325fc591830d1a22256c4ae89cb0496061c4be87771622089467d86df08d210f469c86cb124e0144029840d01121e2c6e68333195608e20c3c18710b61b8c52c418782ba11a43658927078614dc6e68855038a093a08ec64f030d03fe214801f07b20bd44c085250d96249c42d83dd07be0a3c37182ff023a097c1e1882b0a160f3a07bc98908ae207c08586cb124e25f43c1863b046603dc0cb89270d96207c3c1863b0786115c07f4197930203040cb40ff808a049c0ae88350f061b7c37d82f30d5a1b8c01788cd10b6124416e82fb07060df4242836701fd065e2da83348217) (ReplayFast.packedGroup 6 0x10ac24e8053130505161258144833b0b640a2405393661e7c029417d87a205f2017c02f1305061e49c81868337132c3798018832f26340cb84ba833326344978855122a1e1c19f4197949612da0c8c989122a11e204dc9850f3a026c178418d8de62602094c9ed025103360668a14830f22d44ca4049809205ea0bcc4291305001612b800482eb1bfc37d838e80332f8c5ca822517d6260402982311232095c5f181ab1232001600c800482e732ac18f413f941a04fc11340bb817634120b7c57709e5059642a850682bf0844099415588620772038c98b082201c20a5c14b0449054e1e588c482a31b7c1c0414b8f3e1332025cd190096267a017c0030f3e00ba0a4c93b08a5051e42086ef064d04ae6bd812a828b32fc21e8532826b09342ab4133909e155a095c84f1b1904a668f8d32824f347429e41259a3a34ca08ec41f0a39044e286851c8217107c28941058a1a144a07fcdcb0aa503b66e5850281cf372c28040e59b9a154a06fcdcd0a0503566e685008183236420440bd873a262a04fc30513150276292898a8113122404e40738322262a024c049058501962c980d480ab1ee44c54053807a106a028c1df02bd010e1928084807b089420a403b908206ba005c00b131500be0b289c8804708b41d381988017002c24b848d131a17d448b81c707ed00765d58a0e80172624011801d1312216c00586cb124e0bd421481a7127e21cc2c7802f07b225fc1f083dd07be098430d803b003e12f44c0403b80760dcc089403b8632015452b80e6804726342fa88bc80172624005898d0bea22f2005cd79005e25fc65f898908d2249c00e885b1642002c1e9809f0dbe008c379815d03ce1b2c61186e30076007442d8989124e1b2c371809f005e25fc3c186d702a100ee69c803b10b6249c36586e30dbe25fc42086ff0ea60aa446b87670ec60a3412f850b0a320f3c18d882902aa03b201dccfb031210f4003803d172e06d46e688d91622058c0298cab142208e2011c9890312260200ec02f12fe002c01d89890a4a1b2c1f0892702ba210436f801d0f0e24bc42a827d00a2022c1ba8a56803b1b7c07788410d960f84493815d131a049400e803d07fe0f343f886ad145e0bf417d802304c2121407f403d90820ba201dc02f12fe260434885970076262449383e1003e21042da86df0202053c2c5809f11020ba2017c989005e26342fa88bc805f002c017803d061628ea01ec00b005e007401e830b02ba029c36f81250fe2098415f8403086620d42538752807b00bc0058125147100be4c081891311002e4c2803d0016123401740238dfa0b1c146810a801700f44c285e91312249c039800b05ea10a40d386cb004625fc29186a307c2010c49f809f0a1e27d42c185750c16295c35185e9011e039c445881f0af613a416781b880ab1f94285840d079e1e2c18c404392fe019404f814a80472624005801f13020f640d3842905ea261401e8073014e0ef402189390046015425280e705ea10cc14784a680ab0f6410c83df0179002e4c2803d131201cc005805480e726344998178801726144c4801d0112030401e86cb01be01cc6558d3908d62fdc5d5800b0a3a361c21e86f301ba37341088cbf08d210145d989c9085e0944294853319f60cf40c48b9706da256c08e813501ee32cc25f8d051a3e36846bc853e81bf249c3c1881f0c7624e4082819502a2153c27085b501c90306365815d0dbe029c493803907a6019c17c812f02921d4c27580df081a1f94285878b074a0f3a044c6df1312249c01e89850bd2260434885970bf603bc465819d007605ec12d85210a12185431c83e7120e135441f8831122501de37f86fb12dd00f64c2803d00aa2622032c3d905ea08641ee874c80ab24dc4bf403d930a019424b85e9131222f401e82f505ae0f641a28343051e10da01ec497130a17a44c488bd003a11a449380a71272019469c846b17ee1b7c67d80891756002c28e807319561b2c0778b11080a2ecc02a842f04a214a40938d11126e2c8c19880c1131226140328497011201cc5888cfb0eee34e4334866b007a0dfc3bc8da100ed0306124863102561b240608da10252001c6e684928253054c42182950e8e24f4500847d0b520ab2060c9850bd204ac36f82a90eb2210c41f883111aa1294060412780ca262424b89850bd222f400e808900e62c4407786cb19f61b7c49380a70eee24e469c86ff05fa368403b82490c6204ac36482a90eb220fc41888d50182051c1d2816f051e247c4408891038903064c287330e620514267830102de148415c4077887a32fc4c2846b17ee2eac005851d195610145d98055085e09442948533067a03bc2f488bd003a11a4334865b0cda1a8c335803d18462c8c139837f02f6272c09480c1035203dc50986f3172e036429d8cb3042e373425f823f0ab501ce36f85e9117a00740538939074e0bb40158333052a1e2c1a28343051e247c2288a010ea61d542d383750d0e06b403b80731302165c103408980ca262424b89850bd222f400e8cfb0dbe1ddc69c83d3024e125c0448332824f049c58880ef195626142f488bd007232fc24b801d08d22fdc334865b0cda1a8c335803d18462eac591837f05462ecc099842f037a09444e580f70ef2053c22480c103520cf43798b9701b214ec13d849b042e37346598203047e)))) (q (q (ReplayFast.packedGroup 6 0x50c4c483cb14021b2c4258491034a27da0eec989131a123436f8159127225f436580c3031e09d41d7418f931a12340ae8361127213b44b982dd06a6294c46c86df02bf169c47d4159891a05741c18261051e01cc47c8353028608c20a9c06d130a25f417e830b02b216aa061c06b02a6212a04ec5f703622702049c0930f062622049c093032a2622049c09312fa205c05b8079131a12340ae823b025e2624019809f06c20de42c240938a9a153c2da806d130a24e44be854b12fe0c2c4078079131a12340ae832b030a16a4130808b0dbe23ec45288d9127e262449c8817100e203c24686cb08720f0c20e8348811717dc2bc806b0dbe09d203cc0790a9e1534036898500b217fc18b407992a606544c4406d80da07540e981ee80db002c4be85d718460da45f186f300da1bfc17682fd07060e2417a8cab1a2232fc21e807900fe262203cc28302be361c6bc83cb0422262467d878308d21b2c40f80e3172e1fcc054810b062a14cc08d8bab036a006c4e580f70d3607cc68c899f0dee071448c8a0f0c9a2c8c0a88bf880df32fc65587f30152042c18a85330236089400d89cb01ee1a6c0f98d19133e1bdc0e28bab06d901b6036848d031d01b60ae818f06c201b407986df106a05744be89890d9601fc04983cb1242057c2d582f7061601144bf854b0596121c1a9893f0ec60a44106406d931201fc03c897d00de003c0ae86df106a26243c1809d12fa2624365878300f201bc0ae86df106a216c1fe87e500da05744be85ab0df6207c1658a31080d01b60af8a3b12fe01b437d881f011628c41e1825f0c32123c470409d8df602743f882dd09da12d43a9826b03ba011402b80c30b6a16ac34b418f8dbe26340f7879700ba181c30487fa81272624365878301e61b7c41a815d0aea233449f82dd0c3210a442d8875116a0ff412f86fb096901fe22b895300ba086a03cc97d0016057436f883505020f2c4b2820b02be01e44c481810b560bdc18587830d962474490804512fe152c03f86fb103e0b2c243808b07420d4c49f876305220bac12f885b10ee1a842c4883b0a3e1fea037c98d12ca07ea036c3cb03f60f2c2a58837085225f417b82f502ba12344c487830d96007c107818f001e24fc40f809304c2101c1e3885b14760ebc4b180ad03160f0c041806d00de12aa0fdc98d12a607ea107c42905ea0574079893f0ae907ee0fd898c82bf002c140898d091a083c46283af02bd083e4c6806b068a02b40c5820f043a0b32017c97f16461ddc01741ff86222992049c3cb0b7a024c1fe41db83b626340ea81cd032e24cc4c241fb8f2e0e5a0f2c98d126612ec0ff81e4836322ac0088015039626341d781b10c02260a0d8c1cb131a22ac0088015075e0f1c46c8989103e06c40e5898d1156004400a83af094e260a0d8c6fb0d96296c061829f1305030e3658011002a26341d7801704c206c449d86fb106a1e0c1e388d90dbe23ec4c185af119a07ec2d380c3130a26bc2ba41fb92761a1412f83b10fb9072e4be8953130e22ac0b082e112a6261c4c48915130a24cc0fd885b07ba0a9405981ca83f7254c4c388ab131224545238017002a091c42a86fb03f508f646c826c84730ebc3f8423380be05ea118c8d9140100ce01a803304d500165f18004845701e414942278f0e064210bc2171315088e6c382b300720f92110c98b042f085c4c440d1930a24e415c80d0842f085c4c1421f924a0f2c4b284fc842f25f410b897f0bae24dc4c241f183e2027c466883d0b9d085e4be82171315038e465857500be164c071407780ee15ec18e4217860e260a086c10d0ca6130c21a420d90b621da104c48d078211cc10f41ff931a24cc106418d930a0da45fc8be3054602a414481fe827f260420c83d48017002c4be4005800a063409f420388c6261a0ffc003099107ee4c5816105ba07764c4881f03b9079e4558953014900165f18a0d000a04fa0eec6cb09fd06f605f86cb0cb1047608e810b08d62f8c054400b83ba002c4c3415f805a098205dc0bb03f504a6503899f025102166bc8cbf010a1a6c45d86f7133e346419d812b02be03940f381ea825306f409481fe840307744c3800b130507ee0e388bb12b2156407281eb01aa25a408441f3848a07ca09ac3130dee1a6c4cf88bb1a320cec09a41f38aaa29440fd413584aa17ac09a81f283ff221445d855503f725640f9c0e503e506e62f581b883eb267c45d82451a322564099833b0373042436681b91b2e0cdc0f541f3821203540f5c22b1156088a03ec843106a01f20eec1dd130507a628f832a83cf03541088108824b232c163828d0247135451a404b99f60c4c37b8cfb13121a6c092804b0245072e45581d50cea072a0f1c16b12fd07764c581dd0bae26120eec98b092a05b400586e712fe24dc4c441bf884a06fa0e3c46913fd06fe02e8296831332fc52081be8087010c0e2818917c5071628881c189ca0abc22141bf887a06aa0d3c469034d02ee65f80ba837b34440d9414b880a052c4c141bb93060a8c29a40ed9b3203b206fcd9901bd04266cc810881cb368407240ff9b4203fa0dccda108b9049e11081268367119409341ad867a049a0d5c2210a71069e232853a807b00f44ae41a584ce25f2030c4b50dfe01820cdc1a5033502262168088801f005c00741a5805e1272029c02f1756) (q (ReplayFast.packedGroup 6 0x2624000848d003208dc4c04019800208844c3801f130500060008982802f26243c383031196089c24f87790061005646582e28003000441a897d080200644a981b713110006246897d004e0004375801500ce0ccc4bf897d080226044c483030cca051a00ac027002a123400b897d0dd607e442183d300420bec15886e1131224543c386cb009e232c2508205007201b40378889111e220c046811900aa016c26a8076809f108c1e9848d078e2602013c97d004e26240e9842307a612342e7816901e6043c42a82e2804f186c027897d0c3626242008027030601ac1a2808112fe0c0c0be4027804e027a027c98102ba027c4be89890f0e074c03583450102018c4bf808310820c82009c97d001a004c05685308043050423a804f131208844c3897d00fe1b3c21183d3091a01b445b83f300420c24199891f081d013e23a8989122a08844c380590dbe24bc3c386cf03a60504246897f10821bb40488083045e01bc38d8097009e227402a406d80722454246882300da21ea037c039054e18b4036c98102ba0a6202ac3d3091a015446c83c7130208844c38357091a08844c3897f11b20f4c1e389810cca0f440a34055930625fc110898707a612341af898106ae01540c1817c80ab25fc4c187870442261c1e9848d06be16bc05e8981119a000433283571082222c188817b06de1b2c411878f111a1374174403d80720452012c6fb004a2634200848d003200a44c088350dbe0b4402a8989003e207c03681d3130a0d743f1803c80db1b2c46586df0066019408a88b50b26216c26b406591960a3409186c880ab1e0c4c44025931a08846118401003200a41c180731b0e01b44c683830802262400c81950dbe254437d891f091a00a44c088cb103e009400f88350f3603ac01e898503a600cc02a893b00de1b2c4c08a2700ca15d40a683cb0786114c42d83e480df01bc2008989003e216c14781150b620114092406f86a6149c3b187650e460a34479832c80ab26340148981003210043cd8989003e00941c18195123e1234075803d130a074c03880cf0dbe25444a586fb119620d41c3837b07b60ecc04187df01421a3c15b80550b8617140f4897f091628ec14d89b504121fb2036c989032a25444a586fb1302232c21e801f08d233ec688800b17c62e54075821109821d8c1bb8d7900dd01962c985c907dd01564c087c3018d00f636f819512a2252c37d8835084a24e42fd835d0baa05ec1ed87df025a18bc03280a0804b1c144c4879b09dd0066012898d0442261c00c89850a9e015443584571311009600c898500aa075405b85ff130e12540c98982803301540ea80190a9609bc4c1401992fe05ac01489810032262400f8982803325fc0b5854f00aa006422a8310803301544bf816b0ce6308c0148b950fe62c8c001842f0eee2c4401e89cb0402006465f8a410216092c1a7806d1a22009421e8cab0dee145c0938989087a11a434d8d790d96205c4038029130233ec4cf8d19014607cc6c383d30aa2038a012c813100e203c36f80250067045c4c4402592fe05ac014898100aa021c2a785b500da0bb4246866f0cba205c4c1802b147600cc2d783c513122334047834d004901b64bf816b0a9e01544c683d10621015602a807500f200a44c088cb00da015411089870a9e2624365832b0b6a16341aa888710ed01e602a892f131901d649c898480db15342a281e280ab26244c1805505da204c40b8819016e00a44c0807500f205b44c3854b12fe153c2a6805500ea05c41d382ed1026206405b80291302065c0368457123e05ec1ed839b0bf60d5404183b9130a050c0e98a3b051613ec19485ae80f3065c200854b0a9a153c00f85b512fe00ac22b83db02f6175436f80330106073c13c818b047101d62468495057626344c3854d0a9e0a5a02ac813103201544c684bb130601d44c3854d0a9e0a5a03ac277092a05b405a406d922a05ba02ac9890442261c4098817101e00a44c086df0a9e153436588cb0cfe16d408181150b1a0d2c1f24033902e09844c4818503422132014c97d0066261c0b083a90052206440981da805300cc01484d9130500a64c1897f00da0154019898712fa05841d481d703b215e4110898d06e226144998495016615a439e81ed10aa0794402880d102a072c101802903021dac1ad804501f2068c4c480950552058c49f8075077d01b6019898704421e5c4c640558066261c110898d0f2e00cc4c3897d02c20ea40eb81d90af208844c68371130a24cc24a80b30ad21cf40f682c100aa23340cb8805102a072c101818113120e8c0c8849f0d9624544868a31019201ec2bb40338066260a02bc03501c208ac23e403380da261403c898d012620340a9809d102a2014408808b00da261403c898d091a024c4068153013a056449c8815100a20444be828102ba2624365805705da0de41c580c301b6035c0d2811100661184362897f02720a6439c874102be15ba02bc97d00f2024c4c486cb00da26144c6848d101a054c04e8159127220544028811050205741b081b1011e063c42d83df075e186c0c1806b0242015c46c84290dbe10e44d04057927e1cac149811112fe04e402b80d0811710840ee897d131a05640ae8379011608ec097809f131200cc2e6408b86f225f4053898d091a24e4140815d0116004c1ef88f9118a) (ReplayFast.packedGroup 6 0x12e1a3845a8003039c00080d480130004004404980020022023c787131900960008024808b24cc4c6404380020212020c001026900fe00081288073000407240378002037a01ac001095100ce00081668063000416640298f0e2632013c0010505005e1ef802c802b24dc4c4400f8fe602a4144801b02a20962004ccbf131a12341108c2313062eac005802517c634e40098215002a26045ca8017068e262467d8d111196002423486df001e216c1e983af022a35e46c3802b044a25fc590819d02a204c4507818d023626145fc828d0d922214326890509ca11ec02180ba801f263400b86df091a002400a898105da260c465898906860d1c01280130442261c22882e9008a16c41308185001e0bb40398982801f1b2c01387130e121c3c3bc8033120e261400780f30aea081c1e5806908a61b241e180c51215009e36586df1302263411089870eba1c8c38e803300ca164c2ba8207079605242954017802a26044c1898d091a009400982ed074e0ccc1c8839901620ebc4c488c509f60f2c46586cb12762634110898712fe1994421805f0dbe03bc09b4015931a260c176841902ba030424680250026002436f82e9008a16c41d784ec80132104057807c800f101414489830152002c5f140018002262a002cd1108d226e2000c009000a25fc0008985000e1a8c2ff89330442148c420846710ba137c47b809b0451002602c8007842e261a002c97d000a260c24680a51312007c4c08029000a260c24680a51312007c4c0803f05ae0bd40658260800b009c69c82211a22308c4c38cbf1306002c5f18001130a2fdc4c48cfb0f0e11a40028009195610f422a80151b0e01640a88b230546047405483150a66046c01a84ad139603dc34d88bb04aa00dc4c487870002261400a822112fa002400382b5014e261c4c1848d108600e44218989001208844c3897d000a115402c80a7091a00c41a280170dfe15e40c2817b03521d3c39f88cb0681005e2528016806308844c38455000a17544c480010f0e26144be80a7091a00c201cc9810616057401c898300162604003878700022614246844d0876110413084450b8e1b2c06e821f028603643e6865b05a500e61b583a502ea24543658855089e26845188490806f00dc4c08b970de608445d58555141e071437b899f1a320cec6bc81b8806f08143ef87e3130e261406985d5007200dc3bc86fd05bd00e64c388d511ae23cc4cc869f061d00de10286df130a17fc499875d00b61d942d380e901f900d65d581ba8063210c46586cb122a0dac0ba802300920a1a00ac989044225f40048007004e11540028001130a0ad43c380a7130e260c24689150d9600544c1848d089a0d1448f803505f207c44c0867f078500561cf8031130200541d2801680630224053835f0a0a0a0420b80350dfe17dc466841300d60434055805714b9005636589151266260446583030ef205ec33f84d10d0e164c0668206801300144c4822112fa009c0538983091a00ac03e801306660ebc298891f007225f409f8787130e00044c28933091a016422a8321040a08f442a85d50fc61f7c0fb824f0c2e0024078830e800b08844c38059131224541108987000226145888787126614844328183056a25f401380a71a721ddc2ff8c231306123425787ad0f6600c447a8d79000a00d44c08037002900160058be3080a02a44c28989056a11a467d8d11197e361c0c38151064208445d5895f164601f40a5842b00a632ac25682d90336001429786f70312012c0fa4039814e00de01580410a6100564658015023100d61e9835f047615e200ac8cb002900c64c48221130e011c01b821a804f20d43cb822112fa260c0f38001130a261c2ff893300b211540df86df00ba0aac2128803076605ec2d48029130217542f885870d3e1bec40d827911aa047a010c843106a100a00ac4d5063900064c1802112fe00040188981009e26244be848d03a6005405683450132018a010c00100622604027898912fa12344c18019002b245442a86cb119616bc17e82fb13a60f22000c983002a2334013897d091a00840538001005609fa000c98912fa00c44c0802710aa1e1c01c82050fc224bc36f86b1094200642bc8221130e115448a848d0d960004375896f045a11f418e807b09aa13442ea814f03fe05fa000c9890d9625f401889810002215401c84a101061b7c49780190af20a6c0278787091a114405f81f702ca00d40a186230cfe0e1403b402192fe21044bf8051044200c44c38059131222bc22a8787004101461108987131200c44c08455122a215408086650b1a051a01cc97d004e029c00c857913121234421807d03f20e4c375822d037900864c3897f01ea2604010820505de034c1504015806226044c488551306003c07980148063014402a803912fe2624027878700021234018892f0dbe21044c1815d0fe20ba426e816480ab00e44bf898912fa0bec02a85790c3624bc36f80910106160201cc97d0072015402881d10af10146028813b1305015617e804f04c200b44c140398072013e4c4800712f900e6018898312fa009c05380010dbe2624365878710aa12340ae802d02b60ed43f8826104ca08b41278403093e210c03083c2806326244be8007091a0bd40bc83c6804f08844c3807f131100862e185c5028d00661a281d08003))) (q (ReplayFast.packedGroup 6 0x112004c0010331001e00085ac800b0004014400385aa00064c5898312fa00940008981000e0c2c1088777001232ac1108c2300162f8c5cb87f30152041418a815d087a001469c898919f6000c025804f005a09841478d11001e07245918185002e055c4cd86df08d2272c0bd89851b0e050c22489071402046c5888751033e0102001c007000226040098011091a002c4be8025000226040038989172e0034591800317c62fdc3268d39087a0024655822118461fcc0548105062a0b5c65f853319f6006c4e580f71a2206b46bc888508d21bcc5d58a0f0382010a009c009000e12344be802505ae33ec1108c2300162f8c0008b970fe602a44c4800d1646000c00d89cb01ee10f46558105062a32fc299898106161b2c053815d000a34e41c884031a2215ec42186df08d206b434d88bb02ee004c24680328027261449c8351120e21842da814f010616a400983af0fe201843a5400d887a002465582211846002c5f18001172e1fcc0548105062a001c246897d004a0b5c65f8533130208440ae800d000e00044c0893700222612006c403126e03ec4c28289036a07f44e58d870019004600c80170af1001e0008981172e00244be80251a72002c4bf8b21000e0bf4016822118462f8c3f980a90006006c4e582f519f603dc4c4848d1af232ac0828315089234440d68885126e11a44c2869b117600ca003c97f000226040048cab0442308c0058be3172e1fcc0548105062a2c84001801b139611240ae897d087a00942468211000e02e46c384070852262465f89370019001e00089810826105c005815d12fa1234012897f000e00b4201884305021bcc5cb800906c2361c00884a7076e0eec1ee83af138201ac009898901061b2c49b81af130a1814474820f042500461088d79195608846118be30fe602a408283151642000c00d89cb089225fc21e8d39197e24b40068bab141e14440e086f7126e33f401f400d925a34e41108c2317c626145fc83690c9a246468886f7131233ec28b81b308d20102003c00919560884611800b17c600045cb87f30152041418a8b210006006c4e5844912fe26044be80251a720bdc4c48cfb1af210f45f18d11126e11a408d898517f222141b4864d1232010a000c0511196005400081df03a607844c285fb00462622000c2211846002c4c480011622272c0034001803a005446586df000a12344be86cb01de00046c383d3003e361c00a848d001a004405e401f84c200d40108973130a241c1194001842225f40128d391af210f40048cab0016014400f8cbf125a3444234822118462f8c20280a9020a0c5429981ab110a155423482111af2344469c8cfb01ee1a6c45d895902120002011c6df00120014246897d0d9603bc49b817b12fe241c0538843004201541a18659017d004e009897c803b08446bc8d11001225f40128d39001601445f1898919f6007c23480f716221a6c2028007117602a4082814502362214099801d02d2005424683611b0d00764ac81090001005646582111af21b7c6888009195610f4002897d004a34e41108c23001601445f186ff0bee0bd465f801d004606140bd898919f61e2436584690cfe2c4420280a9020a0c54299811b110a001c4e580f70d3622ec0998039021225646c3803d0b9e097c07981070029008e17a8cbf0bee0bf417d82111af210f41108c23091a25f45f182610c3615e40c1818b02f616d404185fb0b1a26145fc8369004e00640898d8712fe2c8418a8533175606ec0aa864d1396246449686f700461b2c01d81c30061008e67e803e802b088c0bf85150fa9001e5f18405015225f4003801b002a00ba00ec6ff10ae06844c44013815a062a004c97d004a014424682ed074e004c00e800912fe0e4405883af1312086402481d3126e2612004c97d004a00744bf848d00260144025898902a226140e98009003e08644c082f7075d0076246897d00560162002c97d006e25fc0538b23004a34e4005848d0dfa08446bc8005131211a46888cfb03020984005804f051e012c6bc8211087a2f8c01b8b23054602a4082897d12fe1ddc0128d390442308c2468483197e012465583150a66046c442801d08d212342418cbf00162f8c59182a3015204141108c2319560c54299811b12fa25fc3bb80251a7204f46c38bab0376006c58889cb04e6014c020401d8b8e2e54007830d1622272c0298042800b0b5c199898919f60014011896f072a10f465f8be3054602a40828221184632ac18a85331af212344218d110dbe11a408d8bab110a06ec00d89cb01ee010c34d88bb006604cc4c28bf700720d443268109123225640268056800b10f465f800b17c62c8c15180a9020a08846118cab062a14cc4be80251a7226045cb86f30006006c4e580f7125a00740e286f7034e267c44281c7117604cc01c8109000a04aa02cc3331286013c004401d9646007202bc0971b0d00de0288665036a0884611800b17c601443328b970fe602a400d89cb05b206044c0802d0dfa137c4be80251a72123468880370dbe21044c28bf9046a0da432689191af20d3c4c48cfb08d2046c442816302e600ca016c04b051e09840a8802d130900de49b89888003000401b80ec8073000401c80fe80ab207c23f40538336260a004c00912f9006600c897c80a310044be4001800207aa027c1df04c1) (q (ReplayFast.packedGroup 1 0x262a000c001130a000c0a8897e8007262c4be8989000612544c18009014900060008988800726244c389850006002c002800680030004023400b8002) (ReplayFast.packedGroup 0 0x2624004897d0002261c0e6898304de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00080a000000040001000000000000010085000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00080a000000040001000000000000010085000000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00080a000000040001000000000000010085000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 84, 86, 91, 100, 156, 174, 205, 207, 215, 229, 231, 234] 0x4a00080a000000040001000000000000010085000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
