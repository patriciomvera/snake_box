import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x85)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c848))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x116a2b)) (.fork (leaf 0x1d61ec35863) (leaf 0x110619430))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac5282d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13e2444788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xdedb624c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1161a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3945686d)) (.fork (leaf 0x102a03) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x122814)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c638a7)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a25449815) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea5cd252)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e43a869) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc7d8830e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac568ab)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe45c124e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45582b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1de33c5786f)) (.fork (leaf 0x13224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd7da8248)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf1ddc256)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x6a054)) (.fork (leaf 0x1822844f821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d638c5586b)) (.fork (leaf 0xee1cc2b837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc4581300)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de33c5788f)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12781e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a433865) (leaf 0x132834))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x123896)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c43786d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x11a804)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x112a23)) (.fork (leaf 0x13225c4a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xee5d5254)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1a433847) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcbd9031e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde1ac3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c678c7)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13625c49883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe6dc638a)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc5588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19623445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdbdb035e)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239464869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbcd722e2)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca19431845) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x108139) (leaf 0x4f01e)) (.fork (leaf 0x14227c4c821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63bc758ab)) (.fork (leaf 0xf21dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc2d7e23c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b45288d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xdfdb836e)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae34c63857)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda19416825)) (.fork (leaf 0x1722a453889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd1d9c244)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb1d5c2b6)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12a8a4)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 9 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235462895)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x130830))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc9d8c240)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a22c448889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe5dc4250)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x19226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd9dac248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39833) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb9d6c236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235469895)) (.fork (leaf 0xd219422825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2102202402803004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d632c5586b)) (.fork (leaf 0xee19c2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc658523e)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2d4568a5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e638c69873)) (.fork (leaf 0x11318f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe2dbe37a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd5da4246)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xb5d64234)) (leaf 0x1121b1))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce19c31847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcdd94242)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x129822)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61b43582b) (leaf 0x134838))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63d4798d3)) (.fork (leaf 0x19a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdcdb2362)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63bc768eb)) (.fork (leaf 0xfa1d439855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf7de825a)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234467891)) (.fork (leaf 0x1ca1d432863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x87)) (.fork (leaf 0x1822844f899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de3ac718ab)) (.fork (leaf 0xf21dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11e80c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023846c8d1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45582d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdf5b736c)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c4b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee15c1b817)) (.fork (leaf 0x15229c52889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021f43d875) (leaf 0x140850))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb0d5a2b2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xeb5cf252)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa34c4a855)) (.fork (leaf 0x390360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43a839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x120810)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac5d8ab)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x128820)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235464859)) (.fork (leaf 0xe21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023c4778e9)) (.fork (leaf 0x19224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd8daa248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb8d6a236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14a864))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12c828)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1a432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x72064)) (.fork (leaf 0x14e29451883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfe1dc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11f80e)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac3282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144858))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe25bd24e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3ac678af)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c437851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb4d62234)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce19431843) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde19c31847) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121892)) (leaf 0x3783f0600bd1742b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac668cb)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe75c738c)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61b435863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdc5b1360)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xf21d439855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x103163) (leaf 0x12d8aa)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xea1b434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x5702e)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d638c658ab)) (.fork (leaf 0xee1cc33857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc357f2fc)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2bc4f88f)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe05b9370)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021fc3783f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd2d9e33a)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee39c53867)) (.fork (leaf 0x10716f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb2d5e2ba)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xed5d3254)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c31847) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12222408809)) (.fork (leaf 0x16a2b452825) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xcad8e240)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13625449883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21e434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023c4748d1)) (.fork (leaf 0x11e23445883) (leaf 0x142854))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdb5af24a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x126645488))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x14227c4b88f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35469895)) (.fork (leaf 0x1ca1a432825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc758723e)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de39c578a7)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e634c59873)) (.fork (leaf 0x14224447889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe35bf37c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124818)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a844))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb6d66234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf0dda256)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde19c23827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x1111a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xced96242)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d239c728e3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe95cb252)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x1622b4558a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12681c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbfd782ee)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xf8dea25a)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c234467891)) (.fork (leaf 0xea19431825) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21dc39857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc157b2f4)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023846e8d1)) (.fork (leaf 0xd618c2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b45588d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2444788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xdf5b724c)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee3646b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x1171a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x104a07) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x122894)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c53867)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc758e3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xeadce252)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa34c62855)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43a859) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc8589310)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac578ab)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe45c1380)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x114a27)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd85a9248)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61d439833) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xb8569236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf25dd256)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635469853)) (.fork (leaf 0xea1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x6d05a)) (.fork (leaf 0x1c22844f821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63ac658ab)) (.fork (leaf 0xfe1dc33857) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc4d82302)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d6394718c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3545a895)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12789e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1722c454889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043f879) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd45a1246)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021c437869) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb4561234)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1141f7)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xee5d53a8)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1bc33863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121812)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde1ac3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1a233c668cb)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a625c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe75c7250)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c237c6789f)) (.fork (leaf 0xda1ac3184b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdc5b124a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239454869)) (.fork (leaf 0xf21d439865) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13e25c4781f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x5602c)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21dc2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc357f23c)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2b44682d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15e27c4788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe05b924c)) (leaf 0x1181c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a453889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd259d338)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee39c63867)) (.fork (leaf 0x10416f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10914b) (leaf 0xb255d2b8)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xecdd2254)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1a433863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xca58d240)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc3382f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba354668c5)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12e25449883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe65c5250)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b23544c859)) (.fork (leaf 0xf21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62b45588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1922a444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12581a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xba56d236)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14227c4d88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235469855)) (.fork (leaf 0x1ca1a432845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc6d8623e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3945a8a5)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e638c59873)) (.fork (leaf 0x12223c46889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe35bf24e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21c434867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c678af)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb6565234)) (leaf 0x1131b1))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf05d9256)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3646b857)) (.fork (leaf 0x1ce19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xce595242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1298a2)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac2582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2b44688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b324a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3b4758ab)) (.fork (leaf 0xea1cc32855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbf57723a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf85e925a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c48851)) (.fork (leaf 0xca18c22825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f899) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11e88c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45682d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e27c4888f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xdfdb824c)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be35c69857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd159b244)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb155b2b4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12a824)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215422815) (leaf 0x120890)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc3582f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1288a0)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21c434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023c4768e9)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd95ab248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb956b236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12c8a8)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca1d434865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x73066)) (.fork (leaf 0x16629c51883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11f88e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x17e2ec4f89b)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe2dbe24e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd55a3246)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c437831) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5563234)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12b826)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcd593242)) (leaf 0x1141bd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac678cb)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a62cc49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe7dc838e)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b43584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdcdb224a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x10e1e9)) (.fork (leaf 0xfa1d439865) (leaf 0x128649276))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d80a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b866))) (.fork (.fork (leaf 0x10a163) (leaf 0xf75e725a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x5a034)) (.fork (leaf 0x14227c48821) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d638c6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc3d802fe)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b43582d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be33c4f88f)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f63cc71873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe0dba24c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x123816)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce31c53867)) (.fork (leaf 0x108a0f) (leaf 0x139842))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10d1f7)) (.fork (leaf 0x114197) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeddd4254)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1bc34867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d452825) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xcb58f240)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1be35c678c7)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a625449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x13623445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdbdb024a)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1e61cc29833) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbc5712e0)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x13e26c4781f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba35469855)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc758730c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d639c718a3)) (.fork (leaf 0xda1942682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1622bc568ab)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe3dc037e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a899)) (.fork (leaf 0x1d21e434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x124898)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61d439863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x11b806)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce19c23827) (leaf 0x131832))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1131a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcf597242)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac728e3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe9dcc252)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd219c32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19a2b44680d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12689c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc05792f0)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf95eb25a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x247a178c17705e10bd66928d651a72353a179ce0708ae3822178c48d089e128c26c42e79c92140472542e58fe22a443f742e38fae2acc3ea42e19cb205e472d42db926e1e9416d42d5902e0b5216fc9e513f50b7653b838e85b727ac44d892485b3073411242d78cbe249a16ac81502c9067e0cf8a0c85a71a9454f86a685a30e3450942cf8fee1fe451142bd8f06285a158c39114250abe505868f153e1a320fdcc7903f631ea156c7e915661f9a155ca0b0d1a1f64085825c85530be41ca42a78eda26c44564247848e2842152c44714d21122151c5390a7e0a8649b865f12aa0a7e3d2891e852f05e4293429382d209743bb87ee80fb01f42e28a10851b283408f84b303250a2625984b50d490a1e505857d0d6e1a5a13dc16f0dc6187c30c4277823e1102139c6e3136a2682138c16f0c3e199430c426d845e297c114426b86ce0d8c0b3419983322832134c6fb04b9099e507861f0dde09963978731144509863f58ab10fdd097e45088a302c909763fd87f502d1096e2be87fb0fb509561e984f08483214c120424986320c6c0b14247826a20c4120c85702d108fe50686af153a1aa211ec0dd01be059a09aca11105a04d44184237860a0c040b1423580ee02f2116c2ef05e2059a111ce7b1d1506860d08cda843b068466c42198342335a10bc1a119a908560d08cd282fb05f45f8421382fa2fba100c17d17d907de0be8bea83df05f45f4412382462f8a0f3c12317c107960918bde83c7048c5ee41e182462f6a0c4c1891789077e0c48bc283bb06245e041d983122efa0e3c1891779066e0cd8b66838b066c5b241c383362d8a0e0c19b16c1027604e8b488323064459c41bf83222cda001c003165506160018b2883032c6c0c08185161906f60c08b0880af280c02b41bb942e272c3c088d08373204c50983bd071906ae50686af15221ab20d4c31102c5069e31a86ac834b1acc3128694808301040b140d381a628220d1ccf30f0633d20d0cccf000233420cacbc70c5a2f220c9c1951419063e50480d1004203520c6c8a5114e05920c4cbb902de2eea091cbd717b2048609086390246285a090c1211419060e5f98bf502ff05545058661141905f65f2817317cd002e5b5800b0316066c5d0817d16b22d9c5bb800b17462dfc5c5417d97262e445a78a4316a1002e0d081a303362da40c58b5b03262d340c88b3f031e05fc0c18189031a05f40058e891d0e2b3a005c00b15b905f60be8aea831b063457a418983122c0a0c1c183162505fe0bf8b22831f063c59841a396d62dea0d0cb7f171d06060c08af702d62be20c0c18115f5066e5ae817116bd062e04e8193169502760cd81a1031606140c08b1d163e2c5c5858b0d160e2bec04e8af88343000c596419b83222cea0c9c1930006063c597419383222cf2001cb2500062c9a0c8cb3302da2cd20c7c17f03162c820bfc18302fe2c420c1c18903062c020c4c18d03122bca0c6c18d031e3a1c7428acc831f002c56d418d82fa2ba20c5c17f030a2c3a0bfc18302fe2bfa0c1c18903062bc20c4c18903163a147418aca8317002c56c418982fa2b9a0c2c17f03022bf20bfc18302fe2bba0c1c183030a3a0c7408ac8830b002c56b418382fa2b920c0c17f15da06040c18e7f1cfa2b120c1c00b15a506060be8ae082ff05fc0c08e811cfe2b1a0c0c00b15a905fe571817d94062b7a005c9ff15a100260048a89001505ee0048a87001505e60048a85001505de0048a83001505d60048a7d0015001e0048a61001500160028a33000d05ce0028a31000d05c60028a2f000d000e0028a2d000d00060008a2b000505be0008a29000505b60008a27000505ae0008a25000505a65028a01143d059e50189ff143905965008a051435058e4ff8a03143105664fc800a829727cc005414993ba002a0a3c9db001505164ea800a828725bc005414192da002a09fc965001504f6442800a82771e7400341398f36001a09bc799000d04d63cb800682671e5400341318f26001a097c791000d04b63c7800682571e3400341298eb6000a093c757000504963a8800a82271d34005410f8cae001a086c655000d042e32980068213194400341078c9e001a082c64b000d040e32480068203191c00340fd8c8a001a07cc5e3000d03de2f0800681eb177c00340f38bba001a071c5db000d03862ec80068197175c00340c98baa001a05fc5d1000d02de2d78002816716b400140ad8b56000a054c5a9000d029e2d28006814b168c00340a38b3e001a050c59b000d027e2b88002813b15b4001409b800e15ac0024099800e15a40024097800e159c002408d800e158c0024087800e158400240838006157c000408180061574000407f8006156400040798006155c000407180061554000406f89ae0022036c2b1000901ae154800480d30a9c002406784da0002032c26b0001018e134800080c304c4002405f825e001202ec1270009016e07c8000808303dc000403f8152001201ec0a5000900ee0518004807302840024037813a001201ac09b000900c604c80048057025c002402980d20012013c0670009009603280048047017c002402180ba001200fc05b000900760158000803700a40004019804e000200bc025000100560028023000d004e002801d000d00460028019000d003e000801300050036000800d0005) (ReplayFast.packedGroup 6 0x85c0e084b91971070623a8cc6837f06fc1008191179e07920dfc18317f506f60de81f703c607645e641bd83062fe20c2c1c108ba11a40df8185037a11da1e4c87f079228221c4c869071103ee0b7814f023203ea263c3a1098d11661d08a111362131a1e1ca0d0d6611621d2c17b13c227d214fc937053d0e4e1c983c3074915860e4824d0a72056c11842df82da0244039400980120b7a2afc87f063506960d28a0a86b70d64534835a8abb089c52b822a8ab7283c37b8a930de90c5e4518316815705c405545598d5228322abc6af141911062208a168aab1bcc50745538de2283a2a8c6f7141d001e00387548a9f1aac506454d8d5a28322a5c69714150cd619a8a108a9300043ae454782ee25c20bcc17913bd151600287a08a83234450b40c18182281a1cac395142514ee1c98a128a5f20bc508426f800209ba294c831142105d60ba88868a4f05bc07d43338666284219bc33714210cf619e8a1086770cec508452582da01ca062c0c5140d02f605e8a068187030c503402d82d600b2159c005056510962128a148887110c50b444b8896285a224c449142d111e2238a16832f065c506452382de1862131c00704c514864588a148a2b1a4c50545138d1a282a285c695141514263478a0a8a0b22cc50a44ff8dde283a27cc8ab142903460688a0889eb17f450444ef82da16e2276c5ff141113ae2fc8a0889d300242a841dd9416197c49b8692838715fc505419183ba070c5d78bb1174e2e945bf8a0701ca2e445cb8b8316d606420e1c1c316fe2e0c5b5819089cf093411844e5942e146450b811f06c113861d482b0871b27b41c644df98521aec61542a7854e285226ec3dd02c5136e004852f0aa1035606a8a08834f283435981a689b3283411f81010d6e05a226bc85f10ce288a26ac94d12462ad448d447788ee2c62173c2e71c9d134e1738e4c8387070c5ce446988d22d1222ec45d16a51346508876d10e220b2266c6a71419131e50883a90eda20d2262ce2b129e38b225ec00502cd12e665a8251196512d66448c6518d912be6a287fd1a8d12b61c68a128953047c22444a78a32022c0f544a183e607ac22480350759015602a85931411127e498842e893b170c438843d84ba10f40b4419d833a283224dc9af135a288a24cc2f90725125e1c98a6b0719125628c81ea891f1eb42bd87d6890719943358164888b075c0ea816287bf19e433d816486cb111450b436189820f7a0c5c16b0aed062633a866f02c905f63d2892f0fbd048e31186ee81b3016c032816281a728240698a4101b102761b283611441002e241848f02fa048c0c08bd50312002c5b5809d16e62dfc5c3400b96fe062c5c58b9f00162eda247c18317fd120e6088c0083bf060c5fe418183be120c0e18b9f0302062c5c64483976a070c5cd8b9117262ecc5d38a471749070e0c08b8916d606460018b6e8303000c04e8b748007070c241848f0322000c23b8180891f11a45a3448388ba2d5223bc47714122c542c98b1688ef2c5402a8b1688eb33040038cc288e734040028d0288e3343c3d48d1088df11bc5048dc307923702237cdc110fe370a236ce211272388a173c2e71c960efc72442e785ce28520e2ce6b02f639b20cdce73001239d20c5c09d16f2066c22e818b16b102760e2846d08d20272236c45d16ad11a65a08a0f168601f450341a399ea068c50b829d19e5119e50789b308cb18ac377445d969e02545a844598c6a1aaa21ec7690fbd10e6437886d144509d600082b704e910d64f08935123910ce4a3892d124109d613a826e8863283c3158a0f13661ccc37a442f92462adc48e442d8dea283a215c62b0de910a670384671c11109e4488931124103de50885c310d603da211c7a5125e2482210c3b30fcd107e3d983048833283c4da86f08817283c08180fd0de1101e50686a9020202a40b440f79422100455c88328197282406580f70bf1100e1fe86fd059d10064158a1087ff1bb45074101941a0e1c08086a887fb1c04382825c87f736546cb833110d228421fcc99f1572269a0d4c30d03510fb64e5889b133d0f861a9806906b10f7e14c8440879f224c44a8164879b1a4450543bf937e283a1dbc1c902b614e41268224876b04740f543b38f5e1ec40b240558b2a015450643ad88a611540b343a590fe28221cfc82d14210e5e27d83d909e10e464568a14871f381c4718e0887172194435816887132194430886b02d21b0c51143878d4a28321c2ca17051e114c1c1c44b149e11121c0c11703fe07b21becc79040a31ea1bdc6cf0da6288a1bace510a3e394a173ce491c960b9c4db8a1086e3394428d8e5286db1ab454686aa85b7252c16d436b85aa267a1b4cc2f188900be0178a0681af035c5044357906a28421aac46d14410666506819f149e06621a8c2cf0fb10c261848a0a868b198c3108618867f38d40bb8e368673297411342d984960b62198cd9506d2365a197ce071c1223a44758168865b05a43b488348657284c1c88a7507190ca66b48d7e864f197c4aa87a505ed0c8e6e681751b9d0c7e4aa89268633395418c431b94260c3c1c642e185c2397a18cc2e11cb90bee17d8a10862f196431b827a862b271c4e18a2286171cfc3a382d885030a043b88a148613042c083868c860b0e3c509430181e605a217dc33914c60cea17bc9211586)) (q (ReplayFast.packedGroup 6 0xf241de82610b0e282231ecdad0b4e087431e4681942208ec2e68a0b02d224dc33dc7690fbe04e41ab467982d210f43b4867595161f72338c3c9077a1fac337c591141119b61e483bd141216443f5825d0b86032c29446618c56282a215ca0b047610ac507440b881616fc0b2465780fa02f2078ca0f047610b43128a0a81d72e9c5d280eb01e2059a32ac52302c90426084842c8c3b059430e85228ca736346cf407580ea1492328cd8d1b3e36b2327c21d1bc119360a982248c97284c1d1830505760adc222464984ba05a43bb87f08c8f0e8418246458ed61f6a052c509014a142a321c483123907760ee864195320f3231fca0b0afa24dc35b83cc8c7b16ac6f086331bde37fc706463b8f02252c3f846399c56130c71646338af211bc17084d3037e0c640f3462f889e2882300c601142d188e1268a088c33284c29d8a6d0609185e32c865d02c9185662c8c6c8c23180c55786108c1b15f430646118b1225543f6460d926e182e3ec8aab0fb5180e2c489550fd505f612e81690ed605f207ec0fd0ab5180622784ab089117fe50983a10a7514161c881090a0917f605483cc8bf7282c312855b0216142c0bf82d88bf324bc3b6832d8fae029c3ef42479422091c12085c3065917be50a892f111217ba252c4a5091517de32f8a0a84db08cc122826c8beb08cc121822a8be7282412680d0877f27041df8a108be313fc071842c8bdf28542e085d48bb309842ec45ed942226f426841d383a607442ba45e5928e24ac49243638e52196c392427d942209f41b1833c8bc7056c0ae81a88bc319c433681648bbf1d843b98548880f28344a486b90ab104b63f387eb025a101a2eec6670cc605920c5c57b0315176e1eb83d502c5176650b811f0a3213943f787eb053a130c22045d782d209743bc87f08bab285428285210ed618a40b441378a4204dc1c845d3911a223c0b245d18eca15222e7c7290cd21c922e6ca110b86155407c8528836706b40d9826a8b8b072407d45c191be23840b445bd936626820fac1f3148a07d22dcc6691262249a26ec3db09b90fae14a826e8233046429343e987d60fa40b145b7877a0e622dac669126e10ba280c4fb09e10e0e1c18a16877f0efc2808a14893f19a424f45b3936222444d045778bce13ba1d7c3af10e228422bac2c5058e058a2b9c897113205922b8c77b0a9115be6cf8da1066236246b68d768ad7285c2288507089515a650b8519023a11022b3c07b018115966f48dfc843337746dc82188ac736646d441a38346362a2a1cd731b15133e6b98d848997352c6b044779a4234d223acd211a7507de23a81f688e311d4238446d98fe324a1e5cc7f19310d1662a8c68842b31546374183830631120f7cc07184107966038c1a8383068c2bb8d868347068c2ba8d748347068c2b98d628347068c2b88d4c8347068c2b78d368347068c0e081e5042a33920d1c1a31a4507060f081c10ad632aa0f0c1e10ad232520f0c1e10ace32020f0c1e10aca31aa0f0c1e10ac6315a0f0c18308ee311a0c1c18303de30c20c1c18303c230720c1c1c703063022039c16d00ee072c039433f82de2264373834482f71cc40bd886f128626ec4fa42cb93de23da02cc3cb00b10a161e582ca8447133c14241bd8a86132a001c003172e06f42368bac838f000c0e3822317310b9e19f82e68af315e417345b19c0a384a2d7ce031c2516b67028e108b57380c70845a99bc637d22d3cde31be516966d8845c8b47364c6d245a19b2236922cfcd931b4516766c88da28b3735a46c045999a82355a2cbcd431aad16566a18d588b27085c696456d8ada34b20d0cc9f0341160e65081a08b0331dc6464213989a3182005c00b1879000e109800316e1084e5b68b848337398c0cd41e79cc2066a0efce631ccd06fe7308e6683030604612400b8302002c6134191837e302a0c0c58103be084c0f3819103022f4a2c0c1bf181d15fe0df8c0c833739940cd42e19cae0b82173ce4505cd134e72084d2867f387c19f45799c3a0cfa234ce1b08d111be70c846888bb36fc22e421d9b7a0872191cdbb064611bc6e343238646374a2bbcd710aeb357c2b9cd490ae334cc2b7c1a31a3d085e67782168adb33c410b420199da080225ccceb040107de67481f688e7339c0fb447199c607920d1c21508e211cc67081a319ed11ce2398d0488e311c468941a1996206820f1ccaf03c5076665681d888eb32a40e042158ad6085423a8ca7097232da23ac475198915ae648856998fa159e633856598a6158e6218477985a07be60c81e1830630120e3cbab0379060e236818303de07845e58ba9038d060e0c18bf688db2e54111cb6d170106165838184838b2c140c2419b8446066c0e28e708337066c73c4223844611b40e28e6e88db066c73b433f867e38cc2368e28867f0cfc71e446988d238c42368e2688d30cfc71d445d88ba11bc6e5445d8646375a10ec21d08de372210ec3231ba9086610c846f1b8908661918dd0842f085c10c81a319fd08662398d0c842f11c468d42018402085c0d18cfc842f11cc685420188e234620fbc1f70402068c67d420188e634220fbc4711a2d07960f281f7034633e20fbc4731a0d07962388d14834306840f284b9197d079623a8ccc83c708740f184b91979078e23a8cca83b308640ec84b91975076623a8cc88383) (ReplayFast.packedGroup 6 0x2ce50589370d0a147c5048a0f046608e411d83c90166282c49b851f141e08cc11c823b0ff209743fb80f106121c0c37d87c3074a0c5450b811f0c5e19b40f640b38fd61fc42c385a31136270c45d89c70efa175c4d0848301e218944f0830902161bec27f81c30a8e01f405680b30186288c30984f48d1738042d886330d03383470782f31bee37ea328cdef070637841a7821d1b0619421bdca090fee001c167837b0c0a067c02a84ea8cef0aec15b86aa8c7b36342d28d9f0c79001e16784030c0a001a2d1c5a3142d19b61a683828cc31d7c2a4461180c60c14308855d044e283424485f712aa0bdc49b8a0a8c3b048428f88c9142e0a7436d40e181c202fc27546119426018c1828a5d0392072c11485750c22055450589370bfa0bda308ca0d064e282a2fec94b0d2e146450b45ef9bf6382a0dbcc29036e30aa2eaca17022a115415244fd89be305c0f2429789fa0a5a2d1c29d0c5e0e0a2a6cd891b351416507855315321552001cb7f0005071650a8891038a141411d82ab141e282c4d98931086217c409b8521021e05a405285f702fe283412582248a0b071450a889100c60c142ae8227141a122433b8955084513464d98a0e838b284c031853b077a282450a88910c320f24182892f038a073452e81c90396283c2ba89b30d0a147c28286d3141a25542684505845208ec1558a0b026e17c4193825d02d228342c385d889a319dc17b4459838602f2155c661141d071650a892f1122018c29d808d012e073452e8a0f0d1226cc2ea85ef0d0a043c082810d0a3e03c41558229141a19dc0d54185838a070c0c2440b9a4a34e21bccc290d9a30aa1b8ca1706e235f46c685a28603245c48889a080f7284403d836705f50aae5088a0f012e023450a8891125e18a42ea83910aa623cc140807d07060d0419d429b9b2a0de46cb41e98ff61842031ca130742284403182ab07720b440f489b5141d07a61d183a1075e153450685f7058207a44a682f7126e282a0f4c3a307420ebc2a68a0d0bee0a6c28283b9142e07a428c829907460ebc1d08a11142a102c2fc845909a20d7443283008a0b18fc365429b8742284414d89b5141d0a6e1d08a1107460ebc2a68a0d053617f40f485048bfb28344a681a714150a6e3568a0e83d3285c14c851907460e841d7854d141a0ee42fa83a7073608ac127862f12aa19b40f483530536283a2a6ca110bfa26d4507451d831a1872205c3a3075e0e845088a150a0a17e41208458853708ac12783a307420ebc2fe8a0d0bee17d450883a70736285c28e8681142e08ac1268a09049e089c1d183a1075e17f450685f70bea28441d3839b0b0a162c34c85050c5e1a2c50b8a0d0bee056c23f8a0b08161acc0b6854d031a0484318844702ca0a6c358468b85ee24dc505468182020e1c34c81210bf219b43178a148a3b147428786848cdb285c1b28a67089117f6508855d049608ec1128a0b141e055449b85fb0d0215f42fe860c8bf7283c505823b01e21894085850a8713282c31286cd0a150aae50981c903961b3a031ca130742284403189b5141d018e50983a307420ebc2fd8a1307460ebc1d08a11039a29740e481cb0d0a283c28f82ab0452018c52e8a1307460e841d781cd055608a450786850712231c466868d141a19b433b83870b22015436b438994ba284c1d183a1075e073415582290d0a147c0e581c90712147c507866d023e1a340a884c30d7a1aaa1c4c2d10aea1b4c50683271415018e50b889b1296272c4e389a10d1a2784506866d0cee0b442ba801d0d161aac495806306ba0d4c0498a090b2204041c385590712232436c83568bf71ba4508823b0d92283c1558a0b01e224dc38085fb0d1e28344a9869c8dd315741138a13075e0e845078a0d142619b41688489064e282a373cdeb1bf51b6e31783648db31ef43f646d794121b5604980d08da71a5c34642ab941e284411d86c90b9a282c0788625126e1c0427f82ab0d1e16fc2bd89e5031a2682336c3bd14122844506867712aa19b42c88100850728443b789ff05051b3e1dc82c305a1190632085148c7f08ec31f46c98d92283a365c681141d1b26508868114161b1e3fd860c84a7094c11446c5914a1ac2327c121119e0a74283438b9b2a0e2c6cb40e381f2038c29445a38b4615bc2d2864e8d87254400446c1926e24720bac61302e91afe50786250e5e10b2079c35701e60e7a282ca1511221db449785048d7b0a5422046b18ec61522357c4c31419141e50b850708a20d92327c5a71b5a1a943278dee83f3285c0f6844908a20eb422781f914411ab611d8a0b126e0692161c2c3057e058a355c1c90396058a354c7eb155e1fb2353c5870fd50c9e49b83268d4b285c6fc82f30b5637fc351ce0d0c651a8666e828119bd14764e5851d142d1a7e6da83af1b6d1a7650680f11416040c085865f0a991a6e66e876f19bd102e5078a0d02ba282c0b186b300021534318840a8d171a2c48f462f88a218ba34bc94b0d2e047c50b469987420ebc1234697942e2554261844100c6058c00e86958036064a349c76d11691a4663c870318f51a3e507823b01e2282c083810b0df624dc27f850b074a16fc16784830ec61f7a346c15302aa282c14f89370d1726044904689942a22444978629054d1a1e11c82331441186e30d85228d0b269456189a284c3))) (q (q (ReplayFast.packedGroup 6 0x12cc2204461942e12cc224433d88c2238c50b433794220cf451e8336875728441d5827f09a228521d5ca1107560cf2369c09306b101f603e8a068d9f1b844da89aa8d9b26d427f46cb8efe1522333c5f10bed181e49b892688cf283c370846687c312940c783e102cd16962578d4e865b143c28f89a682731f7c196813902d1129650480dd0112035205fca0d0e7a02fa246c48d0949161e17c83b90b0d164e049835282230444293406d80da059a1b1c73f06c5071e00181c701ca2e422bfca13046e15420c5c5e90cce16340c545798a6e16ca199ca11066629cc19a417382e605a2154ca13055229bc24c45478c0e169210cc5470c0e0862191c607064506560ca857e88e3184423844738c2211ca25cc611097107063088592832306540c84181832a06020c2c1850c2206540e041e1832a06140f041c7832a06140e34003832a061400142138016084a0d1c1950c2206140d144c5898a15e2173c4c505cd11a6262846888df131423745a98a8e16a22d3c5470b4d0876303821c88bb181c6d9845c8d93151c6ef46c38a8e3782140c76f05022842352c11d0a4d1a8e0b181a9052a0d4a350c14d02a2058a34fc11f03e51a7650881650d221d8c1cf469b82b605740b14699896a314462c46978e0e1c0c0b442bd87720b4214ec29d057914be3be86b08a5314bc55585288d23203c408816485f7284417c826b05f51a3e2c8895b0fcd1a3612881f080fb01f4507468b8a7e27a42ae467b856e0aec0b1449994260e8424c4679941e170c38283fe8ceb28441d082fa892f125c509466d8a32047c0f64651941a1cfc2ab464d849a08aa323c11f0339191637081cf049608ba154ca1307420aa231fc3df123518f63d187a702c918e649b86428c6b1e94490446391c6118c50b463394260ae430ec3a305bb0b741584613925e2492302c729141d002e0ca8c010c0a002a2a3cdd91152376a0caca0b032a283a262c4c5142e38b431c85468c231a6c3508a108c0f1a7c5034605832206022fec63f0cbe282a2a0c4b109150c9650b829909621102190c23b055613fa05ec999131a1502022c325064202f2017c045005e00b21b0c361142d17de47988f102d1130e26184b3123d17ae0a98155123916c603d827d02cd168e26184b3124903965d380e51749161e1d083988adb19ec508455594161adc0eec65f03b915463238a12808700bc021802c8a8f2554506451d926e0b5a281ca0b127e18ac15744f5899a283408f87ef0fe20154261819289e724cc1d244cd92aa16443f341338fb204cc3eb437b941a014450684c1023e05440c943719416197c0d2418982ca0624318851c820f13fc083855485a70b4c5064343941a1acc31a84cc810b0eb41524075810a01d2197c50309e613c218ac6070c0a288a184ca1305820bd61dc84ac841b0974322816880c31104224828f00c2059a105c25d0cf1080612e81690ed61f7a0fbc6750fbd071628784f0834b282c3598625034a2a2c2a5418381c2032428240f5891a2882031c24b0c99001e50980630a7618641e481c50c2208ec11c8233141e282c00383bd07620eec50480f507760ec4125822502a605fc0c1889b129624dc4904183942e146408f862f06ca0d340f540f5941a17dc4aa86710b221f9c09683870ab2187407086b50d8603242aa89af135a0b3a064c0c901ea13aa078c6b302d102fe35a855881670d0c1a08382800f184450581c51426018c30c83050a76369c1de83b1077607240e585750cee0c9c50681cb0392082c2fe84af1a62347411d8ca518a231045058a0f032a30040c88181030a2dac5c8800303de30e46258c5d0016084c1938c1703ca30d46248c5918e6160425a8583191e326c0f1856d0b3224dc70a81cd1c7e0dd4504820b041a08cc11c83c91b6a37646ae8e2d01660bdc4d789b3135a26d46f38a111ade0cc43508329097234a469e8d531ace35ec2cf85a50b4e319463680f103ee226c49289e512e6060c5048a0f000e100c33e8551017e03841bd87e30242047c2a041838c761fac3f88d830efa36342418d9f0b76171c6d684ef043a2dfc2f58de1174e37bc0c18345190a325c0ec84731a4a34e46a78d651aee36246cd8dab0646377c6f5868a83ef0dd46ec8a170d4a1464317865081e338b425783751a62376407884af0ff60974348837919060da464b834503b211b423984711a4a11dc69c84cb1aa235946bb8d8f0a86367c6cd8dad1b5608741918de11bbe37bc6f586a51c020cbc2d886a281e31fac3f8858701e218ec2eb832f1b061a441bc8d8d19060da46cf8c97068a36b40ec846d043a11cc2388de11a4a11dc6f78d39099635442d68d650c6635dc70685431c02366c6f58dab0646377a078ca170a32168a059c1cd0d0a147c7168e151c7e0dd46288c411416283c0ca8c01032206040c28b6b1722000c0f78c3918963174504820b0016084c11d8ca51a620f246da8dd91aba323c68e84af126e0c9c17b8c1703ca30d46248c5918e612d42c08c9b0b06078c2b6859918ca31b405985f1055619f433f8de718560da41a28c85192e07641008d291a7a354c6b3859b01e2226c4e589c3138e26846c189e1000e1fc430588bb119628446b78e091bee0cc46bd859d0c7903c611d8ca5046608e46ec8c8f142e047c317860107061a1c1a7837d1b0611b41b881f705e9) (ReplayFast.packedGroup 6 0x187615a861c85eb284c18782ef85ea284a159c2ef0565108e3d284228fa70da462d47d18e7e1bda1a2c369068905ce6ca8d97053605ca3e7c3bd092d05ce435817288e3353c3cf8d7686bb362436441d9992e07621a9c36918b631b2036c35d06a601b2148c29104dd07860f0847088472224211894b154a184a211c94b08450b7616e8a128c4f1db44d880f28a2b1acc31385148e971d2c50647cb913627a423bc6690c0d0ff63b6892f08ed09a61fe82688d9f024c06846298b9615da265c89b13d2272c36744778c5222d2097c477099504ae097812b06ad1f1e50785c301c614123e2c8570a510dce1d883728e0326d43804465941e26f423247c198f2080c63d47bf839e093411247bd8af205a21b1c9e906c51ee62bc87b88f7709341124775951a0f0a330c7750cc11ee609a81688c0f1e9430344d9834e28340b4858509b11ede1288224824726f409145718ece15c23d9c20302cd1eb649787a5124d1e863b3877d0a911b561de86d48f33243c48a89a08f1f135c29442bd8e260af2201c40302d11a7637186e50d391cae47288e7144518463f68a8f0fe1134e4008168848b0914114431989a60c622cdc7991425015e02a805689971cac26543758e56166a194c72b06510616395878f16d618440c241e196d61e3c0f0400396d6000a1b4c78f06d1084e3c7821280171e3c0058c4d18c5068e395878f16d618440d142e186ea0b8218cc37506311e7e3958d648f3b1e3c62546738f1e31222ebc72b1acd0c7e339892f13d222443d2831e88071de42eb8a8f0fd909260b7824884d3100c13482ce87830f04168479b90ee13323ccc3bd06351d0e28c874289ab226c26a4797941a16444aa855887970f2c0ec479582420e1a3c9c92f112224723c8c57d02d1158e08f81f4896b158c69841b598e612d20d9c1b3036a0272084c10f02111e3e61f81cf18811a666328c710d311e3650983a306091e2e29f853713511e2636b8dfe88db11b423842ff81220bfc03947878ef21fb23c2cc7903fe31ea3c1ca13072a29bc29d477f839e2aa429e80628eef14e403141c796d6071a3a7cc5b18da1d3a3a3c0930e8d1dc63878d3c8dbf1eac3d681648dbb1b7436f81648edf2534444892086e70e6c158417386e621940b945938a32164a044c36701120d6a3b0c1d91906325a02fc05f02cd035e3b0899e805300a406b41d98c220762238c61108e1078e30881e28b0718442c141a18c2206823b4c29905c90e7e50889b5073d1d8655389a88ebf07241da417382e6059a3aec07d09de1b9450746978d2e07d23adc89b129624923acc24b044914d629a80628de3024c378444d823e11321a9c35d006e0d4a3abc9b51016268a231c25d087a15f4305433d867a118c0b347558d2e283a3a9cc290da230aa080ca0d0b221cfc08047519a8a201c6a3474f990a31441a2410d814a0434285454b8a962a2c285462d8c5a283a3a6ca0f0b7e1b9427f474b8b121adc2ac4749800a05a21b1c6e106c5017612681f100ba07aa3a3c24d03d51d0e50b811f09a11d060aa82d88e77048413847398dc61b940b247378e26267a39aca0d0496054c146473381260ef41a94611994a173465141818c2206043968c1e8303060461b472d985230ac60b8a5b18291cae6ae87131ab51abe357894b142d1c9e50789b309fd1c962b986548e4714cc18185508e432854315876d0c1f13e455e83908c1318243078168846b281c11a81628e3f285c28782768e3b1ea4182471b924a2a8448d47198a72054c118436194120ef40c74027942e0d84260829914fe110a010c021004e065a337ca0d04a20934337855886730ce4114471792aa0b5a389c313142506d60d781b504d5190e49886428b0316046328c708d8728544d983908bd3283c4d985f08bcf073432645a98bce17a40c645a794260c3415e44a18942285a22ec45d0b5111ce22e85a683b307642394611830230e22d4c6c30b5112e63618df0842f12e430882171a5d1c4625c8d2a8e1f12e4694421d9b5e0872357c9610d5d17365058733141d01860308a16879f02041e7451d929a226c28e45798b9a283a004c95300110eae1df83aa855714fc2bc423b84760aac285452f8f4614ba386c23b05561422362c7ab0d8919c61dc867084c30ee4130464b94be192a2bbc6df0b7e15da254ca170a1e12a2294c5291421198e0e5831105bd09d61ea830d052a09d2291c6dd0c3e198c291470b8dbe171c2dd85768e13073c0bf871b044907be0ca81ee8acf159c5034703936a2692380c6e113411bfe3b689bd106d1bee6d6821c84e7229c13946f78b220e1a028c051005918c644d894b0375186e318861a838b07340e240ef81de285206aca0901aa28dc06b45478a8e169a37ac889129616e2364cd9b06471b246d5832281e31adc078410d821a05a21e7c3cf0ece15222b1cd4514e2351a10cc56304311bce2c887ea877f0efc50746f19412093406a40ef8c5624c41c840e98c5e03a407783ac86fb285c259844714d211820e3ca0716fe071a004c745001107ee1be81fb14411bbe220806b08911bb650a8627072110a6019842881eb124407a46e9941e26d42e183fe8db70bf4288839687d70f941f54429805a058a1dac51907690d567038e0908520d5236ccc790d2e31ea316c62d14150eae4da83aa8daf1b0c6f744d1942e)) (q (ReplayFast.packedGroup 6 0x3943048a088c470f641f18a17141e1c8450542e987920ba415640d180aa164431180d0913b06040c88c0082bf05fc0af451b942e146c4e6435787460d5a09cc139142921a63d2889c8d9727a4434450b8a16282a302c0810d950ff64de83fc88cf1814233446588ca28522f7c5ef141920fe446883e889b130422648319062284a3e2c7c51421132e40584ca89931abc264487f934e2aec4d044eb89d6282241ac80f106918a6406862887270ea41c9436b80fe020c4e5836a8023004c00881b68a9f285c43f84a8830f04840c3854e916709440f542778d5e252c50b851904ed22c635580628f5b252c3d6477b942e14641c24593853a1df43bd8593142d1b3630f86cc915f0a3c08b823c808324dc32f82f6803b019400e804086c3282404983608eeb1dd426c405f833a008c02f46d192aa181a225c0a50211111e50b844b14a2111a1e6c2c70d5500e636883cc805700e401581ec806f00fc01b81ec81db284c29c855081d31aac27340e781d203b407383ac80d3284c29c82c100d122b650883a100ee0cd2455c6ab0449008e0ce8023032513f627e8a0a9147285431589b3026d1b4e37089b313451b0650786e1141e18ac39485e888cf01f423344658c5626cc29043c18cd21b020c7c465141d01a61e08a1280bb28241de830f049a1ccc3698093031e01a402e8166913f14cc509489d831a24dc38b46cd8e521b32422ca1702ce0eb442248999b3a0c8a44bc07d0d9b1b34507489580aa1f9a361c62b0d8517861c18365141a04842f041098be204240b44893824207aa1afc51906bd223e50b829507ca1c8a443c57b0d21214e50987130746214a442ca0b0cb60692165c2cb11e90d5e43883a106ad220e31e857091030be43df472b8e56381a097cd1d025d14764f4851c90ff22a41e9880687530ea4503483f8efa17420dbcc291856282c26f8a0d036e20fa43dca1307420be4182486b8f4a252c4354879839e1d6243ac6ab0eb121ae3c088770fcd219650789b30aa505e624d817890a7284c1de8782879f1b7c1e7816485eb0bd41608a128e431c8450a4701927e0afa17ac9e905ea283c43288a90e02214c509486585ea283c4f484e510ca13b2434c18d08ed219e08f849486a31e941a848658fae20ea431c88b142d0a46186829090bf0244420485d8652167217aca130a660bd2232c5bf08c9216e2ee80a490b318b408c46ed936a091a09cc76d13620afc09c857b0ae61bb242bc10d11691c864de87208a17283c312850b0216156a42ac10d0a411c8650a893f0e41214e3eb82bc89db1b844da8832889b146422644eb89da2a5c275444d85321132310ca15127e188444c82a690a3285c230c11f08c1213e0a98539091520fe0d881668e07285422fc93111220e4222dc45f08b62882116c6e10e05012e0b3822d00960bb22f7c2570519079e2ad850b014a079a0e8ca171bf20bcc2f7417982f2288a07dc1d101f5104e209844a829f055c0a744fd89fa3002029ca0900a6095c41f4845822a1182420c50f023e07aa34fc50f0d3d13f60f787db09fa19ca365c25f0d9520fe50483c70d9d053e0a7816287330ee41cc483b8e260bba130c7fb04c120d6450852e9067269456089a087c3282412b8093077a0f8240dc70f103520c61cd83b10f0520be4cc8993123520b66a983748fe71e943f947d78a72284a15fc76d0fad0a4615f8290825f34c4257812e90470e6c31741df877a1e0a0cdc1df0335180e50686030b12208a369c30f0da520ae3c088770d1d100e12e84028da70ef4369441980fa10623e2c5c30f89038606580e10a510d5e079813906ad08766cd821c90531c4469e48279b3a0872412c2cf05c9195612e86490b121aa22f0c5e10ca9208e054854e8da7144436941e7821609020dfc1bf03cd18265d386091749207e00181e4903734f4404cd530f3920163bd85ec8fc7363c6cf47d9808e0eb22ebc475095e1f6218dca1307720c6a2c1ca130a7218ca10bc583042d06860d082168383160c0e042e1834207020efc2e103bd06fe17081be86eb175c1ba47cb8bae35f23cec5d71af506060c0879c83c732740f14673986a19ca34ecaa70d391f1e3e38a1083131ce40c447bf8fc6284a1b9c37314251ece37087be8f43252c3e54743911a1e8228ac5151415189e3138a108ae320242b847238e86285a362c72314250d9e1b3851905f20ee4045829906bd0f3e03f83ce8cdf092c33742c98f520b221f9c8a907e519664028a128c37196430d42a5854a285a0c5c7a7031517b640786c482070e842f640eb974e2e943d980ea81fb040c07e472b8e563822091c123141d20560f5803503e50f2e64183ca8e9f31943a748138dfa05a2403ca15125e1db41c84221874208dc30c421586d2085210dc21b044207aa2a6c54d0439035611e80d4900b0c3c29b8750900706343f7480191520f4c3f747ff81f220da3deca0f026a1a7408387bc873b284c17c839d07291a960b186ab0d49187630e8a128fe7224430947ef93d21c023f4c53f0a6e26d44d047b3800a1822367c6cf141107fe0ff87b28fcb024c12b80d08fc70ef429d47cf897237fa3a8c7cf1425134e6a28d470ea2134a3cfc77d0d1d16962d2879e86ef34e43ec436f9b2a365c1b78377144103b607680e88fbb326c0f147db986619ca3eccd4f0f3d1f564da86e51341) (q (ReplayFast.packedGroup 6 0x28343b6812511861dbc1ab848905b9049650b8457064e048e50b83d108fe111a089c76d136618ac44888b5011e08ac2e6870d0d5a08ec01e80f98d6a050c2e186790dd203e437f852908721f0c24c89530ce1041637086e50dc61b7c0e7876d136618ac44888b5011e092c3bb89210f2614fc34587590e1a15ec39c83cf000222dc3508a170122219a07bc6df1122201c335865f02fe0f3c506829d0496089450987770a7e1e2c38d851f11761abc50b8457023e110a022c7a51366281c07b887110de21b402280f71366023c091876d1122096c3b6862b116a050409d8105022618ac2e18552822705a447786bf08710116305860d027a284c4d9808f140e048c3b6862b112222d40a4810f008a043c0e18891011e18ac08986fd024a05a409885d1027e063c241413f918a195c3934045944623b409f81690b8603e429482ab140e070c1908459008a119c44b855106721a0c24482f6827b070c315842b0cae154a082c141027605240878813087103de4d9808f02461db43158891116a17e415f81f7027603dc08781690b861ffa07bc76d136618ac44888b5011e03dc03e8a07020a051c09e84c71425051e2158458820b26cc082876d0c56224445a813b011e03dc2e1816911de0504511876d136618ac44888b502761afc0b44123912227944d589a102b2184c2dc892705ae227c3a08a0c820b05ec0a584f281ef050441b86f9028e04f4132408f811e203c4088483112224c43d28921136618ac07b876d116a04fc32189e5132210d4082814904d2182c0fb857b10da20741338690820b023c407881111221e944d9862b0c86264408285c30aa50416407808f102222443d28643090624c44c889b301ee1db412d862b116a0414315881d0aa50416105848f020a1c9207bc713011e03dc3d2880f1022120c44889311242190c4c88a130a7e281c4f284350c5626cc3c687510746125c50483c90866255450686770aba173411d8431064217ec2f480a5024a01f4410881d103205a406088b5029204ec0ba8a2281ef023c44889e9093d023e3eb8a07127e023c44589b30c561db445a8a1301ee0ea440783a30742060c20082e30af615f439c85c101f2219207bc08f1116284c389862b136603dc49f876d116a236c46e81230e521cc439783090f7e0b7429d8a090f520b1c16283c902fa28243898309087222c4100417d83ee0b3c45882008247023c07b893f111626cc315876d116a060c091857b02fa2834281412381ee023c49f888b136618ac3b688b50306203c3488739024508064ac8a0d0b221a3c3a288c105a5060e3b6893f0b8620742e0857d05c505f60be862b02a621e4393417d8f42023a07bc71314260ae4182408f811e160c503408f847e1f5c407893f140e023c0e789910e72265c3d380630e2e2832047c76d127e1f5c50b8a13101e1c4c408862b011e0b1414a83e507d60b741d482e30af61a44310841b01ee283430b8725024214641b2408f8fae08fc0c1823f011e1a6c3eb862b136605f44d985c306420ce20bec811101e185c49f83390b9a0c842fd8287103a05f20c1ca0d01ee05ac2e340f7942e1db449f88110c5626cc34885730c4222d41e884570e760df2047c7d70e2608fc509876d127e023c5048a17101e204431589b3001a03dc2c6857b0f4e0b8c305825b072620743fa8183001a171a0c1ca0d0c2e060c50685148307083428c86ab0122154c0c187550d1903de3eb8713047e1db449f8a17101e204431589b30d2215cc31088b507a2115c07b8871103a0c1419082530402283207bc7a50fae09c416e87130aa21db449f82e30afa26cc34888110ae603dc3158463093a100407c886484e326cc50b87d7047e1a4440885730c420f4407b876d127e18ac45a8457101e1ea423185c30642080450682538c2e09ec090833908f60a92100c00d0b8d03de3b6893f0c5622d40828270811f08fc3eb8a171016284c4078713102218ac4d983bd0ea20b443c187a9058e0b141d4893f0eda096c3808a070af6126434885730e7205bc45a8163011e0d6c07b82010c36043c506842b02a6094a11fc7d714261c4c31589b30dc21ca44488a07047e28243df885303720ea43d4893f0eda096c0fb88b50fea042211fc7d70e26281c18488911022203c2ee86e1142e284c31589b3119e24fc3b6818b054e22d439283d108ae048408282a506fa1abc506873f0b221d2c28c85e1053a0ab41748393095a1ea4100862b0e5226cc37085f083db28342c286b7047d00f650587910c8100c6018803d03d923a622284f091cf19a432f817f0eb22832472c65f02fe19a4506824b045d238e4a583b31241235644888d48c83282c32f80f10c810e7650983bd0739238602f811502cd237e12686ce89cf284c29c84e70ac2072c46cc5750afd235e17e89a091ab26cc43f48d3808e034a468c2b9109d233e50982b90f19182649f86088d4f1fec3534769853a1da2042ca1707a20212466ca150c5624c409b40c1940e030406181c30e192316498823a918728344a681a68d871a8416c46c18d8218ac08684648d6318f435846479136252c48d463f9136252c31f443b8876064a304c6c31429171e35580628a13282c2ee8508878327a40c683c08a5b14b427445bb941a12cc32344e9877613a2277c5bb0b8e13ba072ca17053215a204bc099012e) (ReplayFast.packedGroup 6 0x22c50b83d10a320c3c17e835f081a09bc01d848b0877198c34d43c584721a1c0bb83c509b50d9e50b8a1106ce284a21cca0901be234a21bc3b30e35071e0e387db0ce61cb410441d998a207646328344807315f401c42db8a720b6a21ac46d036e0d12215c6ab11c9109650b84b1088d107e49f86928827135c0784401866e1a621f5c2090689009e0138a1687cb147c28786d2847b220c0b2400380061f6c339872d103d06560ca8c1f0ce608fc601881e8427084c11e41a183de0cdc2c086990341050e0a18a16879f35543ce43b59aaa1f2a1bacd5506e90e5e6a987ca86fb1c4469f42238e1e088a0f1cc8503c5076664281d886ef227462f400b913a002a0c0c18118b90cde0c08c5e83df060400541c7838e07ba001c00303dd079649f81e485130be414442fd8a6e0cda041c0830d61090e1218a1282230bf408843698c1228521abc8890f590b3e46f8a0885171ea41ab427b80fe0b3a0e1c6af0385004e145801284b71e8c41f409b811a026a0f2c62b0b821db44de88b4836b26d4123416f941622740e384fd02de06d413d8c17113a071c27e816f18ca096c10b81e303c906d60da82170e9e078a1b2c6910fd107966008c5103ca31641b48c6d0022320a1adc53f14250ba660f80110fb50b5e1de87e4847b160411e41a18fba068213dca0b0b060c9a11ec23d0341096e62f86988403096c5064195800606520dacc5f18b606d20bac9e91122127a013c11f004d00463e080110ea605d20b7c00b18be160207ec2010a32218a03cca130a6e0d6c03c8a0b1326204413d871302de0b44509880f0f5220445058999132618e416382c5088a03f4031427b90d228320b7c35b141619944cc8a0b06b609ec3898a131022264c4cc8a0b06b603f40b783bb076204842888a0f011e281c50a862305d2073416b42e9839a0ba213dc27b141d09b6136862e85d30cbc174807910d10ba6506855d0c021a1a16bc63700c628320b7c937085d03f61ad816f141626644ce89931426204440787130bba281c50782d7011e09ec03e8a150242144407e88cf0746192c3c68497083e19ec323882f0a4a285c357834d07a6110207eca0b06b6267416b881d0f4a20444078a0b0bba26644ce8a0f05ae09ec39485c3104203f4174435b90220ecc4078a0b09061a444cc899d13262ae4507835b1022203c505899313320ecc50385830c710d6e2bd89370c0e05ec305895104d2141440e8821091d0d66134850486af1abc23e82f6866f0c3c0e2430d8a96282a184ca1307460ae415842f1941a256c3a581a702d10bb63d08a0a85d7284c18786c503a60a22174c25d03ed0b8e50983bd093103de1d080f685bf28441cb8a1485af1b34507406b941a092c0e6815300d50b3e04182d50c090afe1878104856724e424987de80ef01f403b839f141d0aae4468571025214ba137c41304dd058644f86da80b301640b04295913e0f8c27842898aea01dc16f428793961b4a141c29d0efa1c8a08bca17022e11541b24071941601fc038893f0af61422035ca0d142e12cc035427d85ce11a418c8279837e14f40cd409b81361d52127cd9510c2365a116c80b0459090e1de830d05a108fe5068c1509be06aa11ec6990fb907c63e88a0c8387015417582ac81a728242298455047a0ef406984a50fb100d6045803503e100a601482ec80d7283450b84a90e3e01ac0e142238b2a165c25a8d3c8413071c0f242078f4a19220efc30f0e6506ae60f87da81ff284c33d83a306090276508809d066d01861eb80fe802b008c030819c80270054009823e82ef090c1278a2082af183c50a411d83be284a07ac3a7104501d62c8887d12be0ab2039ca170a320f4416e87bf0f0628241dd862f00e611841608a090b220f243d48271142e0f4403a873f12aa1f9c327815680eb0f2416082c7058a1ea41388a1707a21aac4aa87e7053a111c23d864f0f6e0a22039ca17077618bc160859107920ae416382c50f5209c428c83d1144203d40bb812509460a74147834d0ed211243f387fd0fee1fec3fa8121023e047408b895f05e215d4507827903561944128873d09361aac3318073141601d4346822b00fa1d5410385cd04120ffc111862d0c560a0c21242798d76282a138c65f141509ae50483bd0de1099e6388c86807f34c42578376806b00d401f835884b725540ab4255886e10ea129c5110e8d08fe1358279056508ee1da86a2841b285450789b3141624c446687290d81080628f8511134d070e08f80230d3e210401a88e08307047c42081eb0a3e267a0bec76b02d105d63c284bd0db105664d689c50d09055e37b8a0c8297008c0b3411189f6041207fc0ff0221052627d82fd0a2213c20a3ca1105f209f20a1c11f0941050649f84f8827f283c394818e827b1af450b413b822e1122098c5190d4501365068157009a17ba092ca170946113c223411387921e0a082c50d04a903e64a58955142e283414a8276819728242c880ca81ef22045094045942626cc315808f0eda224445a8045039e1b8437286e301ee281c36f8105141a04ec09e80450dc21b9437186df136618ac047876d112222d40e780f70276281c082876d136618ac44888b502620a745068807011e044c09282270b9a1c3411d80f910ad04f61e7857b091e1c34438833905ba1224193413b8a7214fc3c9412584a2))))) (q (q (q (ReplayFast.packedGroup 6 0xbf2036c6d51411003e006889f00fe02044aa8a0b0d96054c16c400d80d2285c1f18a0d001a13ec50882830bd900360348a17141a227c15f800d03ae01b2006c069140e285c1f18a0d096617541878a11074216c444f8a17141a0004006889f142e0afc00082c70889003605e800d001e15fa036ca170a1a0c3c1f1806d075217b414e84d1023615d4099406d940e00040a78763142e0f8c25985d50a1a0c3c3d1889f00fe020440285ed053a13441c1811b0aea058c245804314161244159806d0fc20ec41dd86cb04d9035650483bd01a902f60a7850d061e0f8c44f804311d1020e5058729110901762c18a06806b0734504805d049a0ef401a40698106285441a80691421020e04183ef017a28441758a06817b1ebc0cb40838f5e020c0cb80691421020e49787af032e28443b2877d114215244bf8083072218b450380fb05d5020e506889f017a28245098083025207540eb85750abe0652094ca0d017a28243be889f034a01e4094871314221a3c1e485ff140d0696509889f061e20d412d82de8107143404141958f5e1e7a05ec083113e02f40e688350eca28440888a14817b020c509850f039a02f444f827b0f52166a05ec1df087e094a041ca0d12b61df404181cd034a07b40ca80bc83db1df4450889f0a921ea42cd41a5824e20d412d8a1100d22852041c1a5142a22843be808100d2284403c8082834b2834504877d12b61644509889f106a096c1568a11063a0f242ff8a06832f01e43a141958242094a099ca130a660c12083c82d009e0dd2072cc150329038e40483cf009f12d469c40258242047c50680f10aad007e012801f032d00b6509802d1415012651081fd08d60a5a016ca07009200b40718c150016013c6008191047e0cdc2c08c8f01ca0e8c68e82e107360e9c1d482c10a7204cc508883b141a137c6b683b90cbe24dc6d3831b05a238fc2f1848b0a82123419c84b71bee173411985fd03f6283c628836f06aa26d40d2804518b21a6410482471bce1f7410a8d8318ca088c0ec834506523494236859d06fa11d42eb8547079e35dc2d58d8d1b12367c6cd86fb06461b5c6f58dff0d0237ec705827c81cb0b0429c82dc809f04cc50882c10a720af4014889b06361fbc507402d858204cc0168539057a0f644548a0f0fde2842016c13314220f6c02786630d3613740f68227020e094429c83390b9a0b040148a0d129a0ea40b582bd140e02ec0168a0f00aa0c5c1a180e5142226d409581350b7e17b40b240e58bfa284450789b501ca05a2083c1ed07b6013c331869b0a720ce42e68133142213741138a0d07520b040b582bd005208940e78a0f136a0c5c2bc81070b7e281c0b28371046204ac2f642318bfa05a2083c53907b6013c331869b044a073c0998a1105820af450789b503da0ea419c85cd0af213741138a0d026a041c0b485fd140d089e29c82c100a20bd419c80bb140d07b629c82c105b9013e160853905ba04cc50882c10a720f6c15e83d91152013c52e81cb141e1a6c0f680b9140d07b63f78228809f089c1258a0d04a20ea403e804f02662844160853907ba0af41dc8029140e02e40f685390bc60b420f6c339129a196c0d381ed05a206a40b58a0f136a00ec34e87b8844f04cc50882c10a720af41ec83b90052281c05c82310456178c1c684ed141d013e1ee853907720b0402781a905a104ce29c83b905820caa027c3b91412024c02785f281c70b0425d884e8093012450483b9012617cc027826b0a720ee416082b105a206a42b080b5140d012629c83b905820ac416885a70656178c508804905ea22c419c80510176281a024c2c1077214e41958a1105a2178c189831b05620ea42d38a0b127200a4506894d0092073c3558a0f02d626d43e380e3141628440148a0d062e26d44a68313127216fc12f8165060204cc3cc86608267282c50687750079038e09a80e306721734083803c81c7283439f865b09b1012629c83b905820b442f18029141a2534188831305620ea419585a714162a04507803b0092283416083b90a720cac5088a0f136a124c16885e306260ac41d4831b1272170c2df80e3141e0b041dc853906562844168802906260c6c4f484ec81c7089412880e305820ee429c832b141600a45068317142226d44a6857b02ca04cc16083b90a720cac24982d106260ac41d489390f5615b2099c65f09b1038e15786eb0f3204cc32040498092284450789b5141a021c3e380e30f7a1b841ff816b0b161974112862d02c609443ca8526809314e416083b905a2178c506802f005225341958a1106260ac41d48a0b141e26d409a865f09b100ee2e68729044d00be128873f044900a650b829909620d7c1e8842500760eb40148a130a7214641928121004e28341378955040207c4128804908f2103c148802f1155012650b84b107a20d7c509853909160d7c50983b90bc614e4168402994120f1c0248093005100be0ae802e86bf0b0450940e58b861ef2034c1cd02c100ee50b8519004e2834509826f0772022c25883d101ca00ec50485f300d2013c0d4426f8cbe282a01dca170a32009c506859107a20c94090826f0e7e0e1c4838a1307720b041b38a1705320f4421284b10a7200ec15e87ef141d09be50983b90582285c258829907a215ac09285190a72281c1b984ad078a178c19c403b8a72) (ReplayFast.packedGroup 6 0x1a65098075017a01a4160810514262844181814100d104160ea871305dd036e2e4831509d501a603a80db00d204ca06dc0a9017a01d44358a08817b003c03a8a1707c604ca038c8770559003e0548a0900ea282c394862b00e2003c4de862905ea21dc05e85d30f02107c11e852303a622e415640bd80ea18a450587290c5601c42b980da801f01d40998a13017a003c50587290c5601c449f89b302ae1d9436e8104801f284c5058a170966003c085813300e9042e5088a1707420c0c28784a90a02106c0d2400f80ea04cc3708a0b127e18ac39489b3085a17c4334830d014a042c0be8a17096618ac4d984a90cce003a054c0a9026601d206dca1700ea202c31589bd07ca075a054ca0b127e02a43b6862b137a036c45483d90721036e0548075032a0aac06d4195941602a4334819481b7282c315872900e21b7449f80da832b282c49f87290c56029450b84b30e3e0a744de854f0eda01d437085f10a16079c0cb85f70329065e05285f10a1605a2054ca1301ee2842044c0a90a2501d60448075032e282c50383d1142a0f9c45483690eda2844509853910f60bfc2ba4197942e1e845054171941210e40498196820b2224082407582e201d450588910cd2083207eca13058a090a03ac08900ea05c450b85191122214422b80fd142226f43b6892f116a18ac505407593d205c407e8a11137a1b84445807514161ca4315841f00e222f419f821481fb281c0b8808902a6092c17f86e11366087c07e821f02e202244d986e1005a281c4f389e30e2a284c15482f907420f24505871d0c56074c0fe842c81fb03f411181711116087c4d986e1140e07dc2a88a0b0f521bd2111ca17111e21442598411083a122c2e2816300360c7c146421f811214e450941718112284c29c8a150dc2054c10f8a170ef612cc28c8203140e282c394893704460b1c02182dd10f619a442283af14221e9428581708447022450a8a13043e285c4478a070a322144228811f0c0212cc0ef872304961aac38c8687076220c41888347047505c60b88462843f1e8450540e994260ef429c82d1023a0b1405a80e8842b26d441a874d02c9080e24988d083fb09a42ec41df84b214b209fc0310acd037e504825701a502f644f8a1107b202f443d40db831e216c09f40478126037c02383bd01b5076e68e8d31095e206a01fcd25007d071602a85910519065e0ff866c82370de43a981c4809f360c2b7804f1b1903ee6c185a10b3a36341988d6d01c5013e1cb804f0769026e63c8c7b01361c1c20140d584ba1e1c0b440c5877a14ea056cd311052065a044c9e90112226c2da8a0a812b14dc08d40898dc227a450b811f0a3202243d28a0b0cd205d449b85b5054203ec50a824b098622a42d481df0b9e02540118193002a050c015803104221aac00b80c4812b087c35080911165022604a8a170a32047c4f48a0904ae282c3348175142a284c17c83bd01120d843d283ad126e16d426188a9089102565058a11012a204405687a503160f02056ca0b0cd227a4503809514261c4c0ba8a15142e14641f087a5126e076c2da4095941605d450a8669142226d450b811f0dc227a4400877b01aa092c49b87a5054203ec0c584c301f20f040b68577015a1a8404a802303fa19b206aca0b02ea28545088a1710021dec503866913d2282404989370f4a130c50985d501a907f60ff850483ef017446b41ed9a4e34e42d241e590b210b20f1ca17051e114c22141df87aa03e20edc4c31152175204dcc7b013631e2046c087011a134a0ebc93f03ae285a0ecca11048204420ebc41f054e115c1e8885083ab222c14341d39426282c0ba8055029216444f487350f4a1bd450b4197895e2022099c6e1026504fe4de87290c5604fc2f88196838b1d240db41a589c6119c19a4069839a01a450b82ec832f174c0f2406980d2284a0cac25d0a8904462df880d0a51041650587290c5617c40ca4069925e015418787a51366065c1e9810502221b8420b8a1113d2224403c80750b460524254844d118e22fc465861107fa01a4385825c832f224450586690419065650a8a0b0cd224c431588cd10a9046e1e9811a829f272c3ab414985ae28220a0c3a105820e62094c21503b101a6211812900d20f7a099c9e911a902ae3e980aa825327a41ab411b860613ec0e240259422202c01240fb8cd224dc4f4891e8157319463680ab03c500463b0801103b10206632808081c7349407140a3929610da050c0a30142144a013ca170a32009a071c37d01c503ce0ed82628103314430a808081e3284c299859a817b29bc0e98148815731441a2408183b200443b0407f875a02ca03bc08b040600c4055407587f201e44d540738afa1552030ca09077a1b3a02ec307142500963768a10801f050450a400d80c20e140b3400180d2227c187800d00fe0efc27184fb09ee284450380790ec602045048591001e28443b1800104a21cfc112843b0d3617d403b83a9106201ca007c00f01c20e4c079400f941600340408a090b22017403f84fb14221d8c03c8a0f09c6003c0348a170a1a0c3c3d183e3113e000403a8a0b053a1dcc0788a1704e2009405e855880eb152403a899b131e05ec07d825d04d218942ad8419087600ea07dc1f707260b9205ec6af0881020603f84fb14220c3c1de85930bd901fe0348a1707c6)) (q (ReplayFast.packedGroup 6 0x47c3bd824b136a09d433584830e7216fc2828013002a0aec021401582da1aac21581630b9a0464316874c8027285c28c816703fe045c1c081f5069a0d1c33b8394801b086c44d83a3142201ec00683b9056a004a006c10703be086c44d800f04960e8c03d8a170a32047c04e877b036e314450883311ade01ac17988911bce37e44538ac302de323c6d3800d172205d41948015180206440c080030d321f7462c8e1514160c9c14f8c170cd6207c16a81291b06011a00acd6f03be05bc0078c8f18a230040c88181020e086c44d800d1722000c34c87dd02ea0ca462c8a0b1422083403f8da704960e8c03d8a170a32047c04e877b036e0bfc198806b1c2a0bcc4488de71bf222945618327053e305c00a866b103e1ce40948685015a012c2cf8d830319011e05681c4801b284417f8a170a320e8c03d839d008e19dc006867a80971e9450b811f049609d405e884b138a272442686a7038613d40a587f50ff21fdc0e4869704ca0792009ca17053213042ea804b08a6004a10fc9b5142e26843ea8273039e158c253805e813b1abc4aa801480ff285c28c811f0c02003c1d181b10a5614c41258a1105f201ec13a83bf07560274119822f0cee1aac1ca804300fd086e0838a0b001e092c3d289370746160c19381b105b614fc50b891d0e36168c28c811f0cd6199413b8015053a01ec2f6873906c901ee50882f900f506c616e86770eb1052e0d88162822b04540a5405f87661c6c35789550dde017a0a4cc010322033468e82e1095e34c42cc83290b3a151c5058e15064e052460b878903aa1bec3ee81db0ca507ae25781df141600846f38c0103220604066800f191e34741708da70496319470a8327182e07ac0ea81c71a621f7462c85990ee231b4416859d0a8e05243c486fb0ca60e5c01f8209002108561198244842307243ac41eb86f608420e3cc01038d055e0a88a5704ea03ee0f586a0809f349407d804f02ad07ae0488519023e1aac0f5420d850209fc50a862b1366117a0e2c59d0319041e3d2810682831f341064107941624dc0aa8153042a0bda069cd1d1b0600fc69281c5020e013c0698140842b252c50b815114ae03e435086ab0122219a108c221142504ce600820881b731446328d6f18020644505813301b506566288c651ade30045058003103e036e022803f1aee362406d81950df61f3c22e8148841b1c3450983a30f2614fc2bf82cd056e08d20efc1df1415080e1e4849883bf003c0ef8937039a14d450985371136239c05441fd816e14120d8c67b0851045608a81b1033907be2e6844a83cf0b0c2c341df801e284c29b8a17039a092c29a88e705b2217c0a886c307d21e9449b81de8167116c03e80b30675077e07c82f683af385423741d598ca1004174826683a71e943634197853a1332053c0a70c81063e505862b137a063c50584831262065a0e2c4af072d0696257882c8113029c04441959ade284436488991b2a365c14d84cf06fe10d4097418d8a8e06320a0c473028105f62a1817c811b36240468470829316bc0a4418d8ca605020c5c075037d060e2d7810505e637da0bec46f0d92383406fcdeb01bd05d669884af0b3105062d586fb018a1e240cd8e0d0281055e2a386fb0b561e240a4c0c51c1a06fc0a0c46f00e904ce60f8672822312e42d6410b89723802082c6d70b59037e36b8e0081b7363c6d040d39b1a1682067cd8d1b4103360f785808017002c2c040c59c7e1312040ce3f05cd01d671f8318801b003450b4069842a283a02ec51703bd011e12b804680a70314509404d82222842022c081141d00e632f86d0804324c4022401f8a7e1c72007c00f0f42282a007c00f142a009c029806900ea282c00f880b0c52062c401401f80a627a4505824b0cd2285c08f8a1300ea28441d0803901a61e94150829f0b6a062c1e086af0b52172c40b875d0042007c061403994260e8402980690dc227a4505824b0cd201d40a980db0da200e439a804d019e03342738783042201740c140db941624dc0c587a5038a19a439486e10b52229c483818d06c60b5435484ef0b760e2412e403994161ca43348039126e1e940e2887713d21b8443f84770da226bc4d6894712a216ec1c480db0525034e4f48a0b01be014c03a8a17023e003c06940df915216d2069ca1314220e845058669142e27a450a87a5053e16d40c583c10d5e16a42e588170eba0a9422a82fa80a701a403a805311361b844f4836b07da205c50984cb14220e844e5873714121e9408e863e817b285c08f8a0904ae0524069884d1096070c15240398f4a282c49b81e9007216ea029c05300d201d406f8a111016285c0078a15100227a4139822d14161b8405e40df9412285c08f80930a32086c17140bd936a285c08f8a0904ae284c50a814901a61dec426884b02e2015415285050d5e16fc210406b8966080a034c06b00ea132c03440a9929618d2035ca0b001e285403a80690152285c1e9862903161e944f4886900d60f02038c7a500e205a2054c0a900ea132c03440a9942e003c50a83d3141624dc3d2866913d2130c25480df142501c612e860c80d301a43d08a0a80d3003c50a8a131422025450b400f9416003c0ba403f9a3a00fa007ca13001e01d42998132801f01a417a800f026601d2007c0750152282400783e3142e074c3c0894b00e1) (ReplayFast.packedGroup 6 0xf5c20283d50812007c114803306422314002807d01821e9401889210d5e255408a404b919a00cc0f7814d02a21a2c2bf81cb01b1007e50881510d4208dc456400d8496001c5058931115211944d9862b116a003c1ad801f1366001c4548a0b126211942048a1707aa10141eb862b116a054400686a0803f08a42e683210ed6001c20484050eca007a023c229066a01f4190401f80fa284c0c78a1107420cca006ca1303521db44564007803e284c505800d142a2244003800f008e073c37286e30eee028a023c007003e282c083800d142a077c4488931136618ac29081370e06003c1258a131066049c16d8044803f282c083800d142a077c4488931136618ac2908137000e003c125835b10f21d6410882290066072c2e68913121204240508089008e284c0f3861d003d011e3f6877d11760114342401f80422842003ca13001a28544d98a0b0c561c0c00f8127000e24c44488107001e012c0e786e50e7219143bb80468097003c083824b142e047c0068a151416007c0478a11074226cc3158703024e001c4988891026e148419680450a7210bc24180b7064204fc04e87f2808f120c321809f0e19007e003800d142a282c0838a1303be22442de81cf01ae147c007824b142e047c40a81f30dc61b943bb805e800f003450a89b3141618ac381876d001e0d6c0838879001a28544d98a0b0c561c0c4988891026e1484003812704960112003c00f06b6041c43c800d142a26cc505862b0e060a0444889310a42284c50883a1042a285c24c82f907620eec00f800704a208a411c80b306410116498822900660c8405b8482806707bc114400d801a284a00bcdeb1c1a0744040846900ea09e2006c1071416003c006801705b608443ac833903960b0c17782dd035202ec028401789ca00360ef8033136a003400781071416005c44d82db106a252c43c82110eb20ce40e585cd006e15d416e83a100d2181c41988110905005e00781071416285c28c801705460c9c10a888f0b8e12cc42882c700ba03d416e4017982e285c08f851905e61dec6fc824b001a1e940198a0b126e041c6d3804f1586229445380450a7214c42958e15002e282c0bd8d311a3a003c6478c010322092c628818103aa1f743b8811f0a3212bc06682e10b32077c0108de7136a19ac24187390d2216fc342850502e200ac0db81ab18b2011c3d2884b109a272413484f4808f034c1048128802f0a7c2618017013a008c1cd808b03f101160ef804f114a2b0c6d3800f191e282c6008191182e041c1258c51030207543ee8a170a32047c30082f3001a1e9401980211bce26d449b821504221d6419c81cb0b9a08e402584bf0966130c1b78e15090601143a68d6d0cfa30ac0234069926e17344da83af074a074c3d289e5122e17ec24e84630a0a13fc3e386fd0e0a187c4438350806f20d444d87a5136a24dc3ad80a913ca27843358665090601a42df867f0a0a09a4305402b805600dc03b40178a72285c08f851904961e9449b829f098603e404e81930046050c355802b0062083c00b80c6809f285c08f851904961e940198a0b126e041c0ef806b0a7214fc48e804f043d01ae50b8519023e18040078107049600cc00681df191e21e410a82110eb20ce40e58239009612fc1b784b30472369c5058c010322305c628818103aa1f7450b82f31bf200846f389b5126e38540228d6d00d619ac33286910d0a05246c1880510860134241406b942e146431a86af01f202740c982a509d2058c0158031002e03d4061404f8cd61994348404b942e064c152813d09d218bc0b1801b06e501166d384af1a623474600819118a2060406682e10b321dc44168a1705e637e450582e309322e441d883bb0006207c51080450a0e00fc1a7804e8067003c0838a0b142200cc27282ff05b608440f34033942200cc44d8a17001a0bcc62883a100f61dec0db81df1136284417c83311ade003c6478da7008e1ddc076888f0799011e2578d311a3a30040c88181019a0b842cc83291122379c44d8df91586282c70a8327182e06ac62c86990fba076c2cf85470b5603140cd807508de38343c486fb0fc635dc0998129007d00ce6b7800d095e34c468e800f191e30040c8810718a2060406682e10b320ca450882ff0f4a0e8403d8331141624dc0ef8da700660b6c4a582dd10f20854171849904220ce45048b9107920ec41dd82610aea08e4001809b1c2a0c9c38d80a906aa1a6460b89e513c21f7440f81db0b3e173416d8c5114220cc46b78c65008a00fc6bb87e30df611740218047025e11b41a28c2b023619f42f840478f4a150c3648111018a06fc03a846f1c1a042c6f58ded1bce086421884cf04d218ec6c140339b4e35bc00684af1a6234740078c8f18020644083824b18a2060406682e10b320ca450882ff0f4a0e8403d83311416077c50b8df905e6146408f809d0c02005416e82e30932084419c8b9107620eec2ba82390d0e31940fd8e15064e141c1338c17069e1f746c181db0065010e50883311ade0efc4d981471bce06dc0828345018a11b40df812f02fa01d2019c59d0329005629c853f0e35004e4f08178801b086c44d8a17023e14640078107049609d41d181b1001a20540158031041e1aac01980c6801b041c1d1821b1136285c28c811f0496003403588a51586282c04e829f142e))) (q (q (ReplayFast.packedGroup 6 0x284c007835b002a0b741d1824b001a000c00280071152282c00e815300d208a200ec937006e02a42e6817f0671006e509894b136a282c49b82db0c0e1e94492866b0cca1c243488300802b003c1258007090a1ea400180051152282c4a5871b06b600540028007090a282c50987a91152252c38d835b0cee239c49b82f6802b24dc490817f0e120054114400d800a001c4548a0b001e006c006801f039e1b94371801d0145007e00388a9000a000c00d800d136a282c0fb8a1305b6154200ec48100c5006e003800f05fe007412584850f52000c00288a91416252c38d8a1306b60e8443c8229036200562e6803680071e94001400d86b6154417c8a128007000c5088005000e22a4505894b0e36121450982f901d9000e508835b14260e8400182f90c31000e50881df14260e840078da706b635bc0028007115230040c88a0b191e34c44a5824b18a2060417f833105ba0b8c24c8065090a00745048b9107760ec470a81b10672084410a8875000608e400d82130d3212bc1308327013609543ee8599182e37dc00a81db0652207c1fa859f037a003409081bb1b06036c1c783551429005645483f0801b067c0c9806f0991001650981df001a26d400280071152282c00a81df001a001c4548005142e146408f8a0b07a229fc49b87a5085e168c335866508861a4414e87d50bda18e200aca1501de023c3b385b304e61f541d98026801b284c5058937000e22a4002800f0f4a17ac50b811f0496168c01c802303be00345058937000a001c4548a170f4a17ac12585a3023e00e40ce8023003e064a006ca1506d21194451862b13661d9401388d50b7a269c1968045028a120400a842f0bca2544006851b021e00ac4e7833d0595009e00781cf0dca1ddc321401f942e29fc50883a1023e146417f807b05f2078c22185db02ce006c0d781ad0aa20e54298852b07620d04024400d83fa120a002ca0b000a003400f835b0c3a001200fc021004e2852006c35b1426284400283a105f21862002c00f06b6285c0038005142a0f54006887914ae054407d400d803e285c0038005142a0f44007835b141600cc0e983270496047c006817f042a0ce411c803102e6008c25584bf06dd00c600781df003e00cc6fc8005142a379c50b800705e60f441ad83d7007e360c6288c010062369c647814903d635b2006c03f1b06003c6fc8005142a379c50b800705e60f4400f80331416077c125835b180200c464787a5126e074c6d389e5115200342198d6d0292282c1fd824f07160994285403f800a285450b800707a2007c50581df064e1e9449b89b513c22794454880b0eae20144268843109600fc48484830fe216fc1ac403f942e146408f824b14fe0f541e88a1306b622a400686350a521abc03e84430cc60d241a786a10bb61a542564033800a28540078a1306b6285c1d181570361007e0078c0103be0d6c5098a17000e001450a83d500620f4470a82f307ae34c46d38df91416323c5088d6f0742007c389853b060a0b8c19883bb07622e44001824b023e0bfc62886a10bb603fc1098699045205ac00d8d1d0fba08e449b84af064e1dc40ba81db001a305c0c9882d0b3e199425582d503f6360c0ca4031832231440c0401f9422285c0038005142a0f54007835b003e21e417f86a0803f077c5098a110742285c0038005142a0f4453f83d5001e0d6c4548a0b003e268c28f824b023e0be416e849905fe0eec1d886a10bb608a400d8239064e06640c981b3095619d4343807d052e0814282401f8496077c5058007142e284c0028a1514220efc1d08d6f07a2385417983d51bce34c40078da706b630040c88c8f023e31440c080cd003e197c0bf8c17045221d411c807b05f20b7424c82e30662051c0d881b700360eec1d88b911a3a071c0cc8193103e12bc170869918b206cc25581290b321f7433a81fb10520694056803f015e31942cf8d7716fe2e940c2854703461f8c4138042803f282c0038a17000a28545088937001b047c50983a107aa0f441ad88a905ba0bfc3d2828b0d42176c490801b12aa064a002c00f14260d6c50b80071152282c31589b3126200140e788790d1605540a68a5702a2173408f80a5001a007c5098a0b001e001c1ad800510f205340a8800d0042055c50b401f919a148434b86e9021900365098a11046e154417f801c800b092c00689b3141618ac0078a1306b6285c00388a9000a1c4c0478a110aa201940188a1107420f5c2028409003e011a018c8cd01de049c018817f008900c600388a903be26cc50580ef119a003c1ad8713011e28442a8848500ca1e94498862b006605340a883f307ee0a140a082c8800b00345058931136618ac0078a1306b6001c454800502fe244c48482250452016c2e68321006200843a683a30906177c08480a101120b743f582bb079206a429d40319212244c0068a0b126226cc315835b000e22a45088031142628441d0807d000e101420483328063233408480a101121fac1e48498800b00345058931136618ac0078a1306b6285c00388a9000a00841d180311426282c00280210746003c1ad81b11416055c0104031919a00cc0f781510d161aac33b8067060900165058931136618ac0078a1306b6001c4548a110096077c5098a110742003c1ad811f1366001c45489a30a3e282c498862b07a2) (ReplayFast.packedGroup 6 0x26c0e0838b0b32323c03389e110ba1f743b0872b0a8e018c20586fb08e204146c486c901be012c13c8075009e011c10c84cf025e005c2364015941209ac00c801e801300440008a131136008c0008003141a284c4aa80130ef20034008889b14161bcc004800100062834509895500261de414e8a0b002202046f38007001a35b46c18c01032208fc60a800518ca197c26f851f119622ec4648df71c12180c10081f107161b640178c8f00ce178c0d087dd0ec231443998175008602b45c88653103e11cc1a285ab08da00546c4821d0f12012c13c8075009e1b9c6d386c8801300242c180390ff22784134807113c2000c50689550b22197c05f89b50b86135c29489910a09008e504826b077a006400fc07305a20b1c07440198626178c3f787ba80271a3c3f38a0900aa0ef4167400d9136000c5058a0d0cbe00740018a0d142603dc50482030d1e16444aa865f00da00bc09682d311920032008c0070002226c0018a0d1416197c5088011001e0072008c003141a284c50880f71412080c34787791416197c0098a110662360c6b78003141630040c8823f182a00140058a0d09be284c07b8b91103e02ac10b817510ba2824101868f0ef231944aa865f119623246fb8603040207c436c802f191e004462880ad068a00c42368015003e117403680451b4e0172009c01300da003401782f08027000c50583271419003e0018a131416000450680f71412080c347800f01ee2824506865f11920804185806d130e191a007c77912aa1bcc0b08a15126201bc0b4800d942603dc504820300062834004868f12aa1bcc2c8865f017e226c036802f01920b4c20380cb11821fdc0098038800f00045098003141a25545058781105628241de80f70126093450880d100661f9c003830f0cb20e4c0e98022800f284c0018a09012603dc508824d04d6226c0a787ef0f66193403980b50032014c007803e8003001c02b8003141a282c1938a13142e07342878003141a197c4aa830f0f4a003450889b5004a0f8c14a808108fa0b141638831142a13dc197800100ee00d4185820102421124227841502ee01a43524025800628341938a1100f21e940018a0d12aa197c0788a0d14120c2c2c8855f01c204b2006ca170006283432f8955039a284c02c803d00fd001e5058003141a0c9c5058a1300062834012847d058a0b1c355803d1422020450a800d18ca000c5058c01032208fc5098a1700ae009450682c5058e1aac01e8a11010228546288615090a146423e807b057224dc02f838b1ada34c42578c15000a002c68e81c10b32369c3d489550cbe137c01780eb040204843a3844117220a7440f879b0c2202ac6c187f510ba1b64003400d941209ac00680dd00c900f623e84850f5203dc154828914120f240cb8568804b1e94505805700fe28444da8003141a255450980250f660ef40dc809301a224dc27087c7007a097409587ec804b282c03f80251b0628440408d6d000630040c8823f182a0014632800b141a137c5098b91103e012449b805f01560e2c10b817510ba369c31982dd075210f404c80970db2314400340818b06008203fca1307420b7203ec7b10f5e01f2003cde71bf2282c26f8c01103e0d141e580ad0ca611cc37d8789000e1b246c4801516fe0782037c087014d01663d28095084e285202bc06f000628341938a0a803328240068093077a0934167875f0032015c02c815e80df282c50985e308fe12242438a17000628344aa865f0a3201b416e837300e60b4403783a70b220f241dd82ad053a048c092856b088203d4073868702ee04840c381f10d7603cc2fa40258f4a000c50681e912aa284c5088025136a202c27087c50792081a03ec7390f3101ee50b8455027501de5088079136a1f1412e86550d5216242c7802503b20594124839280df284c29c863300de0b72039ca0902ba14e42f1826b01fa024c08e869b0d5602c4292406f875e28444da8a150c4224fc0478103098e189c2df863d027101b60ad815d0a720bfc46c406b81260ef41db853902ba01ac09881cb0cc602e4326406b8a72178c2db406981221252008cc65182a282c6008049103e004200bcc51002d019e6328c510c29019650b83ad07a20214457844680c735b4071840b1ada284432980cf011a0e2a02dca0d0cbe253402d405f80e6282a02ecd8306620d72024c0e5182a28345058c0109be207c1a940439a6220a4021400b86ee002a022c0450091010e257804280a30db45064049942a37941c7805c808b01143e78de70b5e0e3c02440159a620052022c0df030601140df805100e9017608280df00930114024818a80a3012402882f31bee1b9a02dc3c3151a069a027ce0b009d014670781d6809f383c234404b9c1a0202024ce0d03ad011e6f58564808b38540624043905a167201fc631142d00ce4248032800f001c50a40378d6a1ae4209403380da211c44a40319b060cc4329401b929a0c5c00d4007942e37e417985ab000d00ae4a580d4804f1ed43e482f68047284440581b4803f360c198854c803b24dc054401b8dbe010200bcc15141a282c60084df07d500560f68d76801f0d2c449400d941209341b04007942a379c1798016800b0ddc34c40038496000c00280071152077c00d824b000a001c4548a0b06b624dc00686e50dc61dfc38488e2801b)) (q (ReplayFast.packedGroup 4 0xdc43978731101626d4003880500fa1ce40c481590d0a01344e48839107a2092004c00314162834000865f1426284407b8a0912aa0404356832700da0ce2003c00100062834505865f0d5a020c19c8327091205740ad857e8003284c00080071422000c5068009129a0ee4505865f136a002c0008a130012282c0038a11005a1c82005c01b09aa010440885bf13c227943d4852909c204d41cf8037004e0012004ca0b0002284c0038a110006283430e8021142a00a4193400787721262002ca0b126e0772000c7a50002226c0018a0d1416197c002800900390016000889b0006282c506865f003a000c5068955000e284c002830f0a2200d42c88a0b0cbe02fc0088001001e002c1e483930abe21f408983090912074c01d830b136a24dc01584f3080e01e424e878e8017000c5068a1312aa004c3bc86f3113626d42c180710072170c4ca89e113ca0d62004c003141a0c5c0e481cb039e284c44d85750012284c17c8550801328444da858305ba074c1d489370072082c24e89e113ca1f1c28286910e0a1bf42bd8350800b000444d80031416283432f801d0002001c00680111b06284c44d80090792005450580811bce35b40018a0d113630040c8823f000a31944aa8d310016197c2c880bf10e621f46d385831a3a074c257851d0072) (q (ReplayFast.packedGroup 2 0x16c46183c304a2015403040058006283450580010d66197c00281cd01061ab42f3822b141209443cb40058006282c5068009064e284c0008003141a020c505865f0d5a0ce43448a170a321acc01483d10912057423f800500d62554504866f00a208ac090813d0d5500165058003141a000435980050af6) (ReplayFast.packedGroup 1 0xa0f140e284c0008539000628341938a0a8003000c5068a0b0002197c5098005129a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400a000004000001000000000000000008000000890100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400a000004000001000000000000000008000000890100004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a000004000001000000000000000008000000890100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 52, 55, 59, 87, 156, 182, 205, 207, 218, 235, 243] 0x808000400a000004000001000000000000000008000000890100004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
