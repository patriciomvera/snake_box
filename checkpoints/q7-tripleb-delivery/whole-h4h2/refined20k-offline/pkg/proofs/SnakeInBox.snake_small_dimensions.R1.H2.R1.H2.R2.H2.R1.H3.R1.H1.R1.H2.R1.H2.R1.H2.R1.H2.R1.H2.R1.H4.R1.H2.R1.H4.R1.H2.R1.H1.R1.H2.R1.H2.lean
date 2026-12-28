import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13766727e)) (leaf 0x17a2c45688d)) (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39833) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x14d86a)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625449883) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14ce9228a)) (leaf 0x1722d452895)) (.fork (leaf 0xee1642b817) (leaf 0x6704e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3783f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a432849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x1378be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x141e7c4f6)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb615c29843) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x153876)) (leaf 0x18e31461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722644a889) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15aeae292)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d22a453889) (leaf 0x12964b276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 38 5 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 44 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 41 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13be704de)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1a21442784d) (leaf 0x10e1f5))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1706d929e)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619431823) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15369f28e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc21642b819) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746689d)) (.fork (leaf 0x1922a444809) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x19e334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11b806))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10f1a5) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1448d8)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1aa1742c855) (leaf 0x110a1f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x188f0a2ac)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x160eba572)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfa1742a81d) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da39471865)) (.fork (leaf 0x11218f) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 39 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 50 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x139e6c280)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14e8ec)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842e821) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14f69752c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c23646a859)) (.fork (leaf 0x14624c41803) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x144e82502)) (leaf 0x1622bc48831)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x15587a)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1422744d895) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x15deb4566)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742d855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 39 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 45 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 42 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13f677282)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xae15429813) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d432835) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x176ee62a2)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x111197) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1576a7290)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x109159) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x149e8c288)) (leaf 0x1e62d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x85))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2b7)) (leaf 0x19e324638c3)) (.fork (leaf 0xe21a433865) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c22844e891) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14c8e8)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xc217c2d81f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x1a224446889) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de33c6588f)) (.fork (leaf 0x10c16f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 40 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 47 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 43 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13866927e)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x168eca592)) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2781f) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x14685c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x79072))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23646b899)) (.fork (leaf 0x20220430841) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1101c7)) (.fork (leaf 0xde1b43584b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x142e7e4fa)) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c29843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc2b837) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x154878)) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15ceb2294)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742d855) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d6394718a3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc35867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1722c454889) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 38 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(prev h 41 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 49 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x13de74282)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1a214427811) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d439865) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1736df2a0)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1488e0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15623c45883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x148e8a288)) (leaf 0x1762d459893)) (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc7b8ef))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43a869) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x18c7112ae)) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1822844e899) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x161ebc576)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10815d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224447889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1de3446788f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x120890))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 40 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 43 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 50 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13ae6e4da)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439865) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x14f86e)) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431843) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa25449815) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x14785e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xb215c2a849) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23646a859)) (.fork (leaf 0x15224444809) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2b452825) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x145e84506)) (leaf 0x1822c456831)) (.fork (leaf 0x1aa15429815) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x10a131) (leaf 0x1be3646b897)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x185703604)) (leaf 0x1aa334628c3)) (.fork (leaf 0xde19c31847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17a2744a81d) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x15eeb656a)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ba1742d84d) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 39 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 42 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x140e7a284)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xb615429813) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x10f1d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x152874)) (leaf 0x118a2f)) (.fork (leaf 0x1ca1b432845) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1596ab292)) (leaf 0x1722dc5a839)) (.fork (leaf 0xb614c2581b) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da334658c5)) (.fork (leaf 0xda1942682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14be9028a)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x4f01e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2bf)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14e29451883) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1656c3298)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xda19426845))) (.fork (.fork (leaf 0x104139) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcd593242))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2b45588d) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 41 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 57 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 48 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(start h 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x137e6827e)) (leaf 0x1da2b45288d)) (.fork (leaf 0xde17c27847) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1686c9590)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a625c49883) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14d69328a)) (leaf 0x1722d452835)) (.fork (leaf 0x1ae15c29817) (leaf 0x6d05a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043e879) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21a432849) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11ae2e26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14267d4f8)) (leaf 0x1822c4578a9)) (.fork (leaf 0xb615c29813) (leaf 0x112a23))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17def42a6)) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1101e9)) (.fork (leaf 0x1722844c889) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14a864)) (leaf 0x1f22e45b899)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc3382f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722a452889) (leaf 0x12a64d276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 38 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 52 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 44 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(filled h 44 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 41 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 58 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1418d2)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xe214427849) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1508f0)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619431843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1546a128e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b849) (leaf 0x19222424809))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623445883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1171a5) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x148689288)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1aa1642a815) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b235c4b857)) (.fork (leaf 0x106a0b) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1578fe)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d638c6586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1616bb574)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3a472865)) (.fork (leaf 0x12223c46889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 43 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 50 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13a66d4d8)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x16c6d129c)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15069928c)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235464859)) (.fork (leaf 0x18628c41803) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac2582b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x145683504)) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x104131) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x184f022aa)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15e6b5568)) (leaf 0x1101b9)) (.fork (leaf 0xfa1742d84d) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 39 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 42 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 49 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x142854)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xfa1d432855) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1776e72a2)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea1a432863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x117197) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x149862)) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2581b) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846f8a1)) (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a23346584d)) (.fork (leaf 0xe21b43282d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1458da)) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x87))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c4b857)) (.fork (leaf 0x104a07) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2bb)) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c32849) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e821) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x164ec2298)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c437869) (leaf 0x121812))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622b4558a5) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x140850)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc72875))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1696cb594)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842f85d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14ee9628c)) (leaf 0x16a2944a835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x144681286)) (leaf 0x1822c457831)) (.fork (leaf 0xe616c29843) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1816fb2a8)) (leaf 0x1c632c61883)) (.fork (leaf 0xde1a433847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1762744d893) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x15d6b3564)) (leaf 0x1822e45a899)) (.fork (leaf 0xc21742d81d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22e454889) (leaf 0x12c651278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 45 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(inc h 42 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 59 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 49 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x13e675282)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xae15429843) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e635469853)) (.fork (leaf 0x1ea1d439835) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x151872)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1566a5290)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642a849) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19626c45883) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d63346584b)) (.fork (leaf 0xda1ac3282d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x14968b288)) (leaf 0x1762d459833)) (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2b3)) (leaf 0x10f1c5)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1422744c821) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1626bd578)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239452865)) (.fork (leaf 0x14224446889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19e32c6388f)) (.fork (leaf 0x108a0f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 40 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 47 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 43 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(start h 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 50 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13b66f4dc)) (leaf 0x1de2fc588af)) (.fork (leaf 0xa213c26849) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e234466851)) (.fork (leaf 0xf21d439835) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x16f6d729e)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac32863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x15269d28e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xb215c2a819) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15226444809) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x146685508)) (leaf 0x1622b448831)) (.fork (leaf 0xea1742c855) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1568fc)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1606b9296)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 39 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 54 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 46 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 42 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 50 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14167b4f4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1181d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a6ed2a4)) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22644b889) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x159eac556)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1622a453889) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14c69128a)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xee17c2c857) (leaf 0x5702e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a432829) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c629451883) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x165ec4298)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xce595242))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622b45288d) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 41 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 48 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1376674cc)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1686c929a)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x13625c49883) (leaf 0x1035ff3fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14ce92522)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xae14c23817) (leaf 0x6a054))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11a62d26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14267d284)) (leaf 0x1622bc56831)) (.fork (leaf 0xe616c2b853) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc39857) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1538f6)) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x15b6af292)) (leaf 0x1722dc54839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc3384f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a452889) (leaf 0x129e4c276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 38 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 44 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x141852)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xc214427849) (leaf 0x1141f5))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x150870)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744a815) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x153ea028e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b21842c857) (leaf 0x15222414809))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b435865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1131a5) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x147e88288)) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15787e)) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1bc33827) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1616bb296)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11318f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d62b45588b) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 46 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 43 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13a66d280)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x16bed029c)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842c821) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14fe9828c)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x18624c41803) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x11a804))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x145683286)) (leaf 0x1e22c457831)) (.fork (leaf 0xea1742a853) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc33837) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1558fa)) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1422744d88d) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x15e6b5294)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xba16c2a81d) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 39 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 42 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 49 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x13f6774ec)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d42a835) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x176ee65ca)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x114197) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x157ea8290)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe1742d84b) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a23346588d)) (.fork (leaf 0xda1ac2682d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x149e8c516)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c63897)) (.fork (leaf 0x102a03) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2b9)) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a433865) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227448821) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1646c1580)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ca31452865)) (.fork (leaf 0x16228448889) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c43786d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 40 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 47 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 43 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 51 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1386694d0)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1696cb29a)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10aa13) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1de3a473867)) (.fork (leaf 0x1a62cc49883) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1468dc)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1b235c4c859)) (.fork (leaf 0x12622c41803) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1438d6)) (leaf 0x1822c457891)) (.fork (leaf 0xe615c29813) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1548f8)) (leaf 0x1a632c61883)) (.fork (leaf 0xee1bc34867) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x15d6b3294)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742d84d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639471863)) (.fork (leaf 0x10e18d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac3384f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1d22c454889) (leaf 0x12be50278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 38 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x13de744e6)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb615c2a853) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc2a835) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x173ee02a0)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x155ea4290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746689d)) (.fork (leaf 0x19623c45883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x148e8a512)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xea1742a815) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e434859) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x18ff1862e)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1c22844e899) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1626bd296)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10915d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239462865)) (.fork (leaf 0x1a224447889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233c4784f)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 40 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 47 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(prev h 43 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 63 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 50 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13b66f280)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439855) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x14f8ee)) (leaf 0x1822f45689d)) (.fork (leaf 0xce19431823) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1478de)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xf21642b855) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b23544c859)) (.fork (leaf 0x19224444809) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x146685286)) (leaf 0x1e22c456891)) (.fork (leaf 0xba1642a845) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc33857) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x15687c)) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c31827) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14b866)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xfa1742d81d) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 39 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14167b284)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1111d3)) (.fork (leaf 0xea1942a835) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1528f4)) (leaf 0x2023045e8b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x159eac292)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d639c728e3)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b42682d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778b1)) (.fork (leaf 0x15229c52889) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14be9051e)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5602c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x63e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16629451883) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1656c3584)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x10a139) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 41 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 44 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(finish h)⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x137e684ce)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x19e1bc27847) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x168eca29a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16626c49883) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14d693524)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x72064))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043e841) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21a432829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x142e7e284)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1a616c2b853) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc33857) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e6f52a6)) (leaf 0x19631c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b22844c889) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14a8e4)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1d22a452889) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 38 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 52 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 44 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 41 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x13d673282)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1a214427849) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc32835) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x172ede2a0)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431823) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x148860)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623c45883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x148689510)) (leaf 0x1762d4598a3)) (.fork (leaf 0xba15422815) (leaf 0x2023fc7d8df))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021e43b869) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x18bf102ae)) (leaf 0x1aa33462845)) (.fork (leaf 0xde19c23827) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x161ebc296)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x10315d) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3446788f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x120810))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 40 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 43 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 50 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13ae6e280)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x16ced229c)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c32863) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x150e9a28c)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b855) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23646a899)) (.fork (leaf 0x13224444809) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x145e84286)) (leaf 0x1822c456891)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x107131) (leaf 0x1b235c69897)) (.fork (leaf 0xee1cc2b837) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1857032aa)) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc33863) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13a2544681d) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15eeb6294)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xba16c2681d) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d639c71863)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 39 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1428d4)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0xfa1d432835) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1776e75cc)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1b434865) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1498e2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2581b) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023846c8d1)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b43282d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x114a27)) (.fork (leaf 0x1ce2bc53827) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14b68f28a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021f43a85d) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2bd)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e821) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x164ec2582)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2d857) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c437831) (leaf 0x121892))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 56 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 44 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1408d0)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x14e86c)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e859) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13a2644a893) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14f69728c)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23646a899)) (.fork (leaf 0x18622c41803) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1388c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x144e82286)) (leaf 0x1e22c457891)) (.fork (leaf 0xe616c29813) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1dc39837) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x181efc2a8)) (leaf 0x1c634c61883)) (.fork (leaf 0xde1a433827) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d88b) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15deb4294)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da374668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12ce52278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 45 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 42 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 59 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x13ee76282)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1518f2)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x156ea6290)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14968b514)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1742a815) (leaf 0x5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e42c839) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2b5)) (leaf 0x1181c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1822844e891) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x14c868)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc217c2d84f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x16224446889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x19e32c6384f)) (.fork (leaf 0x10a16f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 40 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 43 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(start h 2 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13be70280)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xa213c26811) (leaf 0x3e83f07c0f51e43905a074))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d439865) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x16fed829e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431843) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x152e9e28e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21642b855) (leaf 0x12222408809))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746a89d)) (.fork (leaf 0x19226444809) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x10e1a5) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x144858)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xba1642a815) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c63897)) (.fork (leaf 0xee19c2b837) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1887092ac)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x160eba296)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 39 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 46 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x141e7c284)) (leaf 0x1622bc56891)) (.fork (leaf 0xe615429813) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba35469895)) (.fork (leaf 0x1ea1d432835) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17aeee2a4)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422644a889) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15a6ad292)) (leaf 0x1822e45b839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722a453889) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c691520)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae17c2c857) (leaf 0x5b036))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15629c51883) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x165ec4586)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1be17c2d81f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xced96242))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 57 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 44 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xece3d88adb0f050ec63298655115105160a1814505050ebe32b860a875b288451282808757182c1d4c44b089209fa1d3ca01190109266418a4b0492293a185cc85078e0c2a1d1c43f087a09fa1cfc41d083e0a0a1cdd16b22f50bc61788fa687330bc47d2439585e23e8a1c9c2f11f410a6614c8eba871f0a6475c438b85323ada1c4c2991d690e0e14c8eb285630ac4756438185623aaa1bfc2b11d510dee1588ea686f30ac475242b5856a3a3a1bbc2b51d190dd615a8e8a86e70ad47444371856a3a1a1b7c00b1cfd0db616e8e2c86d70b74715436985ba38a21b1c2dd1c4d0d761618e0a85a30b446fd435b85a237e2169c2d31bd90b9e1698dea856f377417382b71b9d0d4e1738dca868b31c44b5433d98e21e6a199cc750db9019e6398066865730cc190c983162d0c7663c80c10a0604d2187ca2d190a13e425d430b899e12f2183cc7d106e34dc41a4305888a09fa181c13918f10c067dc8fbb05f726141d38c8085e33e6c0008f9c85db087c63e42d798fe0d441ab8c7d0f6a2292013cc79026a009c09d42cb97462e8463e806119010b1e56e8adf05010af67018e0501571c8c0558c82856b3a0c1458e8485633a8475181a18f6e31f40d087b918fd0a767488cd11d25072e75e8ebf03950a66757828f1d6104be7388e6f1c8e332c724400b8016397c736400b85da04bc16e8e2f05b6388416b8e1105a23804158829d056a0af41638299001645e48bb8d908017002c6cf4299853236b2163c2c71b6d0af615e8dc4856b0ad46ea429d853a3792158c2cb1be504be16e82db05860b441698e431c8a38c47198e2d1c3a387c7098e0d1bf637b409782b7056237346e78dc91b7a05446dd412f9bba375c0978c7885db0b7416d82c31cb2396c7238e4905d238fc7168e1f1c16380c65a8e0485d339247238e31198a38ca173c2e71b720a1c6dd42e7856236f216ece23051a389216dc2c305ae383a161c2db05ba0b0c15b82b11bbe37846ec8dcd1b9e37246de814d1b750b761698dee85b70b446fe42d785ae0b4c1658df085af0b446ff42d39bce000c6f442d19bea0a246fb42cb853a0b0c6f1429d856a0a746e942b5857a0ad46e142bd858e0af46da42c7858e0b2c8bb91751b1d0b2e0058d9c858f0a646d542c3853a0adc6e8429d856a0a746e042b5857a0ad46d942bd857a0b0c8ba91731b190b0e0058d9a857b0a646d442b7853a0ac46df429d856a0a746d842b5856a0adc8b991711b150ade0058d98856b0a646d342b1853a36bc15882b522de45b46c342b580163652158c2991b450a7614e82b122e245bc6c442b18016365a14ecda5053331cc6d0400b98de364a004c0091a5e002a14bc0091a5a002a14ac0091a56002a149c0091a52002a148c0091a36002a003c00919ea002a002c005194a001a147c0051946001a146c0051942001a001c005193e001a000c001193a000a145c0011936000a144c0011932000a143c001192e000a142cc7518e23242141cc7318de323a140cc7118ea323213fcc6f18e6322a13ec00b18da002212ccc4d0015095e624800a84ab2f0400542539776002a128c99d000d09364cd8006849726640034249932a001a121c993000d09064c88006847b263c0034239931a001a107c94d000508364a580028417251c00142099286000a100c93d001507fe3e6800683f31f2c00341e78f92001a0f2c7c7000d078e3e1800683c31f0400341df8f7e001a0e9c7bd000d06de3dd8006836b1de400141b38e92001a0d8c747000d06be3a28006835b1d0c00341ab8e82001a0d4c73f000d069e39e8006834b1cec00341a38e72001a0cbc737000d0656384800283231c1c001418f8e0a000a0c5c7030005061637f800282f31bf400141778df6000a0b9c6f7000d05c637a800682df1bcc003416d8de2001a0b5c6ef000d05a6376800682cf1bac00341658dd2001a0b1c6e7000d0586372800682b71ab400141578d56000a0a9c6a7000505463528002829b1a8c0014141800e1a840024133800e1a7c0024131800e1a74002412d800e1a6c002412b800e1a640024125800e1a5c002411b80061a54000411380061a4c000410f80061a44000410b80061a3c000410780061a34000410580061a2c000410380121a24005410180121a1c00540fd80121a1400540d98d02002206bc67f0011035633d800881a719ac00440d18cd20022067c667001103362fb8008819717d400440c98be60022063c51100110316287800881730eec00240b587720012057c3b5000902b61d8800481530eb400240a186f20002047c36f000102361b6800881170da4004408983660012043c1af000902160d480048107069c0024081834a001203fc173000101f60b8800080f705bc000407982da000203bc16b000101d60b3800080e70594000407182c60002037c0d7000901b606a800480d3034c0024057819e0012029c0cd000901360658004809303240024041818e001201cc0c5000900de0448000806701fc002402f80fa0012016c079000900ae03b8004805301cc002402780e20012012c02f0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1052345cc7906b2016c09a46899de6210c77a45218a4209fa09dc13b18f11a1e14389a50da61aba209ca8f152e3252019cc81081e104c1cb803305051a165d1868396ee35c45b746338c66376a1b4c3691ccd183e307913e8d03183c89e42bd857a381a2fac5f51c2d19fe63f80c106b20b3a33ecc8312ca2a9c525467b96de2dcc2a689cb0d5d19de4178c7c8ce3320c26e896514a519be88c8ba5223510868068421201d19b61448439043d19ae7a288b91e8d19a682f8a8320c1199e01382828ccb21441278285000a0a0a330cf8106ae3dfa32ecf531eaa3d147a38f3919e63cc232dd00d141e403a32cc0c3017e12ee4518c7e80e7321425d8cc3098901c6039807105d9195621d84c08c9f2a9c2f5c3c90bd60a12324c0f5063d089e1138c7c8c8f24b463e463f980e300464a463d8856130231cc4c11a0a12ea214ca7f14f632521abc35718f1102e1968314880709ec13c827e86df13ec63c436b98fa1ed4093435d83920c52174c189066e07b216ec03b03d90b6e0b4817113ad0b0e3f887f305010ad614386ae85631fb43f38280853b32142058403097502864d18b8313c101fe03f80a104fd0a6663f87ad1166229a09fcc79060632ec09f41298936125c64940ffa01a10a4807400b853a18e414c82b105a23a7c15a836b06ba002c16182db05ba39fc74082e9025238cc7188e711cde380c70280ff0ea231da094ce0b1c3e0dbc7188e6f1c2604a463c436f9c5a386c7158e411caa397c734435d86ba38ec1b7812f1ca10dae1b7812f06d63954735800b1d0118e60e58ec8853b3b7476d8639053a3b3231cc2d11d360e041c7837783963b1a168c3770c720da473582d106d6395a31cce7d06d2397c733436985a2394c72882e905a70adc71b42d1856e0d7471e42b786d218e431e82d105a618cc15b463d857a382231cc5f51c3118ce63c8dd700c63762318cf8d000e3e3a317cfc7000a3f22314cfd50c523f5464283d31fad18a664089a71fad188663c909b0a0e426230dd10f171a4442307d13b0c5a44e22fed15b052e45721b6d163001245921b5c35d1c820db42fa82db1c390d761b585fd057a0d722fec5f51c350af670182bd18ee029c70242cf859e31fa2fbcc7f0f6a24b445545f59c26030c70a43f59cde39c43b9876d0509011e63b86c518de011a111cc7f0f6a24b41fa421f813a0242040cc7d043e020411145f3851a0a0a2f5c95f13c117865518a9d1929177e59d8b208aff43bc2bf90f08bb7068406188a1059d17664d18b8316e9175e1f182808ba331f441881d302e60a122e7cc83060a35dc52845c5990e2bec6b38afc860b292464141d398fa049c0e9883085b31104182404985b231fa01cc2890072025404840398072012415345c396e235545bc45c1891202a424745bf958e2b2414045bb88a232122d9c76318ed06060df8181045607ca2d7c25f012101964d789b10501018e032806318f915d62ba85770505039e07180e704fd16ae299853104fd16962d385b11925166650a8a1f050916566418a4f1ace29422c9ca4b1905162e312851d0c2d162657b8c868af7029408f45798ede1dc464a456f96562c9c5928b29050a1da43b58c948adb43bc59690f08ad32a5454d82848acf0edc5284565909632522b1cb8313522dc22b0c1830819049e4168c7c824331dc001803f050a049c0908cb3049112de21784b680cb019436a8c8088ef195c23b455b8e2a1d722acd1410cc6450a2abc9a915ba2dc22a7c8c51929153656a8ad30501152e4d489d88a933be478745479e8a0b947a34539897e320a09ec13d18f114de5298c828a6b260c5d683f68a5731dc0d781ab0eb5148e2c18c928a272c6c6b58b1e84a3448c1499124834f069c128449fa0be127c8304511a1de43c459d8b3d0509107e488841e8a1f10bc308413998f232e409c44bf990a12fc68784ba8a1b1f5c5ba40c3818631e2284d031208d14163eb8bab1346120a280d0a7052242a227fcbab16f513868a284e089fb2aec3078627190d13de6428443097513ce4568c7e89df147430644ed92f20a12237c46f229d1386237914c89bf2c9c5928c9489b31854675860a89ab0c5c674831287230e444b48c8689972c646c18b1c897b13d4640446988d231fa25bc6250c1d12b625e8c84894f18ac250c2610c21126628e8c86890f219c3c144858c561842231cc3d08c5120e5ba8d8516e511fe877857921e111ee4f289ed13b511de130861688eb27646b789d688df452414a914a88db1ed458b4469986a118e3da88a2884b28c4212445998ae31aa22bc87b10f20a0221ecd13097910d60ca828086572b44195443384e60c4a216c7d716f510965178280845308a463e441f924a10761338314883720b46a7882e883312ec64244179412282c64a4415897e3212206c54119f6150a204cc85154a2ab464184370979101e0d8825184a20a121fbcc8113fa35bc4fd43b98772320a1facc7f10ee30d445143ef97161f5c5d583ed93462dca1f5c41719010fa627d8c8087cf31fc61b88a287cb0ca4133831887c731f43d8882c87c3127424c828287bb088c63e43d593fe35ac50143cd95b22b6c14043c9941a281c14243c584f2076c18943c38a2e185a1e0c76118ed0ef632c8c4318fd0ede53e83b687771134227827e8773092452783b795020a121dac76518ed)) (q (ReplayFast.packedGroup 6 0x146c28c827e833705ec0cd86a28f2f05ec0dc86a28f271fac5d58b6e8f230a141e489790d4d1e3664386970d3225843ca82848f172afc56082808f0b256c364475d89e6353436d423b81d61d7211ac23504760f823c1cb2916560a12290c2630ead02ae0558c768a3f147c290457b98ee0cdc2bd4781807603a40de80308eff195c305877d84ee09d413f477b8c4e09ac3064779845608bc1f0477783321a8a3bac1eb19b607b23b2c22b045e0a0a3b1c0a508e11d86293875f8c4a185a3aec34b065a06ec18f475b866e05ec0f644e389c62a9c641475787ae0f6413f4755959a2b3c140420f882e22ec1e4420b8416083c58b4751a0da41bc24f9053206a40fa3a5d0cb21c91d2686590de871742ec847838a8e8f419483c4745a076413a3a1d01320511d067f38ffc86f73f9c801435b86b60dea39fcf4b1ebd1cf67a58f648df718a479a46f79e3e3cd233acf1f1e750e0e1c18f0e8ce73b4477541cb83963b92319ced11dc918c631786331e9918be31486311e6d18a6314862f1e4118a61c186291e210e0e1bc83831df50de60e583791dcd072e1b881cb1da5199642482470cc9121e3f28ac105161ec43c784868c3724e43d2460f976e1e8a2fecc61168917b663088d48a17317c610436798be1e7a1b2c36706c913ae28584ea8963142c25843df8a160f7a027c5ed009d0be633a82f882bf19d40af415d8ce6057215bc2b70df50b9e15b8e6305ce186c73b4371856e0dc42fe8e6484a3094430746218c421bda39dd0eb21fd1ce687690fc8e6f43ac87e4735a1864362399d0c321ad1cc684283948e5f416c8394725a0ba41c2391d05b20e11c6e81890488e33402480f4711a016407a386d00b20411c2e1808ff285e33dac17847099eda0bc2383cf431ead1c167a08f568e073d0c7ac47019e2e3caa37fcf191e59002e0058f068dfb002c78246fb9cc60dc215bc6fb056e38e237dce351c9d0db68a9836c871f45441b64381a2a6455a1bbd15122ad0b461688eee86a70b44776400b85a2002c77842d386a63b52168c6fb06ee0e3c1c082d305a23a7237dc3531db11be61a98ed686db45541b6446fa28e11ba307d1370c1d1bde89a860e8d0344cc3404661a2621a02128d10d04a1188688582508beb441c2fa4399a2060e621cad09707290e4e84a83928a03424c28086212141140628090ae86033edc18043899f6a0e221bfcfb306fd0dee7d7837a85e33df417843739ef60dca1b1cf7906c50d6e7ba835a8c673ccc318cf1d0c5f3c34314cef707073b8c1bcc1cb1d9d0dc673a82e68397186c0e5838306f23a5473983708397072c760461b9cc217f671a8e4a857b372415e439b9b8e0af21b6c39b06da17f48b0436d86da45a21cdc39b0c3617f48af461b86da459a128c2512242186c88b425184a244aa2fac5f5223e186c88a45f584a244a21ccc399223a186c889439984a2449a1cac3950c4242921cac50121650e4e1c9862121450e4e28090b087170e2c310909e87171404856430187160e4c1808fc4872718bc7e9438b8c523f821c4c38907160c047e1438b8c5e3f421c4c6291fbd0dfe1bf838906023f021c4c62f1f9d0dfe3148fdc86f70dec1bf83011f7d0dfe3178fcc86f718a47ed42f185e20dec3308f8a86f718c47cc437387320dcc3308f8886e718c47cb4363872a0d8c3308f8686c718c47ca435b87260d6c3308f8486b718c47c9435386a60e2c1698e9906fd0d4e0e58ec485cf0b9c1c4837b06e63a5a173c1cb1d850af61b185f5057a0d6c17383530c65141e2838c788acb29fc53d8565076d0fa64d689a307d210621d5c651075516be14480bb0b5d1bd619381870555177e4bc85de8de70724205467189a6320c60486708de30a24388870c8ddf0a2438c870c8ddb321422384f90c7102461448099012105d6145851b02fa05d2375c28901b602ec04846e9851202fc048456f851216ba2b0cc870aee158222ccb25164e15e42b7429185222a3c55c4009801211622adcc770e9a156a29ac53519010b5e1a682d686c30d5c1b043b385160eca218c48f1a02124210fc0ed051202f42188265043d12362498cbb09191b9e63b875f1a760ed22a0c31519be0c62056cc87015a02d42a046e583de33340f84139827204f2206c40d190d1b8e4188c7c8dc322ac63f46dd914e31fa36dc8a918fd1b664528c7e8daf001c49f46d5906631f2365c83518f911c62388c828d9300044a8429385262f0a363caf9190d0a5614a8c4e8d8700144cf467993f6320214bc2970cf1048e0918c76898b131464244c389863212260c4c119091afe3ae8c768d771d6c63b46b58ebe31da357ca5119051ab65268c8286fb00041be46ab949e320a354c29115710f561ea8c808d4f281464046a593fe320229ec53d190d1a8e145817488e711cc641447988f2320a350c2890121047e08f8c7680630a1c0184225844a31f22a2c545190d14ee29d8c868d3f1504643453f8a7e321a2a1c543190d17e614985f88443088463e469d85161e0a16ac2d518fd10462088c808d372bec643469995fa321a34bcaff190d103e14b8c6486eb103c6404137826e31e209ac13518f10da6144870c85a70dd41b48e79025e39ec63c8e5f1cc639341698e3101ee38ca1b4ce5f06d11a5612d8693869a0c7a348c0f301de09fa347cc77121a1c841e0468d89ba) (q (ReplayFast.packedGroup 6 0x1a8a016c1ed005a07ca2c8c591171a120a487c5471ea5082e142878312f22c720abc87310ea31f449687b504160a0433c815706d521664bf88588d5b1ab46b186aa921728a4515828091df31e4070813a84530884670822891d73d141798f468c7b3214269863c8943195c25048e38386102a46fcc7f186a1ed437048db98ba1e4a31cc63919090ade6419037093e0ada170c783157a144a156c34d01be0c6204fc09f05c20ab246bcff91902406c80e88d588424004468cfe31fd5233e80b901908423f8c3a048cd8db2356425d48cb918223261618b6e918326844d2828084a7094c12a8b1e8a8303ac1948540917f32142628809079603a2441c9a316e910f664283c709ae10f420a46fd89ea10ac244435397062de2005c39b0dfa002c76f881280170d4c005484da16a2b5c85b439b9d22062474942bd857a220c63b86c5073515ce2b9884d1905212e8459089109622ee5568c768fbb1f7464148b981be071c44f45cb8392172c2d048ad8d123b32455c18703d922a65f48bd9162d229e54d8304914b32041d381d30791228e61a8ad117f52286738814b1cdd09061208b1e903b207463e481f98fe31f442087b5103e0ac23ffc7ff18fd227e02e889d807600c2410c8211909226e64382850f1a258412689e0913334e435a45cd8b9a168244bc983164522561a884d491272e344ed424393b6090c4ec441b8d8a00c40e340b3883631f2049c0b3012509061208b16911f13d4039488d81120a0a445cc7f186a1ee2444c4270505194e32986168b47168c6494009985e002241dc83b0509221e87c90fb08fe436c87146359e8a230c7a342e78c6a0a5a15bd03f20a641a2097c2b7025e0b9a047cc8501d6023c26084f918f1220e1cd80450579204e77982331de912ae82f84ab20c120164098c808cbf32045068804892b197c1d284891a3212522b2c5650d523252423cc7d0f562c7c0fc86ca811f321404780eb108e096c047484786520c641a68c789083211c63e483398fa0dac3da88408cb33bcc4288ef489c72104093408f89c632140758c7f0652150463e8315011e20cc32c8c3518fd196627a84190386215c04887b50cb1217678d8f22907b31f463f87a90d96079c279483197ae2f545b744e3811e321407584f508320f441e58854811f138c4198c8509a6320c607862d065230246438c8101d6099c2a0831518fa1fbc5d588310832167c012818703860a9404c827f011e14f45c6883d16e520de63e8c7f0f521b840f386ca89c732045d08c8118fe321407584e304ce20da271c32910ba320463f8833190a03ac13384e30a82321c63e8883106630d463f488390de194456884690f6a2c5c370897910f306941424871830e0a92437c6270c2d21766408c85106603ac133885d175631f4194854090bb321463f80eb0652150418a8c7d0fde1ea436581e7186a1b8242dc4f9027a17040a24291835e22f420b8291192920067a288c71e8d15a682f856920c119c60c3854283bf1b6c0ef84ba80132e9c00441ad8a6e06b42c944e389ae138c26988010ce206b433e485992b21b2242bc3d1079609fa137c26f04e209fa42ac26304ca09fa352cc810d4a35a41d3450597161412429cef310923bd2426cfa907223eaa425d08909c6422a2b9cfa912ce3eaa2b8c5730ae120f65e38b7490673214075883304ce182c306883d1012135c2698c8309c61f7c3138c86907b195c63f883c908f1ed45d1836b10830594365483d99023214075883797420cb42a08c7d0da20d0c1b5483589f231e2415c8b1105520ce64280eb106a13d420c83cf1016183419486270a820c546438c7d0fde2aec5c18832906b320464280eb04ce182c30686510cae31fc62083290c4e15046438c7d0f6a1b8425d81a50f062aec289483397462dd2418c4f918f11ee663f88b30f7102864b280a0905f1a74140482d8b7e1762415c8b7192920a682b906c8127024c350482789f631e2412c35103aa0c4a02fc05f0f010e861d0837c88670d3421948238196324a353cc8107920a144bb86a69043134c2564805900a320240fc72d097520765d1836a9037434c40cd0e721f1205627d80729027260c5d086a6902318842fa846f0cc20ddc270838e8ae315c4649480f916a0a12406c34d18f1202e1e883cb0805202664284c11a0e12b2402c8051ad232043688bab074d201e4ed8d6313b9201664086d117561a92401c71706d120061e4828512c202823ffc8b50e561b6a3fdc58903ca1a5a3fcc31319ba0c623fbc6b305691fd663f87a911661b823f1c1ff03c21b823efcb8312ca05b64ec816d13c11f761db828512be1aba3edcc8717062aec3e247d984ce1f46315860c8f9f320c4b28c1d0b251f363608b9313b10d0e3f7840a864b0c941a183188f97320c14283b70e3e1aba3d7c9110f5d067e33f819f0f93068458b419f98fe197c0cf867e8f8f31e407a834d02691f1664387830f191f0e6418c1d0cf91f0630587bf8cae31fa074c0e501d209fa3dec2810cf20ad23ddc27704ea1d5a3dcc7ad0dc108ee139823a8f6f2e645bf8b788f5f1f4c48341ef83de333c0fa41dd83b6077416c47a58cae1362107c3c91182083a3d1c657094d1e7e136826b0ead1e7663e8bad06d51e6e35b82b48cf31fa43f282808ba319e435282390ba11e660d881b30dad146e35c82b48a33) (ReplayFast.packedGroup 6 0x20f469f883694df151c7a74a6d962e35ec58c4749a1ea43dc2b690c70e91291687790f1167a2912444d00d201e03fc4444a6b825a04cc3ee494b9296320a16ac00505090b3e63f834d01070b5404182ce94c7021c2a2494b92960ee2530c34d059d29763f78a0f064d296e5bf8b9b16f516668068599201d295e030837494a70d5c49683e494a31ecc34e48a390ca228a527c5dd1901293606084f90911292e63b87710d7a1aea39acf7106763dba168c73505a2292477442d185a23c02524cef31dea3b846728ede948f40942239022948b43bc49d90f08bcb17945d08c8094871d3c3cd4821886e2082520c32701ea072434a4a3f808a0cdc0fa46c787461f4234ccc870d8e359434c4a3d9902018427d8374947708c41168c9294731c541b44a3781ea31e251acb791aa22dba519cc7909f2009a267cc85085613d426748139d9a19cc77e8eff10263b7c3194a31990a13ec42b84be899f32141df84ce945f31043288b16945b31fc61a88650f72203c3704a2798fa0ac40934a17a0d241ac334904b0e8910b65d5842c816731f45d180b280c7018c63c4a158f6a2e8c58b4a1385960bb2223c44719091f3619480eb0629133e26784c4847f256c3e64237846e08fc1f04a119e8a0bbc7a34a0f862a331c18d47078c4e2632381c7070e063d147a38f3d1e6233cc797491f8b56182a462c6b503521afa399c3290ccf099c18f4291918a0a422b9cc7905b213e42e08666872b0e542b9437f872a1cca1b1c36306fd1cd61688f028ae7247c39a4501923e43521c4c50120ca41fa180c3890ae60c047fa4a0587123fc2491c3891fdd140628089228727420c1c949cd81f227322f2cba30bca31f24f5c0f718f1270607b8c788f231e4464049958256270244fc11313290eb608783ac913b046c56e86f88eab044c3aa486d954a27aa435c44319091d8e641863b0ec5037606e889e90b3268442c43438fd60d0a3e0c86b10da217c3e0419b8372066a3eac62d183d016e02d889c8d731ae43ea493b8b0e24ea356c6ad190508a61148c7c940709c407c84450dd100265588008940318b45e68610868b0e441a24673873619ca4ffc357069a23364668c7e809306843da8049069a31fa4fec965170627624fdc50718f232144fcc0f5098127d664280f5101127ce07686a093e30df413f49eb8e4227aa4f6c6bd13bd27ae4b28c1d14a927a615181868f5f24b443b87ae93c742041c9406580ca32024eacad715a218324e0c9c1190d274e4d783a0939f03ec20145d199020d5c1a88c7d17560ac436985d0939b03ec13f49c18f061e5436349bf84820a124decc1b081d26e64bd8841050926d630686a1135d26c61398652935f1494293827e8d631ac415a49ad89f6131a4d3cc79069a03d427d813a933f03b4078827e933b25943e6499b98f204ec655813c8c6318c4399489d81ba06f444e437986f20e0c2a488131dbd26668348997924641f4280483f98ee0f0469885b2907720fc41d42a790ea21cc140414f9ce239bc0a78c7880a7014c15349958b7e257436449938cb632023a3d00d1a16403a1c5c747071526464d9900e931f27047f142a780d20a9a4c6c60d1a2a184a4c5c7f115aa2dba4c4c9a3171a2de24c3cc7f0e56231c4c2c6db1a921b724bbcc79069a04ea190cba1064125d60e181c704fd25ce1588b6e875b0eb440143d387a6269c6404971854a015c155496b98fe3cbc33589699e723d3a1b8cc771c920dc240dc5f5123e206a4b3d0f90be9255e21b887b8c56185a36acc7d0f562eb433b8d530da9118e2318c7e87cf31fc396887b07cd168e2d485a28cbb3d5432e8f2f1e71255621786570b15254e3c18b1e92a318d440082848fab1f54343457f81da253a291d0ef21e215fc291494f817a1a8249dc58505062cec49d494d923e434a08ec11d02320a924a5c71d0509252609a8cbf026d02360468c9288f3320c23c8cb308e5251e5908d4b16352516060848e8157243439086be814f029c055494390d6303c5fd494190ee30d45fd493f80061294141493d81860304111493b80060a1249cc9810d9124de2ea8c80844b31f41128cab044d24d60bd8933866e0a9219fcb8b16f500be19f82a4805700bc01581f0886b0c0c0208134841b24ac01385c10505056e0ad820d08691f7e640865b202d10ee64284d308762022125c965170627843ef824b050924ae63c8143016e04ea123cef31dea091c12782829143140c0608488909b051c0a48c92909702e414144ef8c4a13ba01ec03d038e07b21b8c12f06e2228472e4811851e0a123aac7550f091cc65508aab19291be61c888c10d9119be33788108c63212c398438b909a212c1c543998cde0e62280c84b0a010e6e1cd86f886b715cc1ad437f8ae60dfa15ec39b057a18c47b243898ae60e22385c5730e150b4e1cd82d285a30e6c16846fb87360af437d462f87360af431741cb857a0e6c0e54925857a0e6c3188f5e87070e6c15e838286f30e6c15e837886e30e6c15e8370825f0e6c15e812e8c530e6c15e86291e751c0600587008dff002c37f46218cde1882128c66f04a117d633785f48e6b213439a4733909a1cca1c9c84b07250e5642590870729248e42690be923f2134860491d8e9a1d3c140491b9556103a091cc7701c21334091439192ce0e4464149178e9a1d3c1634913833a)))) (q (q (ReplayFast.packedGroup 6 0x26fa601cad71576321c2dc8bca903303bc05e8134846f1cdc4a68819046d30065c68bca978b2b5c5688abb17892e4e193826717252ffe2c285870505225607a889497fb2aec2ec4b9587922e525fccabb17f22e846ab835297f32e842ec4bf7864e2a1a5facad717e717646434bf199020edc3538285079235a44af86c29627259460481ac942f41048298a17162641a25f7c0b713350cfe5688c5d067d1f865698858867f1f8419f4beb86920c0a02dc05b07752f9e5f38c868f0f1e1c3d38a9c8eef09d43bb4be7983a1f6a5f0c7ad167a2c625eecc0f11452526060894897b7037c194869497af305464a40dd990a038427d80dd17a70eec20c4405880a0df25e8cc8712ca2e0c60e8588979f10847f14bcb9682321a4a1cad118ba30cc4a14bc98e821d0a4acc959127126e661e8c7d137228525e3c2670f99218e430886305012f165948c869787252463c46a3897e1ab20bfc17f0d452f061a680f5062529865308c7e867f268c19f4bbf98f22ef607a8822875f110c1d74bbb8bbe0a125dcc96506092b9e43a8ae6976f1eac59e8a98886703d421945978b2e32120f1cc87050a1e0c0f185c4878305a41e04bb584d221dc19383148437086c09a4bb38806182a2cbc4430b2d2ebe4c18b4495cf1cb451c4597975e165c573841897270d443244ae789f231e253dcabb0f622a645738a9c943729ec1db842909be286c5c947cf8e421f3a5d8caa512ca27625d7c0f518f1129682f84a520c12dee5c189a316f52ea61358b9a90f320dc2fb824110f212ea467cff919023fb480088ce927f417c83084ab127e15a25d3c9650b252576643896315fd229e4ae897f0d91214638e88a6909321244288284974b3d141778f46973f25fc15846cf8d9e1ac616186b105012e763c18b210a2625e43d68284973705ec3514b99888613625cbcc3d06411b8e5cb85b302c205ac3714b9782c605bc37147d1886e1f425cac8070d7a17aa337c3b714a90c2e0c3866e80a310ac1854035806a01425c9c84f05252db65b6828097231e1c1424b13893e40d257cc16b0ced1d2686d90e30e91198633084e08c8b18643228612948f186430f8c929047208c642466f8c5a302429e406780c6019a1b8cb1315f103de07b837086f32c4c07b8378846f08dc3374743948e1d0a15ec0f716260af238dca470e35142652385088df703dc58986fa8c5f03dc589862e839703dc0e5492581ee2c4c492438381ee2c4c1c1412f81ee04ba2a4cb130a9118a658980f70c511c06589870080172c4c0058f171e5911be11b846e89c308dc2704b8f948e40b25c4cb131e292e165898f129703291c8174335866a08b40f944ff8fd62e0c62e8ac5134613fa5bec2c316f51f3e55287ce96db15343d98b1696cf1af435b82850a9a09025b2c28b07750146028803096b71854677860c96b331e427d8418895b12b466484c496af13ec07a841896ab1eac0ff8a9896931eac5958a98901f22cc4074b4782fa1a8a5a2cc3d14292d060c386270a792cfe3488418904713e427b40d18d3e208c29e80d10d3d2cd62a38f2e849f093c0fa4b339ea23c6c37b4b3195a21a1239ec73d06c5209e2dc81ec8dff2e0c5628b70810f022404381f48ab33fdc3a38ff8846f08dc8a08c41228508de2ac8c7e846b2c4c78a86fe825308d411b812885e70f0469983b485b732144e08827097d05c616d81711ae2277a177c2f305de0a0a597cc8507a6270420c84f513463202596c65118822852594c2670e0d2c9e3f781c118f91dde0be8776962b320c4af8ade96273c241348f0a921f31fc7988f3d121d2c4631284370c192c36221865715692c2e21b84ee80cb041c64086d300c92ad655a860a9613195c55c4b0789f231e2582c94d21cd12de32b84b68a1b2e2c2864b018fd61a1257fcc8716521a5a39fc73f06b52bf636983a695f70c9c0f64947892232f42494239847209344a34af981ee091c0a7837892d33c6c2a38f2312d12bde1a680f50ff12bd631382aa95e70d340e4832d01be0c7a04fc187013d19c628e86270ce1027e19b809e95e3321427d80e10829130e64284fb01c2130a032c0650d492bbe2dd841895d3195c33f4ae3990217541e78374955b2ab42624aa1954203de7188e3301ee31e2537cf251e7229ba287c6570a1d29860608a6095c3248c8024adf99062a94390830495bb213409c4671990e16b43384acf990a134c566c0e109812b2e47e8f5a959326a44d58280958f195c21784a6958702fc2444ab98a3a110c4374ab7990e2e0c34b4ab59a421842559c44319092aae22e849290cf219c4348280955314743834aa19cbe04ba4ddcba315762dd24dbc9b713761afa54ec7f10d392a6658e8d6d163d2a4e0c481870b1107360e681c507752a46193826706b920462528a9510212a3e01f802903d52a3624e80b708612a2e1b18f4f1ec52a263048314950f099c5074735856e265a0cec17d0a7905d60ce817486c71cd41b1435b8e6a0d6a1b9c73506e51c2639a870885e31cd41784a85986a285228ccc8704fe05f428c481190220a0a28ccc870a3215d42064973975625ca026c493009a1222541c187064e215404e82a490bb09b422580bd012119767a9865d0cd62172540cc5d190a110c30a4a7f8c4e194422182670c2d29f65c68ae115ae14f2422cc7d0f5621143654a7998fe) (q (ReplayFast.packedGroup 6 0x21b434b8b2508b20bcc2d989190d7a104c5f34a4b901e292c415408b811631e25dfc66b1e6117ce87790f10a22161c2c285f296f32e0c4dd47b796f21edc5c3882a9293252463c4ba792ea0c523bbc1b90eed1dfe1ac813480ff110c586877f04ee01fa5ccc27315692e562c28544959b13e45664ab793822c1c31c47df86460c7a213c42719091bc64d78b108d3f1a7c690853a86e3391c76686f10a9200141b843c187821afa3a3cb3d127517765c787470fbd1546075840a89534004066404d895215440268c5d0bca2b44341455d93460f4c2f88c80809b0134254855118ba157455b85e50fd631f42ee8c8113462b444f341238246324a31bcc87030e16dc31b853c956f321c28b48bf9666151c7a7455d98ba1794562868306a61fac4d188be8aa312a4026855115ea32122a8c5e515ae145c296852f190e2e0c40883d3131231e2254c5e5009a12a459381c703862adc643855d15862e6464282d9030e2e542c885510d3d2e6664280f518f115762ae804c972b32141f48c789587145c5944ab797062adc56284830bb20f4c6428c8105b213d45618418956f2e0c13383ab157617645ba8c8519020f4c27a8ab689530c9c5ca831504cd128e25184a91925209e0218826972b321407a8c7895eb19445cc4ac381ea31e255bc52f0a5a273427b48b987a222e2527c2b10d05279e1a98c0116f126266428691104525767b38372897b12f427b4913830e2bd245fca4f18f9220e77e8b848de3391c63b8ecd0a920de442983f487fb112c4ae42dd82f6244a074c6651de9034e2258ac2819b405c5c7408b86b20c7203ec8c70db1013603e85e5011601343f080cd18ba2f14012c5e9190e189c6428443094231fc0c389a3066e20445c68bcb0a4a03a4143803b054e07b40de84af00490336045804d0bd2321c31381870fc2268c03e83370bca138c1618289178a02564d184e3164e02544c482dd135d023639386f0810f31e40f78087040e080c181884d0b020512026c08b00fa1794640804d164e2f1c2f78c87030e189c642809108860f441e584e318ba03a455b8706809b3204045807d0bca220c1e983f907fa17bc643862713ce3174642844307a20f2c0268b8d10222b5c5d3404d990a110c6438627030e0cdc5e5802d03e614ec29389af019a022406988bf04da026402684cd09b60abc06a808c93cf0f4c2f78c870c4e279c642844307962efc2f78c870c4e061c04a8b9501ca26ba074c527135e03a442e8c78978f0f4c0484bbf95ae2b445d3c9d5156f1dec55b4b958bde321c0c38627012a26bc42e8c7895ff09ac55bc26d04fd279e1e88c84911f17bc64387eb035a2c02441cc81012201f206cc7811909024664284430be1022e03e85e5178a022c0488b27038e070c2ec8883190e2e345e58525135e039c42e8c7881232f1c642408b978a099c03e83370bca223c1e989e7164e06ec0e381c316ea0ea45c68b83190e2f2c0c386270a4a26bc29d80e710ba024404c80cb063202fc15780d90116309a4f3cbc71909223e640888f038e070c1d485f0911f2f1c64245f1911e32121e9c3d3190901f603e85f092bb02f4244447b97c2233a148cc7715aa24744d18c7f154a153416186b714862dcc449847b13ce315462d8a0b17c2233c38e88c5052216cc46c81a30db5233e5528b9490232dd46ab8b788be306ec6428b9318f117be5c18abb1826355c5ba45e993462fe22f3c4f90d2218e22ebc691129d13f62a48f2489c71a0c0d6ca7d16e502561a98b79171a14f203ec07d012a31f43f58c8518ee179422182610cae13f4552868518aa316c62e8a010f462c346438b8312ca2dd42c48aff0b2606b434b8b2f03ca0a1438a84590d7a2b2437387b111b2138a275c5490ded078e0ab8b6e80fb17940f18094804b31f43f58bfd190e189c63f8c79125a20cc3da8c85110621e45c68c410a7a2ad4292807d04da1a4413f8025083112c613689ae895f13e463c4365a0be4184255836483c732142218c77178a078a213c4f901ea18e20f1c26718fa31fc49687eb0f6a1b2c4198aa5160223f462e887918822ad45008611190e18ac5c18965035a25740f14095812a06ec642889518f10f7e3d68b3d0a250f6e34084e0812b321404a825b15ee31e21b2ca9b10210d8663e82b10bad040e8068427201d04064678b8e818b30245d340b992ca2ada04acc2f064e32142f2844304ce2f146188b27038e070c5ba8b8d07be0f6c5c68c85178a099c2218c7d18fe1ed41938c770bca13d442b83bf07f203e42608319154a2e0c1ab80d9190e20cc0c386270a76032c06985e90bde17c425884eb06ca025408081030116139404e82ae812b0d842bf80bd043e025424484911882031405c84af137d0f6e6408c7909f203d431c831901b22ff42f38c87179617bc29283da87bf2efc64243db87be0f6a257ca9b095d30c65fb8c78985f268c64283d3190213d427b80f518f130b641989be98532e94002895090933bcc77a8247051a2122599cf251665309e2f4836106ca17c243cc87918f92cce797896b1e722cca612cf6306c5212e04a86a0809b124c026884a984302fc37485c1012a0a0a60fc0c1059d306e060868a89fb2b5c56884fc983325c45ff4c17873a0df2069c64301a6124a609cabb06a530464d7886e981b321c31381870b7226bc29e49bf908e) (ReplayFast.packedGroup 6 0x2c321dac1b50bca0b5c05a8811171a17bc643804d12b231dc5528c7f15ce0a0414386b701561afc05381870c4e2d044d7826d064e0a9211cc72b0db906de6428c77154a0a242ad852710ae106a0dac2d711ce30fa05ac2d7187e31746428c5b18aa01342f289a9135602d413482a711ba31fc58689a913560a9c63f8d71190a31dc5528c87036a2b2438a855b05e61af422c8a990b8a06dc1db84a7086e1e8a05acc810bca013416b8c3f0472171c2f18caf135626a46b88c5d18b6355c62a83b505020ef405a82d711ce30fa05ac1b5016a31746428261161902d66b889ab13520a040da818708260a2c1e98c81190a31dc63f8c3d18d629443d9824115322bb419e860f1846095c337871d050a2d9c37387730ede31e405a84fb06ae0c0c07780f30d220eec4e945378e821d0c82044a7936e1aba211c7d113be12fa0dacc77190e06d422c87d50d7a1b9a209c7a71532079454e41b5953206d42e240b5990232145528c7f187a31ac52887b309760bec4bd8a7314be062454c86e10e561f8c12c8c79050a13ec00183eb143e104c643833d0c4e1e842f688d305d60bd41778423016a324c2db853a8827116435484de877b26ac4d48281051631746428c5b18aa31dc552890d0e4202ac2098787136e1af41db866f0d5e18b421b83bd16b6149463743bd935626a4140828b07a6321463f8c6b05f631b463c43b5990232bc6428c7715ce28e463f80c318f213ec3e343618c4e183211cc9ab135241d462e8c8518b6355c62a8ff91d9a0b4c168823517122a844098b851e521c0c8808c7d076a08e41348867054e2b2c46e88e91e62243c1788f6712d20dcc7b1830106c62814802870d11ae2e0438d836104d231dc55286690ab626444c78feb2002405c5c790450e4a0e5481f9035086e1e8a1b0c28106c21ec454c86cb02ca1f545868c8684730ed463e89ab135231746428c5b18aa320443682610a6e317462a8c5b190a0ed41308d711aae31dc51c87290ada31dc38a8c7d154a2d2453d8c7d169231dc552890911b2286c37185950d860a1421b84a7077a08e253dc55b0d7a26cc361456d961a321a29bc2810f622a6454e818903ca2edc62d8c5518ee2a944b28a7b08b22c942b686bd0dce16cc632833b014e14dc31582a4976f2c3464347d598ee11643c1871d05e519be63b8aa50d7e26dc35e866e84af095c3ea486d935626a41e98c8518ee2a9448687210156104c4db86bd18e61af44368721190a2a941448c2708362eda639c28105161e1c1db86af086e18945ad852518df31e434883e8976f061c31382610a7e2c445db87dc883731e42928527135e1a4402e841a987f30fc6378c84987f0b5c2f28c7d0fd61a1456b8abb187e0b5c63e87eb0d0a2b4455d8c8715aa2b5c63b804d15922b9c63f862704ce195c3094c3f96e62e345e546b18d4a2014031850702691a2e48e81630d61086e63f8c7909f2030410d868b0ef916be04e85ae843731e427c821a8eb706e43ad4803987a2db43968802843731fc63c83590182086c574484b8162212a2edca99164230fc2ed4c6b987a31aa1cad12f072931c60de8925837209fa1adc92506b531be0dd8b9318f1245648a890909bd31b622189890a4a0df2635cae716d9319e2278c6698d324b442f890698cf0eec4d7877698cb31dc1db842912121dbc35a4c278e52200a566cc8508862b32600cc7d18fe30f449687b51802233243ccc7d0fd631fc61e892d1082055c43c4a6f9e9e1cf248dc91b14dd277e2928690872b41641ca456d876e1e0c38e8a54872b41b44f18395161a15b2361c3b70f061b0c14242bd857a0d8a4dfc273069a1922055c0ab18ed0ed663e87eb18fe24b4420881d12c61ed461e8c77184e26fc4398157054e1cac38e891d16de053436c88dd035e0ed20f1cc7d0fd631fc4968841184e23f40f14895990e2e0c4b2858885af0b5c0dd8c85112a31e2430c9df1ae2275a36ecc7f0f66218436e4c638c4e26bc306431b864e099c18d49b9908e26e2630c25b15ed2a7e59284df08522a7c2ca4c5f8e5a27fa14acc15052921c63138870901709e440583bb00e501f6395807c98a30c9c13986271226314413980f901f626bc30982b30c1a0c6c0e183ba8adb436c64390c50ada08da62bcac912b20a02628c7f9062a0acc0e181c707762e62436cb49076e21b2627c9af179531362a4867490931bdc4248548978b244c6434b97869a09cc3fc42d7809a17946428bc5088631f463c84f901ea0fa44c08c7f187a1ed450a8b9709ee29dc640880b0ff20d5c4ff82d7064e2fdc5938b79108226fc6268c8698031cb46004c4d918e244a625c5f509c1312604c89ae930309cc57b4963987a26045698a148d8725ec4b186c283e307cc65381f0988f40645c74c458886109a490c9750d25246e5df8f4e87e331445c3892112350e7e1cf83f0988739c40aa8e6e8d0318b43564353958a0d4a270c251073211bc340838109c20db21fec50307f930ee6438545199e14fa61cc71f15361ab230fc85701210d062db861f068130c61a8831e8683136c1a08296985f149c4d788570f01257e4af8a0713bd309e63f8c7d0fd624b43da887898030a040a98a26897b268c1e984bc8827321c5c1841297fb13d440584f697f3310461a8be788862ad248cc16f02c619da209cc770e422a946438965183a))) (q (ReplayFast.packedGroup 6 0xb5c02d907518ba321476682d305a208d45c485e5009a00bc07b8813170a3ca43818ff9190202d43349101036e09a443a8869159631fc798890f05e23d9c4b4833706e63d8c1808363140a401438688d717021c6c06e90350296410c489809f0e4a0e5416f903f11122e3c80b90011fd63f8c2dc83bf008506de16b805b18ba32140268c81016a06dc082828905ae016c62e8c850bca013464080b50e2e0eb43968c7918fe038427d81b5023a321c58682750c3d06de0ef81870c4e06dc1308b0c83bf32042f28c87178e17ba021c04309ae0e7a0dbc337051231fc39686ef054a09ac30f414b9902321c5e385ee824730f44dc411d8bde1f0c1e9841480b7179402682d70d06043c5808c7d051232046578c85016a016c64280e118f1016e25e8b0118fa17bc02d411585ea0bac4268122805f0b5c01788fd005e179416b88f70d05039631686270cfa321a06ec62b0a1d016e4f38c2f190d00be2f2804d05ae02d4640805b190a052c62a8d5718b606dc08a828b0826037416b8c850bca013405a805b121a098401780e118f100be63c84fb097a17bc4088c87171a061c313802f023a0f4420a40dd81ba0a2c64280e50c3d03760da8c7909f6077c1e983e901ba113c226897483bf17bc4088c8716fe077c1488aa514d6080c3b386bd04710a461308337030e189c152811d0132215c20a4115990a2b2462b85ef10220a1c5218c87171a018c0758c7909f604e408a8809089e26bc5a0423993a21f2a0efc0a70e42098419b887080ff0f2c03f41b7990a320451c80c318f2038427d89a7022a10541ff87c6829732142f28b010d0631f40878caf1472030c63c80e109f61dfa02dcc7f15ce016c134885f10e62b2462b83370bde20441438c87171a061c3138bcb18920a9202dcc7f15ce043c3418c5d190a316c62a8c3d0296041c08d828b14a21ecc2098b6d03122a641208c7901c213ec0da805b031231fc61e890d12121d6446c8a9f09760cf452f81de80b706dc07083d307d2016c43c41b78bde20446438b8d16fe06dc0538721066e189c5e582a504da180c18541b7954a06dc0c48aa504060cf43078c2304ae1ab411c894a836f0a443b3414b98fe2b9c0878c85154a2b2462b85ef12b2204414386b71486321c5c68063005e03ac0da814b014e1c840c3862717960cdc25882a4829731fc0758ac9187a1d9c34581b70f5a2a6463c87e309f6052a0dbc7dd0eda068c0d78c790db613ec0db430b90ae01ca148c6bd13a2159a11cc76f0851080e10187710ede32542148c150d59077e30786ad1846095a0a5c14b036f0d5c18141b5886e134c404402f990e24340c38627179626bc1368099005d043e3f887f318ad02d616b804d016a270463b874d0e9e153462b85e50fe21a0c47c88f103be31746428261161a321464384bd0bdd02d616b80b5036a1794026810f0bd2321c1348627036e2b5c56886570c2506de0da80b50fc20b5c2f2823918ba06da11cc2d7016a06d42f28269009a043c2f48c87161a3212101c721154a1f741dc87690ed62f5a0efc5e5023631fc61e8b6d0f6629dc25d41b790fe21f446541b5836a179402682d7016a043c2f48c870c4e09845688ad7131906d60da85e5009a0b5c05a810f0bd2321c4d18811171a077c6198c5d17f606dc18541df8bca02d416b804d021e17a46438c8504c22c320dbc5e9190e149c29289a310221f846428c77154a262c3c988cb18fa28e42ad834b018631e40db89cb0d221ac20dac5e5009a0b5c05a810f0bd2321c0da8ad715a2189c13086570c2506d616b80b50bd2321c63b890d030e0cec2f2804d021e268c4088b8d03be3174313898b0a7609844b881b483bf0b5c05a85e9190e1794026810f04c22c3464241b58bca268c4088b8d0bd2321c0c3833b0fc2260c5b7879311962c9c63e8a3903e600b41018bff0bb5043e2f48c870fc2260c4d18c77154a31fc61e8ae718d60b0c08386b70d9e061c087862709c62374462823915ae300c53e847b1875043e2f48c8718ee2a940c382c318fe30f44c189a3021e17a4643818715ae189c6018b4114fa077a087c81116422c5c1488c77154a31fc61e85e9190e260c4d1868310222c8446c8b8d0fc6043c0da4291971a078446281b4847320445908b17171a07845dd853a83bf0a4461d41b5850a189c2ef853a816b0b5c61f8c5d016a2b5c55d8c87036a09a438341b5836a077c63f80b51576321c61f8ad705ae317431382611319077e05a8abb190e30fc5a58b5f15a62b5456b82d718ba32146408c77154a01342f28c3d15ce153414386b70dce231434581870c4e300c29f8243050a2f8417d898d04da09ac1dd885713e106d605a8abb190e30fc5a58b5f15ae0b5c62e8d57009a179446c81870c4e300c29f81b504c226320dacc77154a31fc61e8ae70a9a1adc5218243100e059c087828503be29dc5f0410f98fe31dc38e872b0b6606bc36d40b585ae30fc47e85e505ae02d440885ef190e30fc62e8c85009a06d41da810f04c22c32087c41316fe2e346438c5d18b6355c62a8c7718fe30f452887b303122a6412083bd18fe1ecc61e810f18b6315463b8aa50e4202ac525823916cd0ef619e86270c1e14ec6118b3904ae0ef435e85790dcd0ef663b8aa5076e0a1438e88c513a229521dac5e505ae02d42f78c87187e317464283b504c2) (q (ReplayFast.packedGroup 6 0x31e40178c7f09f630f44e0828903221d340c580d118fa32bc2f185c700762aec48086828077321c0c38627185e30ec29e8637171a00ec5b983d307d203640a440438a9a043c341403b990a32bc61785c70bc631e427d833713822c9c4768043010e12ec226803b03422ea413f4043990a32bc6178627030e171c2f18c7909f60cdc4e08b2711da021c36d84bb03422ea442b84c3022e0454151402f809a31fc61e85e505ae00944e0885f005e268c4c187e116da062c14c804318aa316c47887ff119a1b6c1e48065100a1a94557882b16fe2044581808d17e1010e63f804d05ae17940128c3d10be062c14c89a3008631e401289c10802208a021c04318fe30f442f82991346238447687ff119a1b6c1e488b1116e20143528aaf15621edc5a68b0317e20594149882b0bc226f2021cb73170e2dfc47987ff0db60f244028aaf156220aa017c2d7004a24142f2804d05ae009405a8c81190a31e427d8943138206d402180910bca013416b8025190a02d44e08c8118f213ec0da8043190e250c3f587f118fa00bc65785e30b8e0a24617844304e902463418ad715aa2b4c6008caf0bc6171c2218274811b0594149406598f210044114043957604743418717021d00be2a68c56804b009416b804318ba321401785e9190e09845864025816a179402682d7004a0cdc01785e9190e061c31380dd190a01941438c79135e13e416b802f0086355c63f85e5009a02d40128c5d190a01940488c7901c20a1c2f48c87030e02341a08627134630ec065826b0776130430a84cd01aa033c11c8a3b00c6084c51f82b48197189c4c6409198fa1b4c496881c811b032406582de80cb17a46438627030e0cdc3f0898318fe30f41538b6d0e5a1bbc13382a48087010c16b802f0bd2321c2f2804d0c4e061c05a83370fc2268c64284e3111e2c9c3f982c318fa209c144809515ae2d3461d823b0fc2260c4d18c8518fe30f463582a717c21cb404686ef079231e4352880701c201140b0864f023d010e01780b508020242012cc8518f213e42f2804d05ae02d40178203042e321406b8c7905a6009464285e518aa316c63c8d5700860a1c07085e9190e0d6463384c1018225244cd820704260192012cc7f10be0092032c10d022207ba012cc5518b631e44c189a318fe30f40128b4b052201943dc87ad124e08d2148c6a5029a201c26b8acc804b250c3f08024846b2c6459b841680cb281c5068c7f076e0a143ff871f124e1ab460a84168087041463c89831346321463e865f00ca1b4c3438a0714160fdc4e489c50a0e0b4c3e580430daa105c21481e703f230ac14a40d78bca013416b802f0406321405a8c790fc2260c4d18867100631fc06b82350bca1f844c18867100631fc6428291075908d62a6828110221e1c27c82f481af1794026802f0fc2260c16b8867100631fc64280b50406085c62a8c5b18f203842f48c870682355c4d18c7d0cbe035c63c8c8509f2179402682d7005e080c10b8c551aae1f8443383ad0e2e260c4018c7f18f2321405a823505a62b5c32b8a650d022a0211ac7e110ce0eb40618c270e2e268c4c1880318fe3214408823500c61f1a06bc54d050220443c387b1171a1a7454c8321031230ac16f80cb0b0e2cec2c28583050a05141468bff01ae06241968a8e81af04e428380d709e220141758c9285eb31e416982f500c61a945068a07138e270c3e542f598f20d644a442eb800e105a16fc69f190d0b4e21b8ace842f080c02682d7005e268c64280b50bca085c63c82df06b20bac08282870fe60b4c03184f912910bae4d187e11316321416f828110ce0eb4148cc79130613e414842df9346262c63e87eb16e60b7c08282870da60b4a16fcb8718fa1fac4d189830fc231e4642828110ce1c5c61383ad018608d403184f90f8d08d663e88a50d4a0fdc4948931138e270c52c8235082d0b4e33d86a48523030c63c835901c204d40318a7507ed08d660a8a54842f013401789a30bca0b5c4c585e90fc2260c63f885f1006041411a88cb171a2b5c5e54203805e100404880b4805f02d4640802f15a22aec6438c850886189c56b877b0c1a09b430f4149877606e45d48c79190e085c0c68303028e05244268203028909d663c84fb01c2321c1a08809099a08e430c8c3b019e185211ccc79109a2fac649423585862b245b94203948e160461d41e398f2213447740d198fe21d4396892d08c5027e643864518f213ec07081e3068203440648c790c1601cc06a83ff15b9016e1968920808731f44948844805f321402d802f013e179402682d7016a32046ab804304c23174586814a80870cdc2f28c7901c2010c657820307a62b241f4878116c9010e63f8c3d18fa010c49687b50e5612ec36c887904d2231c2f78bc484070cdc2f78811190e2e340c38627179630bc06ec26d01320a9204fc2d7005e321402d8c5d190202d404f80dd03c731e427d80e1089e09dc375880900e604241ff813881bb02d464280dd04ea187a06ec5e505ae321458680dc83bf1b343fb40d198f213ec0708809156a01cc26680d507fe215c09c817d028e03420dbccaf185e1ddc42b878118ce09fc202807281ef026437540dd990e17bc60e8ac90f1e225204fc2d7190a17940268c81016a31fc61e8c7909f60cb40f188b906a206ec4058648808731f44968122805f) (ReplayFast.packedGroup 6 0x31dc38e874286d31ca41b446d79902104468483ea89bb137445d467f92fe1e122dbc00d0746027435040a3921a18ec051833b13d1152663f81930cfd0ca61f0847885cf16dc17342db990a0f3c16d4321990a13e426042ad8652096c15641a9835206ac36b42bd95420e6c77488830c6615241908f1b0c5e0af459a873c8b9716b42e5474398ee2a9436086ba8e3f286438f467b830e24ca22aca630a790c2e220867a820707fc22a87e281ff0334185810301fe2e9439f4741907620e2384caa5133917e617d89831479103e5518c53180a103a0ecc47f21e902260ec8708810b021404482248afb15f42fc419b84d6066a38fca1d19291c2e3858c848e3732141e788148db307840ff86d88e2f19346494715879a24e20eac0df03a91c2e27d8b3e8e13074413f41d583aa0d4439946fb93462e0c55d8b7c8df32b6442c42ef9e9e0a4216ac8c305aa0bba377cc4f190d1bae56b8b6e8dcf2c846a68b1c815731dc3a780aa8dc71d7463f46dd924e1b82366ca2b14520b0c36646d584d21fe2367cbe917c62dba366cbe917c61a0a361cd7515bd156e1ec855a8d63406c151435393460d4a352c59700490bd617a86fb0cd61cfa334c5ad064e19a20d6c1ad16dd1a7e4b289d886230c4416e469d95a219ba349cabd0cdd0e9e1d38c808d1731f463f87b51066160625d85810dc11a0616e87f88cf70f2c60b467584f603b43fc467199023fdc32d8bc88cdf31fc61a8c7d0f6a11a446f88330b0306942c04669830e07ca331c8010c9f23ac074461995ae1862278cc85099a13c4260464994d2121231bcc850eae135a31ac889051a1662307cc8506c6183c175461f956a2fd430546198a2e2fca307c52f1399180e1ab8a370ff117b63288be7139e0b722f3c62704ce18322edc2d9129d17466408ff9084212a22e2c84b04fd161619b88aa8b0713e407084c08b032c7c12087e3050910c61938855141d0db605e8430856b0ad41b64579816e04f21cfc403073d156e1eb855a874f0f241d3456d8c5a303c5ad456798fe24b442f83b689c7110c271455b8806154229dc73d177e0af227bc6d3148513ce17d89831499138e27c841289c3029c33e44d7977a3212261c3d70bae1d5a1c9d06907250e7e06f839e897b03844d644b1940a401213bc2770dd50e9e36883a6876f31fc3d488b3076d12b629985ab094f0ea44a7433f867e31f2242cc8107921a9c36886a488f70724169446f8cf220ba22acd3f09e5108e0e28b9a883731dc48a87d4800b3cbc63f8f1b1dbe3b347238aa10c6631dc0028c7c86e331fc12e841b145d00161b886f700090c2e7fc8c811fda0c2c8008fe30842033220dc2fb0976030c24844138cae251218dc1c91522331c18d436b8c5a30244c6433f8cf20a04369892d06d5036e63c80db067d101642f880f1121100622a8461091d0ef619383bc87ff13643d2825d18fe1ed453643f78c5a3024306438f8f6a0902159c2b3071d0cce3da833281a7195c06943bd933e1a4a1dcc7150b250ede2798d3f0fe90ed64b58c24815731dc55286b701550eb63e88d2506e50bc6692860c82ab0a244ba40058e7e18d447582f11ce239bc1fa8155000a2e921cfc32d037630c21cac12f0c650e0680d829486f7113422789cd174d0d8e221836286ef02ec3504373886e12121b1c6510c150d6e0dd8b9286973f8c185433f817a04f219ec5f321f10cce61e898314d90c8678d8f230cea22fa185c37b019a311c32d8ff90e810c0687a84e085eb3c6c317873f166a0d6a179c74d15cd0bc6766873f06b62004074c0e91de50bae64284f509ed041608581050ba10b8e25e8c8485bb2ff464242d7802a003454142d384ce1f32168c70906010aee1788300856f0bc438542b588de0e02159c46f06ed0a8e5c0871a85332e0482242959702410a149c2d117110a467b4837284eb3bfc5c2425d9882198c63f423b8846321202dc0df00b508d62218ab6842f202c64242138bce3212103c61f1909080e4e08b5883c70b4c64241b5836a32120dbc8211909064661c8c8282e3097416e40c5818a320a0b4c81918f101460288c8482cb2e8419f414b957e229a0a4cb131905047e5748c7e823b09cc579411584c22c22087c51714fd0376098899481b3042c44f40d78226227206ac11302361be2067c10b0ea9032e6228c848193149c3bb40b58f9e320a04fc4ad190902561798c76812305a40b8408d8ce2321a043c0db10b901fe03183328087062419e403b92362cca017ca17056d009601282d7005e17944d585ef190e1fcc0c38627120a138a017c2d7004a241416b803b0bd2321c01785e5009a02d40218289066e09840c38627012a2b5c56886570c2500ee01785e505ae02d401d8c5d1902052c032cc85088617c41e8807e8077320401785e5009a0b5c0128c85016a010c04685e505ae02d40268025138200bc6408289007601943418ad71286021a046cc7909f60cdc130808d190231e44e087eb18fa0d64657831c811b1a0c56b8abb15a22f2c31b8c870192189c489861305c6035415d82b303c5021e63c8c85065a09cc490844d013d01966438c850fd606dc63e403b990231e44e08abb160231f41ac8caf063900be16b8025005e24142f48c870c4e061c4d185e51202138a017c2d7004a241416b804d0bca010c2f2804d05ae009405a8c81190a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6a11fc651078506de1408189030e11bc5608c8682bb1b840d284ba827f09746198ab4819f03d418740b1944610ec641406b95a61dc2034cc3d13062c62033c2670a81016e201861680930cc414b403f86ae24b418b403598fe09743da88cc801309e45a34007807e1f0c63e88fb138223cc4808007006a321432e81b709a60f5c21b8c8107b202c45d689fb190e14d463c811d00121e2c63f8c7d08c61cac61e87b514f220cc142878312f62c8a01ac007007e1f0c63e88fb138223cc48082db18f206dc64081e3023a0f4c5d6850714f2237c23481a50909002614480d104de016a003cc770f8600fc0e488fb190a012403383d707b201a421b83d305b632044c18c7d175a00d447989010a52100c0038c77190a019c1eb83d908061d3c3a687c3007e072447d8c79009201a41e68c3318fa0b6c6408bad11e62404004828b0f620ecc1f18757112e06243688783064e02743158383130e0aba003cc870b5a18942c58575136215ac1468c7f14f211a428f83a705da001a034c529085e1f62033c9c118f2321427c84be80a331fc61e868a8093321416d8c8118f200fc01a87c318fa27040e487cb00a213e421583d307b2130426480490162100c643846b00de1efa01fc0350f8631f447d89c111e624040e4803f00a232143e5842b07a60f641e78c81175a033c31e84c118ee13243a7874d18f201240588403190e11ac3c5825d0cae1a2a024cc7718f21d343a7890111e6033c63e8c81175a23ec4e083cd127a19bc3e3834d04de10b44bb8067063e049c1f1806b0646012448e815d00d225fc0ac876d1149033e27c8c7880a332141eb87ca807f1f2c64287c318fa0f3c64085db007e13fc643403f98f213e421583cf1902176c1ec83d7006a1f0c63e85ad0a2a13fc54685610a320f841b64035938200d463b803f190a134c2bd40359382072463c8c8500a20f6401a4051819e0144642813f07ae1f2a09fcc850b5a072416d8c810f8631f45d5874d0e9e27044798901120a09fc11f817d077a00b401582fd05fe147c0d0812700c604fa11fc4370161014606787c3190a0b6c64089c111e6240464387cb00a210ac1e983d70eae1c5c14584dd123a08fc4ad83d303920c9c42a817b005a2e342c689d908461b140d0824f060d00263a6874f0011033e10f8c788013230448e8425001102c620184ee801325f4067400785b632043a6874f0f8631f44808905175616fc64282db19021f0c63e8bab0a5210e43a58c7911f623cc48089050c4a13bc3af865305ae002427f89170c9620dc3ff83f117f6296c3538aaf13f618fc41584d10992001c1d88571018602c461d45bf990e16fc5bd40b188ce27ca04bc09701621a822bac5610ae91f3e2ed88228f97270464284bf09f231e23e1cc8506b631e23dbcc85079e0baa2edc52907ae0f64201836288d7184448f846b0026176a28fc27f0a3e2d1a3d6c4371905102e4ba840a8f532b445d08b6e8f4f2b445d088c88ef70d5c1a8879c8a6b1b4c29a42f185e218422bacc87050615d43bd47a58a3a2ca23d0c25d0ca229b2333c3270ccd1dde3c18785050912f621b84bc8e5314a457a4227844e278238bc9c1160e130238ac97f126d1bd632187168b9b06fc2e6453b8a8e200463f44e58c4e099c37a442d80c6203409a41e599062a9c272416d82da079212fc25f18410ef64d1842c857b14ec15e438384b60ef201dc383007503fe07f8c80874f04ac1d3411382261c522edc00d0bb5192612f86488cff147456b8ba30a1909f613e87288b6f09b42db422b845631f2190cabf0cfd078622383208207078408146198a52186227bc7e909ed039631580e48ee328844ac4579930a31fa21fc43f0eed09ee1e9877081c71f942bc4093889609ec071809280bf0f4402f42d5918e0b5237cca290df103de12f80f687e3301c1f842f3944a0bca3c9c01d0032091a3c4cc1b18f11bee5d08b7a8cdb2e8437d4649817e19b20f9c5430c9207ca0bac3cb07a209bc1e5885712ea05d23c3cac50edd1c3e63c80c114650da638783688f0b1e2434c4781990e2af460587c48eff2bfc3e8477b871a30ea324c02d1119175664083cf0ba9016602c83dc8bab175451e447188e232122e5cc7909f6018421a45858a2a0f3c2e54471879e02a204dcc8309a6026c23842ed8e561922113cd3313b900a6113802905d907ae19b81870b0a336c0f5406d80da2dca3bbc09b04ed1dc617d89ef06e90b3e2218b9881532d5c642402798f203d427c844318fe0d3452684e30182009c05482cf05051dbe5c185c28e97097461b860a8cbb321407581b48af321f41d9442d858e2e2c21641d987b619743a581d9073108ae1158193044d06760ce8c86828731e40a185788ed732042818a568a9331e463f80c106b21524106465da1b64344871874921f6312a239c657114101b66c08b70808301b4020848e86673c8c4878f3f0cb901be5d6833280af01bc02b847288a7114c555476987a612fa3b3c9eb083118a663c827f0d22017421a40b98172321a01dcaa107363ba44418f250c5200ec15e475d8d2216ba25ec4d309791d6631385170c191d56053809b0d5907962c4869703ca17aa25acc7909f21d5c25a80bd133518be50689ec8a7718bc29d474398f2050c5f7473d98f202ec3bf467b813219ea394c8bd041d19c67f186708e3b) (q (ReplayFast.packedGroup 6 0x38e63b8d41123a0a2c25a84c3018e0a6c14f82a101c61b143ba81f50b1a169c2d8822d0dea185a071cc770e42257c35d87730eda2e4420240d998fa17dc11188850316038c06b40af990a0f5c62e865d0b1e19b42a180af03e5035e63e8bad067d022e0458abd190e0454642408b8182195c01389c10116111c6bb830f144628a451586ed03c232143db83d307ae138c25984dd080204541ec8c81190e259406b856f010e029c63b85cf123a18bc54d8a950eed035e130827f0b560a2c0cc8ba1067d022e4e0808b085e16bc06b84768117098432b89c10116009c43b801f0c5a31745fd408b811614cc28e8605190e0154642882309f2130c27084c08117098432b86170886321202ac62d1812126430b4027804e320402a8c8518fe022c63e811509fe321a06bcc8507b2208a045c05518fe2704642882308861eec13c871118fe015464289c110461eec22182790986029c3ab84f90982320c63f89c1022a321c604867d144613e4136844b18fe047c32b83590e1e064c12f40558116015463e408b98ba2b445804055804e32045d08ad118fe195c00f8c8509e609840cf4027938231fc0138c7d00aa27043db405595a23174580404d95a231f462e8b00803f270461a8c7f190a31e400f8c81004e31f428a8822804f31e4030808a803f30d463f8c33029231dc63c8c8509c61d345ea8d8304ba270416f821b05be007c6198c3518fe31e4642825d1382013441187bb004d013616f801f1866052463b8c79186a31fc12e8c850ae20bec06084f90e9a2f645ea8d8313822e8417487a70f52015451a80d901ae31f40268c8701921e240e08c7d0cae0d6411585728437320c1828ba105d22dbc3d38055000231f43bc8b270326086c1124305990a110c63c89c10e2e208c22f845d07b21eec256861685d332142218b2e85bf30d463f8c3318f2321427189c105be0f841a6870e85bf27040a48c7718f2321422189a3186a31fc3a68bd917aa320c37c8aa5123a1e9c14588230f76130c05380c5022a321a127cc7f18f203041a685350419082e1908c8682e31d1c16f4149938231e46198087186a31fc1308bd917aa360c12e8c85088613e42b882e905f631f45808115049e121431e85611046321c64084dd038a14cc211817107a605245d681a107620e9c10540af815e14f2174cc7909f21522107cad715a20eba08dcc1d1771044e08d8425022503766438c0b157a1e041428d6501b906a664386271796061c1c38aff12e20a940f9809d1249024635e80910d75069e2e885dd0199065e5b18b5316d60f1c1eb83d90b36167c2c781a70b360f641eb8aff06d6065a0d3c70910aa0fdc25c8326832f0f1c5a98b6b0e960f5c1ec8c5d15fe166c3bf8c5518b60f1c4b283cf1902163c2cf8b6316a62834504870708d6162434b87fb18fe1e0c26f820f124e11d44e4819709be1e0c4b288dd11f2106c02282e90ffa1e640d48304832f1b8c0d38197060911d65a9896516d611d45d88aa718ee2b3463c474b92ca089c63b89e1154e2b3463c470992ca21543e68c770e122ec43628a9315f511de2d5862b08ed171616c85c489db110c30841a5975a31fc11188df186a1ed441981a5106e13b459147418a52185a34ecba30d390e166438015070a303236ecae515d627721eacc8107920f545d686d10f21105e63f820f0dba105a388c3d70eba1d5a386cb2b0f09175e00a80130bad1b862998b9a8d6722642d944c789f603d421b84c68d5f31e427c80eb0e850ece46182e518fd0dde21783b284df09bc1bb46a78a6614c4348469f990a0f3c3e884370a6614c4385469b9ff232042bd8719179e248a344c3d30edd19be64283af0a621976299859b1311194e313862b190e2e0c34f8c828c9713e422084188c7f124424680c304ba12ea319c62d0d55150663e8edf0d1215022f7c33312b9152e5c1895b0a95174e1938ba68b93321426e88088b7f0d1c3ef45bd8b7a172464945838d66276a297c25d0d1514b612e8a008757005c008852d0755066e297819a8af71c343888559200912f642b84bc858b321427d80e100bd0b0616082c50269153e550863284fb0e44357420f9416282413e854f041d017e642885700be2f4a2bac06109f62f0a2b8c44314990ca64678c82803b008c00e832919050a363178a0d0d7a0a322b5c3d31346320440a8c848ac332143ab80728a833ba444143318662321a29acc1f18fd146621b8610897312e418a44f3888613ca28ac3cf0a0f3174277cad11601132e63f8c7d125a1fac34e44a9839203d45da8a4118fd12162c18c8488d71df41d7443b9636360458c44399e7a3d4a216cc43185110ae6408ff70cb612a2206cabb17462c7a1f8c7d30e8105ce0b9883886db0f3c1b643e385862b2437f43c398f203d464243bd98fe195c53043b38ca221ea1d8cb2b0f56132a1c1cc8501ea31e2126c24d044d06660cc879686db0f4c2f743318d2e351c34d42298bca284a094c187005901563f58ba316dd00a663e83e1005201542e981290451035656c897f01a90c8e312823e862f31e407a8c848617189421786570c2d08be3b283dc80b331f4117805885ff0e1c18542fd8502230427b4183990e18945ff82af081a060c14142ed85f60e9454242af990e0e345ca429798f2111c238428d9aca276a13ccc7f0332047a127cc850886) (ReplayFast.packedGroup 6 0xe6a08bc9470c7d044e1d5860e8123024463b41038d3a31f207ec00d04dd038e43a8873067d00ee01d82bc81b332142f640cf8236320a063c3cf0d1103063258c84816f071437040af8aea31e2056c42f064500262938008814b2aec37d40358cae00d204ec4450bad026e3598c76802300441c2406b935201aa045c9a10641020e0818c7e80f7269427b4079813609fa038c70300e101de4d188da80e317bc15d405997561762029c503049d013e097839a809b31fc797866b087100ce6428c79019e00cc0278c7d052e32040458c85145628a40298a2b009e31f45148c8518f2022c01980590cf201c414b8c8114462f645f6844700ee24b40268c8500660f641eb8402809b01e403d8c8507b20f5c27c80c3017a12ec02681a10a3d014e0298c7680e301c4643407b98f2038427c813500c61e7203cc11d18f101de63c80e109f231fc32b80c10f76020c1064071809e31f4019829719022fa45f18a2b14522eac1588b7a80a731e402c83d70392014a02cc67501ea0f143ab405398f20bf414586910ccd013e63c835b190900ce0458c8518f2013c5f18033145228ac4d187a6809f03d413387f88067022c63c8c810066010664280f50d0100ce640808b1446321463c84f917d22f8c5158a29088e0b0c36685e505961a140278c7d00660a2c03b807b00e201e40c6890b15920f8c02c8b71171a027414186af016e010405581370bf6014a04ecc81072e02b4208404198f202dc0208136806731f463c84f902d2320442b876b073a18a434880330605022e63c8be917c632145158a2901ea135c1a883d318fa022c04e8c81152225ca04ecc7906a231f45f48be3145628a414b8ba3149d022e63c835118fa321426b808b145631e45148c8509ae2fa45f68be318f20d4463e83d312e619e4184834d06ae1a7427f86511572321a045c51519010226193841c81032e84609401f98f213ec00f4075802616da027c2cb0bca31f41108cdb0451013664281c5039a1582013c0a50c5609ac49a401f98f2018439e4017802a003457f867a801f31e44e0801f15a23174013804f001e247400b828b190a3204281806106a205a442b8822802f2c0463e400f98ee007c0268075003e31dc026800f002e0e7a03ac075002a00341cf4075804e31dc1038c80806732041ba8033073a02040de827e80ab06845a3404f9202009c640805500c2013c2f28503003e2b445d18c5d0aae2e342b1807508220dd464283d1190e018428189c106a2172c0b48857135e06e40be80ad045d021664383d110ae26bc0ce407580c2000428189c1072e32141a885cb02d21d9463883dc80ab007c62e8ad1160231f2027c9c1009e0f4c411404f803e3174568890116dd00ae64390c7219e221c2fa825103b20ad2013c01f18ba268c48087a8803f27040158c83190a208c00f828b0eae02f42db401f809e31dc48e89c1009e31dc4118c850056320c16d842f004e32040df879f12fe0f643a6874f079a007c03a81bf05b632044bf8c8507b21d343a783cd003e02743ab85ab00a901d626184ad00ab066c5d48ba10f91012e1e984f9085e0e44233811300aa01d405e804b129d01d6643851d0eae1e7c0bf405587ae13e40e88089098602f4025c601091d009e0278c77190a00ac641842f0e2e270441183d309f20b6c640874d0e9e0f340138877003e31f449e892d0f6a2eb402a891d12fe2c5c5178b230a52012c0138c7d0f6a013c63b874d0e9e0f340158c8305b632045d6801f13823214411893d00aa24744bf8b170a5228bc1ec83d707a610bc182877d09c61d7c03a404b8446057402583a714ea1e0c247848908ba116c2aa8c3a80eb10941054055851616dc3ab404f8056320c4e080288097320463e8bad0bee05741ea883703fe19e44bf8b228053321427c863c803b31f46438c83085e007423c849b092e013c30b807500f214f429f85a9009600a41a4835f0b45012e63e80850e2a012a027cc8708fa1934240899b028e05142d18454809702142c385770bca1b9a015c02b046a3212015c9c10096011c0b2802a80971edc6404047954e2a945668c768057270406c80e300560a243a68179032a32144118c7709f21e7c3ab8acd0c7a03940628935190e045c2d681ea80570364071811f0df2022c0138877003e27046428823088613e41e983d70f3e0f64260802b01c6047c64289c110460f4c27c84430df206fc04383370ac20a2c0bd82810e86054432980ae805731dc3a78d41123a0f3414587b30eae12d42e284c3017a16dc053802b171a16b42078c87181225940b685cf044e057454b81928057031c37c8c77123a1ecc6a08443037e21dc0158189153900ae19a802b00960ce40f284e909ce013c0af804702b21b943a987730eda08c44af82850dea2ae402a870d190d012e0df8181018e31dc0f6833500561b1402386bb0096013c3b982f909d2079407e862302920aaa0c9c92f082d052616a82f6823f27043db8c8081c7022c013801f138231f4111818b01c621dc63e87b5125a057437c8bad01ae19e441b8adb10660694142878316760232071c7b719010366045802710ee007c4e087b719021be406c89c1004e1edc64086f9190a110c27c84c110461e7c1e98c0f037e038c64284f90886021c0df89c110462b342b0879f0b1e05ec3ad86e103e204340fd81fd0605))) (q (ReplayFast.packedGroup 6 0x25c58b8b1f05f6015c0318163004a1af4642836d081213d425f83eb1906287c4b28860804b31e4042874d11ca247423786bb051606244408039004a14e2042cc8718ee1af43f5892d17461ed4041886107220494642809b0d6a16cc19d80a70c4e061c152826b04da00e451880251905015e62d8c85002e011403c87b50fd624b45d188390402049409683f1187a020c63b86bd012e2c7c12c8861072213d462a805701160db429c4057990e1ed4092812d174624b41f887eb1072213c0b78c5b190a005c0228079040231dc35e808310c20e4427a80030256258c62a82590116320c1a284370c4a12fc3b4896d12de276c44985fd0c362d2c0428b4305122ffc23780570086028c44086ba812f2d7c5a589da8117213c0b787eb125a2e8c3da8083108204ac61e896305e615945b6828114e6299c1458c7908c61a9400f88570bf1020e0b38172807321841c88c870c4e0f4c1e583d110ae224c1dd8aff007205c2012cc850fd624b44208ae3190e049420c837515de0eec10e8215004a00c40f4843502e101e661e87b5174624b43f585f7115e030c63c84fb00c21f1a022cc85088631e40228287190a13ec10b87eb125a2e8c3da80611356011438d8b79190e3214070880909f6005c62e8ab500ea24b423180c318ba32140708287027a042431389b480c3018c0304045990a26ac63b8c7909f61fac4b18107123a1e6c03181df0d6e0a1c00b8c3d008a113c226843707762bfc6418aa513fa321c4d7838318ba194c3098c3d0f6a2e8c49687eb00ea118c0ae858101862d2c09a8243050a20dc10c8796808b32144d58c7718f213ec3f5879b00c6077c35b87b5174624b462e80450d6e26ac143826115fe05742c083cb15ae2d2c556824313b20a141c887e3074210ea022c0790026005407780450e16172419d890d06da194c64389d50c22244c15f858080f31adc4d5828718c6321c5c18b7917621a7c641407585920b3409a4017987a1ed45d18963125a321462e8c5518b61fac134885f10ea21cc47c88dd054e2b240ef8287002e32142214017802e31dc3cd86b718f2018c27d804518c6321c1b6840d08b22ab435a4045990a31e427d80ef0b92194c46286bf13aa30b40538241163e1cf4350828501861b6200bc28715922e8c4b18c850fd6005c0a68c7901c21c6c2e48b790ca6321c631867a802f1ed44968c8506de01cc1e5836d190e189c00b8839024e290c28d87bd18ee011403a404b8f6a2e8c4b1892d190a31743f5806f175e321c56b8ad51696012c134887501c623e415382fd0d721a1c369836118ee011441c844f089a01d2025cc850886258c0378c87175e2b5c56a804b19062e8c3da8069187a24b403c862716b501e656a89a3190a0344041815d18f2153417e818518ee03842e44075866e08cc63881ee8097321421b862516b6034463c82fd09f6012a02dc48b1a2a1242025cacf18ed007603a8c870a3a321402d8c810002022c37c8c83086e189405b804b01aa00742d685cd18760f642a98220803b32140458c79003a0f64411401d80b606fc63c808b017a31dc4118075190e16b402d8075190e14740458c810df2320c0008c790216189456c897f016e30d45d08b21055e06a41128c850096035421b8097003a01e204bcc83190e147463c86250a8a042c0078437033a2bfc04b40bd80b6022c6408c8500ea02dc02580d5190e1be4641843709a61d8a04bcc7909f209fc26180bd012e029c4cd87470eda0252025c6f9190631e4000882307b2012c64384030159042e201882480972e8456c8c3512fe2c5c0d08c870b5a14745e586f91906042c27c86551046116c02541a98676107c48681a8816f320437c8c83011601d4643851d190a016c0008c7f18f213e418587890ef9022e63c80f5190901d603a8c811742022c4bf8c850066320c05b407598f2022c0198c83190a000434889890eae02f403a40b78a6609ac4ab80b703421e820e2c15d05c1022e0458c8080b731e464081c5190a14a400084d7088619441ec86f900b618ac64141c5990231f45d68ad912fe31e41128c7f04e608240e28c7c8413082411188a8841332044bf8ad90d920f4c26b41c5841232044bf8ad9175a089463f86f90116320c0e28c86844b30d4236422383420ef2110c62500b5086e320861d0e81083609b84eb029e03a2105c2450af907fe6408bad15f9031655280c483fb22244c9416d8d6207b40b6411f823e1504766404f9dbe013a0fdc38102f607b62ac900082530c9c09441eb822a321202ecc7900ba0c720f2c1c9064e0c7a0f0cc8314560ee20ecc6570886123a0e8c657059d073624a8754838b09cc4aa412f89fa22b409741c1858e236a0c2c3c90b0617aa0bbc18502ee063208fc11f110609d4524854e837b03d41a88312837314dc82941a58c5a302c30841938e7e091c2754149989a2a2c0a485470325067e1e984c483373024019894080c3018409341998ca20e941fe4195990a03d43e741939e5e13aa0c6cc7f125a12ea0c0c4cd0471013e0278ee904ea1504766839482ff320c4b28c1d0d8602d2038c70100e105ee80e829482f3407414c416da03a0a8a0b2d01b0531057e502900682b3248c2bd41519ea20a420a4cf511849051e1498f26828b0a4c794400b8526002a09bc3790ded04be1bc8f24823f2a84339411b9542) (q (ReplayFast.packedGroup 6 0x21dc63f8c850059000603b8c83190e18ec6408c7d035a0b5c193800704d2015c3fc85d3062a31fc00087ef08ae1b4c3bd8c78835b06b464280f518f106b60038269035906ce10f8636835b0c9c1ae40fb879a03e65d68224814703e407d86f0800f001c03bcc8501ea31e2018c0310291001e64380770f4a32140038077005b290463c400780ee320c63b81ad18ba321c0c383270b5a07240038c7f18fa1ebc0168669125a32045d587b5186a237c0ae87eb18fa1ed4496890710660c1c16a80a30cc906b654880779906321c03b805704b618ec287405784b632044d18c7d1756320c643863b0a0a061c19382d712e206dc3f58c5d0dd6015c0d68387071a06ca0dbc25b0ff20d3463c41b392ea07ca03bcc7d190206cc56880771906321c31d82d713462eac0da41499e5e3ce463f8a8b0cc605220dacc8704ce02242e987ef038e16441c386ee836732046418c87035e31fc63e8bab190e18ec3f5892d085e06aa0d7c2670c76022416b81c7038626bc36341ab84ce050455a89d50a5d06a63d18c82834f1d342a6411f8236047a0bdcc0f10ca30d40214179960a43e42fa8725133218c4867817921c60c020b1d0c7207e414c1c98171160a05ec39d874502ca2f24159873f02c613ac2fa87930679006600c83650191066e86380c9105217cc4f18793003205c427580cd03350696432808e83131c8c0c4419d8c4a0e8c178417389623fac09390010c62033439b812d02e5066e39f81b91331062631880390e6e20a40b94171a18e05c20c2c163148a259a0b8d0cf02e1032639188290c6203220b9c16513c60acc40d816282e3431c6438171110e17d40b182b304a21cec0b9847f21b506067fb8c810cb61c620bdd069071105e6280873882e7253439c4171929a43a20b7d05920dd05ae82b872e8017002c382416780161c0a0b2d12f0c41058e897866081fb1374260400d801a129a072c0e51909015e2d68056818b031464140ed81da03f20b0c5310cb905362da820a8013070c0044039807203420a0c2670eb104ee5d187eb16ed03867f180e08273042409d40bd990a0f0c05e4135826e29ba060cc8507ae0302083c3c30f6d00be86d904b005e1d144cb90cf21c6221c2fa825105660f6c1cc90f50e9243bc8788107071503867f5842a8053321407080288117022c5e4412f84ba2ad2096d04b0ea2044482b4127a0961cbc3919057093e40d403c411182ca07b40bc410b9ce21dcc7374107967a161c49f40e589f227e2068cff7190212c406840dd8fd631a2011cf4707663d12010c023004207f206ac1250256166200dc1330282166200cc019003607f2068c65b070103264f1912f046d02f627a83cf097d02de0ae8284802f005c58040af91ee23f45b7409784ba069201cc4b1007101e67f5807880eb26dc03a408b87ea0bd2042c3170831020e29282fe80ff194428b861480f3057c0fd407588b20cc2032c12b0262050406e405f95ae2c9c2ce8b6e80af2e341f6404f971a16b42e1404b957a066a022cedf18fa013c0e5812e808700cc5fd4039870223540bd40318a8e2a2a012c1a70695007e0268f1b0665005e62e8c5518b6012c00b8045004a007c01880450a9a03446428261041d00c64968ba3187a1ed42c08c8500f20904407826116aa0a140d788bd035606cc58f825905ca2c5c17d806312c61fac63c807f09f61b7c285836700622e0c6438327122500c602f83d307d61c7c0188b2509be015c63b87310d52299c2ca80f5097d00c664282570062038401c4031990e31dc0218c77190e1d3404a803080870a04237828b008608ec488871d1905017e64284fb162e0bec58f8b7515c61a7c36b86cb19061c7c12985e10aca2784533896504ae1ab202bcc8509f603840f18af115de13742ca403995de1a8a018c33b1225007e63c8c5d190a01e43da87eb125a2e8c41c81e7024e30f44b184fb00c2007c070803115761534643806501a100c658b858104820bec09c82c105ca203c14285d5035602141e98af115de039408481110551007e6428c5d18ee007c2a6803104e6034200fcc7718ba316c62a87eb125a2e8c3da8061190a13ec03c88390402079c0938c3d12c62c5c2c08241163e094c17d82e5101e0a1412c85d5036606ac0d78c950e62098401c88e513822474295801f00ea0a2c360837310ae320c1ba8aef04fa1a9201cc2fb18ee025441f85b306761b144898233190e0db45bc83751366085435481f514ce0da40db403195ae2aec2a68c8705e62c44641402598b6321400b8079187a1ed45d1892d18aa1fac09588410106009401c81b5190631e427d805f0fd624b45d187b5008a3174642801718f2018427d8025007206d464180831082012c61e896302c2015c58b82fb0baa02141e9856b1ae209ec20a868d089e275c2f185c7043a085426d8965030202bc1818c87018604342318031058226bc322405f907208040b5816f109e015c58f8259036a320c5d18c850bc2218404b856512ca2c5c5398c8708c6032400f805e810b1fac5d18061190a13ec5bc850d16ea321c5c6808508c60344061846f026a0624108820503e10216642801f01920b1202bcb5f1696201a01cc0e118f100966428c77070600942e48aa50f590096642804b002e01141c18c7709ea1af43f5892d17461ed4041812500f230f44b188610722) (ReplayFast.packedGroup 6 0xc400280210c4e321422184a1004900160188005190e000463e801b004332145d18b2915ae149429389cd007a0baa00dcf1b023e3c8c6438627190a110c2508f2f1e7201fc86d8c7f20ea3fe48259101218e046c0a3833302ce3b7c63e8ecd030e153c09982d10d3612c401b801b18fa321c3138c85088601fc5d184a118fe1fac4968b2904ce06ac56b8bf902ae02ba00dcf5b04ce0c9c00d8971005a049401c8a450046040200dcc870c4e3214221807f21b612847978c7f20ea3fe482590c71e3600ec08080410046133c7f18feb02e64004010801b109203fa011cc83206a008c0c440419e3617cc28887930359008e78d84ab094a008c0c9403b896241d48638c870072127c26787231fc618c47f59001022203240cd88010a2100e68638c87190640d401c903f02d6414c318816f13c605c458289990e76417c83084ab02ca2a6c0c282b2806f1ac40b6842111a100c60188c85190e043a018c03b000200c401b8c7918fa2b445d18c3517ee01043f783570d0a2f94345403d87a6143201dc03118f232146304037990a31e463f8c608063317463e87eb166100166438005000231f463c8627190a110c2508c7f09ea03d40548b2905ba0a741e88ad709da318c596828902d227dc4bf82b10ef500166428c87000a043a012cc7d1e36397c7978edf1c8e3b342a7803118f2047c7918f3918fe31dc537803b1002042c0db40238046284449f400598f22b44642800118fa03d416e82eb08860fec28a847318fe03e45fb87f913ee1fbc3bd4001800e000418d8c788003000455d8c7d1902001c63c81af17ed0006640800118fa0094002803d190d00960028c8718fe32141338b0c8003046c78d8147023e0ccc0038f5b12ba3fdc0128fe315c201c40c08c810cb61ac40028c87218e00047918edf18fa412c5948bad134619fc766854f006e099c5868c84806f31fc797814901c23fac093812d06fe32141938c870f4a440456190db1652149c2928ad704ce3d6c78d8c7d139a00b45fc8319011240d41c783570fde211c419856912a2058a008cc8704ce004419385d3006e21c201ecb2915862b5c5d74025990a321c0028b290a4e149422189cd095e18e2003cc77190200040038025000a010c01e403b98fa3c6c7668edf0a9e04d408f8f231e7229bc475803a80872a9405085e900861ca4642404398fa2eac3f585e9125a321440e844313ca31e40b083fe807b32040028c7f04c231fc32b8c7d17561fac01e866f18f100f6559861e806313ac4568134805f1fac5d5807b1059009663e87eb005e0014012872919090096435803d190200c463c8007000a00bc01285310a66084a012cc7d125a1e743698bad10661ed41ff802512f225fc58782a7106e02da012cc7d125a1e743698bad004a0ffa01ecc79000a00bc130866e8063001463f8261005e19bc63c402f800e320463e87eb15760162012c4d912fe0974153868a800f31f43f58c85190231dc002800718fa01ec643862708861284133844300fe31f45d5892d156a27545fc8b2d0d1625fc1534007800a31fc64381d1190900160028001000e00bc5688024805f3174025402598f232040028007190e3214087887718fa24b43f580f9175e040c17d86570ae1001e63c800518ba31f43f58b3118fe32145204005800e31f463b8025190200040028c09005e2da43f387ed12162a944b281e102960a02017cc7d005e32040028ac500b100be0008005004a32140cb8c7909ad009663e8c81004a00145d58352804b0094000800518122af461a8043190a12a463c4025800a321463e8c81175a31fc63c8a4106a500166428005190e043a002d0db190e061c1939075190a027c88090c702363c6c0a3811f1eb601c4199895d0302001c81a850900023fdc6408f231dbe31f463c8e5f18c2015c797904b1e72001463e85051901001676680050a9e00c425880d11fda05ac8008631004a04b44f18b050e7600bc33885b9007a109c16c8441038610c204fcc85152203d463c4007800e027c5628c7d190231e40d9409f990a027c07a8c78813f321c31d82d718fa32045d589a30369015e56881a9175e31fa003cc79064e072464284f901ea001c50740018002027c02b85e91901027e63c8c83026e015c0008c8118fa10bc5638c7f125a2b1c63f862b190a1ca427c806f175a1ed40a8826904d61e7c4c4809f0a620ffc17d811708b60df20a8c1610c1904de02b8001190213fc63e41359c8e31dc09b84ea82670bbc475815080773c6c723811f1e463ce463b803b026204cc29d813480773c6c08f8f231e723b7c2a78c7d01d2083401d413587ea04d201dc03b085a29ba0a8c2ef02a2200407484ea826f214c09b820d02660fd20dbcf1b1dbe31f4537864f007506b6275853b0e7d015e63e8c81035a015c1338c83000232143e88ad718f206ce5fb81af8fde01620d6c057190631e464282670fa214cc0d941a984b62bdc64240778c92174a02bc057000231f46408bab13462e0c2418c790fde2fda02bcc79190a320c0e4832701ea283c13282630eae13e425f4007843e148425f400180ae00040038c871906320463e8c7700f610bc6408269190618ec3ac86110c1a097456b81a918fe0a9c4bf8a1480af000400382691906321c642802d814606ba000cc77000e000443f8c8110fa31f403d88c10382)))) (q (q (ReplayFast.packedGroup 6 0x5ec8259075005501de63f8c350f6a219455e81c50a261af44d186dc80ab06ec0de8c78807b320c390803c803f007c64240418fa2166c020404398fa0d6c63c401f8086000400f87c3000e320463b8c7d00f621ac55a8b0d04ba194463f8055161632043e18c7d18fe1ed442f892d02ba1ee44d187c318ee320c63e8c8100f601545d688cf18fa24b43da87eb169e30b202ac90d1602069c06e4043803e1f0c0038c8118fa321c3f580a4804726345388a650c65007e02187a5190a007c0038c811346010c0e8844317ce31fc3288ba100aa010c5f381d118fe007c0038c811346000463c80f50ff20d5c1a88c7d006a1cac3968a75020a008a02acc830c4a2c444ea805f175e31f40de8c78803f001c64089a300862e8400f8b110146017c044401f800e3fdc640865b1eb63f8c000804303a231fc335811b1e5e002c15b871917ce194486d904b220231dc02a90350a1231e407a87f906a231f476f811f07de051400f8ecd12ba153c03583b520ea00da035cc7d1cbe011201bcff7006d015602a8c850a3a2c2c05a85bb06c1015e28b83628087010c642405593460202021c043063631e2021c0071902321c4d1805718fa06ec0de8c78800f01ac03b805500fa000463b804300ee00cc64380b500d602f4003407d8f8631f43f581eb166101de6428077161a015203bcc8700d6041c003406b80aa32144c08c7880ab010c000805518fe00cc60788a2804701ac158802280ab015464283cf09ae31e2030c1c306f50116723811f18ee011427e8e711cde053c3b680e880ab31fc0008c7700c201c403b8c85088601546438071174631e405480f507a6022402f870680ef243406e407198fa1f0a030c0550086000463b806101561f0c3a6854d160231f2030c9eb190a110c6438ab518fe00043fc835700c200d40c58c7906a20224593802302a62072030cc7d0376022202ac061190a110c02a8c7880c33214030807101ea31e2038c2e300ad018663e87c28087321463c8043079e320c21b80a880bb31fc45a815d0bee180a02ac3cf015101466438abb0fb6025c4a9404380863212027cef50cb2205c2c04043990610bc021805d190e020c02786570ec2273403b404f80aa010c641805d190e1894028842f015a27545d18683164e13d40008c7f0c061ed45fc838f162e2c7c46682fb01861bf402d849d00c2219451685ff02ba222c001893b030630ec027845b033d018664180a30111017602a8c83085e015c1e980a918f1015e55d876e8057431c641849f0e4618c486d882913c62c1439d90371c8e31dc80080cd207e1cd4829802b02f20e2c87787450bbe0f7c0454055990a010c63e81bb037a31e2028cc850086015c02e8c7d00a22cc43f7843318f10146021805d00ae31fc0008865190610dc0288c870c4a180c02a823f020501560218c7f00ba31f43018057186e00044328c83086e014464387ef1aaa1fb463c80f500aa01844b1838f11be207c4074061990e320c312823e80ab2b5c163828907ce0154518405d808606ec0de8c7880af010c6418051190e028c5888ad700ae014464381d1190610dc0218051190e18941788ab504ba2c4456b80a3000231fc02e804303ae06f463c405d98fa1fbc6aa87b512c60c4c5278c5f18f1015e3428c7d18f20d443fc405180ae01740dd805080bb31f455d868480af321402b8c7d190610dc55d80c7015231e202bc04303ae31e40de8c8480a3010c63c81bd1909010e641800118ee1f0c63e8007190e13bc3f5890d16022b5c56a8ad3096e24746348c7e800f1f0c63e8b83157604ea002c8511905000663c80050002001c1ad8c84800b31e4642835b000901063e886a7097d00166428005000231f45d1836d09ad00f66418033018900ee63f892d0f6a2eb42c0401982e6035481a8c83209605cc03c801880033214193803b03860dec0e481bb18fa2c9c0028b7900020f4c0548c7880770c9c5438c78806f038401c4031829a0a0a016c3d1136900160028c7906b6321200bd0ef21e203342c38016804b03c402e40238a9a1a1200bcb3d0c69004607a84fb097d00160028c870f4a32140028c87002200042c24011804600040028c870022005c63c8c7d15a20bb45428ba30fae1ed464284f5079e11c407a81dd09aa0d5c03080b313ee0dd42cb4023800200146438011002e31fc12d8c79190a11c40ee8bc0802f31f43e981eb18fe30d43da8877125a05745d18ad11859004663c8005190e000400885851909004663e8ba315a2001464385ad030e004461a87b503920c9c58f81290c4e02341338c18802331fc0028a41190900166438011158631e400b8011000a008c6438c8501ea31f41338a5d187a1ed45d1862718a20c9c2728bf70ff2070c1ab837b13aa01f4091401798f2005c64380111585005e0118c7d000a0044643800104ce005c00882670002321464383bf0049005e00b8ad70e0d0096175844301e603bc631402398fe321c0088261161a3212008c011190e043c642401b86ae0182008cc79003600140118001190a03d41338c7d17462b440128c8509f603d431c801110ee132a012c01717ee1fe43f7835716622f94028402398fa006c0008c8709ca0ae40048c79064e321407a8c610d2a071c64283bb0a2a02a200dc01b18fe32146308c78803731f43f58c5d16610016643800118fa) (q (ReplayFast.packedGroup 6 0x2de2003c0110a521eac003401f98ba005e3e087c318fa0ebc3058c7f04ba22cc2fb40118f8631f46ab8c5518b600aa007cc85000a0004001801700221f0c5548c5917be2f5408a8c7d0a3a110c3e08c7718fe24b40838c81001e110c313823e801f00ec00785f70f6a2eb435e86d1116e22c428989190cee0954398809a8023005c00280030022317463c84af0081004600b800316c60014643800118ee320c05a8197183a16ec008876709f231e200bc003000a005c010801e8057321c5c18c77121a2de42438ac90e2601d404a4021886e31743d1401f802e00140018c5d161a31dc6418aa500021c8400b80050006355c62e890d190e2e0c0bf80b5183a259406787c30b7602441d78c7d15ae01645e8801119021e3c0ad84f518f2226c54d8412803331fc3e1864718fe217c3e18be704ba194400e4017800a000c62e801700322b5c313898c8033001400b800311ea000463f885f1aae317400c8b110c4a145c28c825d003a1f0a00cc0170006001448288f50002317463b890d19061c84552868f078200643168443000a000c62e8ab505e2097400f401d803a31f200fc005000231fc42f80031aae1f0c038801d97461a2a00ccc83154a1c8463f885f0032203c14281b103461aac36d85bb025d00666418aa50e42092458a85bb047a2ad43e18b2d18f9005e00b8c87000600140008d57183a320c21b83c318f20fa45bc835b18f9005e6438abb190e000c00289051aae00040088437002e0f0c63c83e916f1005e63e835b18f100466438c77121a320c3908aa501721a3c06783c1080d0016642800515ee31e2002cc79063631e40018005190a03d400b8be50ff20d5c1a88b270206043c008401797ee31e2008c005000632140008c7717aa2f7c5f28bcd190e00f45c18437002231e407a87f907d20d5c1a887ff18fa0edc00b86bd0cbe17242a5881e802f321c3c6828512c20932008cc7700020014643803d000632145ef8be518f203d43fc835706a231f40088b270386040c02c8c81033228c2008cbf718f1002e01a8be6800f2d740284005800a0c6c63c4005801631e400280071346000c0008c77190a2bdc07a8c7f0ff20d5c1a88c7d17560044642800b0a2e0d8a008cbaf187a1ed456b8b4b16c201a44ff8b110d9607e439583288017001463b8001190e05fc63c8007190a2bdc07a8c7f0ff20d4463e83ad00dd001663c904b000e196c8808f5b000600047f1811b18ee321483a844309f22bdc07a80e501fa31fc79787f90cd6002c1ab8351068e0d5415b8c7d023e2eac0a2804d12ba056400290db00322ad45fc8035018600841da8feb02be1ac400e90c7003e127c3128017099227542918b2d02e6032417d8ff700f2016c0089036803f31dc0038c790006321457b8c7f01ea1fe41a8800118fa047c7ad811b028a01344ae8fe30cd63cbc00582b702b2110c83a84d701ca006455a8357006a00841da865b1fd6057c35884f901fa2eac0028bf9003a436c8259101006e0f2c5fb8155003d00763da8bab13462aec1468b9d0e4e0072010cedf18fa268c035854f0e0e19fc766401f9eb63f8c08d8c8515ee3cbc00582b702b240d42848443156a436c07a87f906a231f41ab8c7f20ea412c01b8bf7164e1e7436989f70a9a2cb200ecbab157617645cf87a0803303d43fc835118fa2eac6438abb14ba1762002c4f90886268c178865106c618b455a861f15ae157c6438b51091a114c14687c5190625940024007990a001a00bc4d1065e0b9a008c625014610dc2308465005a131a003c01d190e074400e8c87000e32040008c7f18f213ec07a87f906ae0d4463e87b5002e10dc588862500222ad44fa8ad707a2097450a88cd05f6030c4da845f14ee016a00bc00118fe31e407a87f906a2001c63e87b517460d5c63b8c830e422a9400b8c3d12c62334395872d0562048c56b8022802f3d6c7f18f2f0236000463f866b00160adc63c80f50ff20d4408f8145009a25740ac90350a123b7c63e9075003a321c00390db1902440400b83b500423b342a78e5f0089005e82590c7190e3fe46408fe31fd6006401c9001002d00765c1801d18f203d41718a5d1375007663e81bb037a31e2003c007190e145c1b1400798ee000464083ad1706015c641817f016a1c845528965183a114406784f5074a0d8c328811309262b5c1e98a9b0ff6092a001cc85003a007c0008003000e320427784ff190e045463b890d001e037463f401d98fa1f0a001c003130231e2001c01f000231fc43280031116180a001c001000e007c021804f0006320463f8865186a01ec1e48c8118fe1ed44c1860307ce268c0ff80fa8007001c021804f003a000400f8c7f186a21943da805d0056147464085ad175a110c301883518ee0f2403b80550b162b44289858106e2000c24e818280ab320c0198bdc803b007c63f804f186a010c3da800719022eb4015801d000201544328c8718162af4301805d12a62fec23486d1031e289a03dcc7f0e5622d42bc404f821e321c00f8c77000200f4015852906ed00ae0038c810cb63fdc7ad8fe31e5e046c0008c7f0cd6002c15b871900aa047c0a2804d12ba2b843588edf003e2194021910107de268c5d58ecd0f0e180c2a78e5f008a0ed47f580e1022200ac00f8043000e32044d18787021e321a015c1030f6a30d4568804f0656) (ReplayFast.packedGroup 5 0xcb418c83570aa2071c47187c318fa0d0c00f8443002200a463f800f0b92081c0068011190a110c2f883cb003e157407580d90a2e02c40d2400d9746006409f87b5185a31e4568800d0029003e63f800f015a21940814029990a03ac5cb8c78803f321400880eb05ba321464384430aba03ac3e18c7d06861bcc5bc400f98fa31fc007819d16222b5c5d180190245005e07584f50be205d413880bf039a1ba2008cc8508861f0c63e80170fd632045d58c8501d600ac63f885f125a0044147856703a61fd441e8c7900c60974061885a80231f0c0158c7f18fa005c4968c851902268c3f58bab003e00a40088abb0bb10046643802d04ce0042016c5e7190d00a663f8c7d125a217c3f58c5d0dfe040c0878c86803f1f0c63e8017005631fc496885f190a03ac64089a30fd62eac21e8c79159a135c0148161018213741ec8c830806007c63c80291906005c0158c7f18ba00cc5ee401f832a182c12e87b5108200ec5a7801e8057195c1398c810f8631f400b87eb175600ac08e8c788057187c62e8b30804b09dc05d8138802f32143e18c7d002e1fbc1694017990a110c13387c3004a31fc6408c8501d6268c00b8c7d001e1bcc5bc8c870bce004656b8c7f18fa2eac28b8be704ba2cb440e868b12fe004200bc02518fe32041968c8501d61f0c63e8865002e268c63c802b0fde0d0c01f86070052023c0198c82805732140758c81065a005c4d1802518fe21943e18c7d175600ac367802d02061864047402d990a03ac1ab83e4805731e464280eb0392156c41140178c12005a012cc8501d62e5c63c401f82ba007a011c4f501d618f2006c0a70019002663e81c30011008632b8273156a11240738022800b31e463f865704e600141d48020804709cc32b840b08962ad2004c00902fa06840fb88430d95008663c80df00a631e200dc01b18f1007e63e83c90bd6201c3688af88037050c00d892a803331e463f8c3d0f6a1cac03d89ff0da9005e0308a88800b0d340024015869a31fc3da8c3d13fe008c53b8ad70a2e2d12009c031094500463698862801f24b4301400d80260032003c01501d900061338000800b009463c400384ba0072000c007000a000c0008c85088631741b04001990a001c002800300022b5c62e8d57161a0062003c001000a003c6428443002e001c6408c850886000400287c318fa003c643879500062b5c0088007000a1f0c63e8c77190e32043a68c7902c200ba008c0110a522cac3d586990a5a144a00bc065002d001e6428443001e00040028003003e32142218001000a1f0c0078c7d190e04c4095800315ae001c642844313d623fc10187b707a6))) (q (ReplayFast.packedGroup 4 0x31f41ab834317460fa43428b7916ea2e3433d8975030e071c292854318c630442a98be50205000e313826713aa31fc63e850706861a145298141156a23f4001400b8886099c5ed82ad01ee04540dd8c7d0a0e318c0e3400987b20f5c42a875705b202642bf4005990a110c00287c318fa00343f58011065a3214075880909b62e8c27a8311020e17c4283836d190e2c3455a800b18fe0974321864d0186217c40e87b500c61b2c0ae8c7900362f0c09e8665061a0434084884d03de02742da8009040d001e63f8bf913aa0072002c00d00220cb464280eb0f8631f41ab892d18fe31e445c84fb137e070c1dd800515de004c40440058f8631f46428011001a31e445c892d18fe0cb44df81c3077615ac3f5811d11ea00140078ba31906017c2b6893100da2dfc4948b87085213ec35680a7000e215c0424013804a215a007c43f097900360088c8501d60b7400f8c850886004427a832d01d61f0c63e834311c60c641ab800d18fe20241038bf9103a1ed403188cd01861a8408480da801b003464280eb065a0c641ab88e30de61f0c63e8343003e0d0422180110aba13d401080230cae0c941a78c830066303c2f885c91012081c00b8093017e280c0698ba3041e07642e080a7023204243aa83f907e620c442381910242004a006cc8501d6) (q (ReplayFast.packedGroup 3 0x2de2002c00503aa31f40018c870886099c07a8a4103ca11ec63f8357000e00341ec83cf07ae32045d68087001216ac145802719062594023836b001621dc34989030095003627c844300e5002e63f8c7d175a1ed45d983ff04ba25fc07180d7031a063c0bb8592800f099c07a81e506aa07242df84430a5213c410d85a5000e16f42d0844308e232040018c8703aa31f423d84ff0bb5001e31184db0091000e001800705a6076c0438636800f000c0ea8c7d0886099c28e836110de19440058c7f10ee03d452986270fd6001a001c00b000a189c221826701ea2754006844301ea000c1a8873303750036169806707ca) (ReplayFast.packedGroup 1 0x6428c790006032c0004003800a110c07a800718fa0d4439981cf00ce000c64385e9190202a40438856800f00142218003190e03d4133834307d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88004002000000000004000000004080000008000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88004002000000000004000000004080000008000000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88004002000000000004000000004080000008000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 115, 122, 158, 205, 218, 231, 235] 0x88004002000000000004000000004080000008000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
